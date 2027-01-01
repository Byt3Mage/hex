//! A machine that runs the SPIR-V of a compute shader as the specification says: one group after
//! another, and of each group, one thread after another up to where they wait for each other, or
//! where a wave takes numbers together. It knows the instructions that the back end writes, and stops
//! at any other, at memory that nothing was given for, and where a value is used that was never
//! written.

use std::collections::HashMap;

use crate::spirv::module::{math, op, storage};

/// Where the memory of the GPU begins that a test gives to a shader
pub const START: u64 = 0x1_0000_0000;

#[derive(Clone, Debug)]
enum Value {
    Number(u64),
    Many(Vec<Option<Value>>),
    /// A variable, and the index in each part of it
    Pointer(u32, Vec<usize>),
    Address(u64),
    /// What is in a variable that was not written. It may be copied, as what the other variants
    /// of a union hold is, and not used.
    Nothing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Bool,
    Int(u32),
    Float(u32),
    Other,
}

struct Instruction {
    op: u32,
    words: Vec<u32>,
}

/// A module that is read, and what its threads share
pub struct Machine {
    types: HashMap<u32, Ty>,
    /// The type of each value that is a number
    of: HashMap<u32, Ty>,
    /// How many parts an array, a vector, or a struct has
    parts: HashMap<u32, (u32, u32)>,
    constants: HashMap<u32, Value>,
    /// The storage class of each variable outside the function, and what it begins with
    variables: HashMap<u32, (u32, Option<Value>)>,
    /// The type of each of these, a pointer
    pointers: HashMap<u32, u32>,
    built_in: HashMap<u32, u32>,
    body: Vec<Instruction>,
    labels: HashMap<u32, usize>,
    /// Where each function begins
    functions: HashMap<u32, usize>,
    start: u32,
    group: u32,
    /// How many threads of a group run together
    pub wave: u32,
    /// What a thread said that ended all work, as Vulkan gives it: its size comes first.
    pub report: Option<Vec<u8>>,
    /// The variables of the group that runs
    shared: HashMap<u32, Option<Value>>,
    pub memory: Vec<u8>,
}

struct Thread {
    values: HashMap<u32, Value>,
    /// What is in its variables
    held: HashMap<u32, Option<Value>>,
    at: usize,
    /// Where each call goes on, and the value that it gives
    calls: Vec<(usize, u32)>,
    /// Why it does not go on
    stop: Option<Stop>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    /// It is before an instruction of its wave.
    Wave,
    Barrier,
    End,
    /// All work ends.
    Abort,
}

fn number(value: &Value) -> u64 {
    match value {
        Value::Number(number) | Value::Address(number) => *number,
        _ => panic!("{value:?} is no number"),
    }
}

fn signed(value: u64, bits: u32) -> i64 {
    ((value << (64 - bits)) as i64) >> (64 - bits)
}

impl Machine {
    pub fn new(words: &[u32], memory: Vec<u8>) -> Machine {
        let mut machine = Machine {
            types: HashMap::new(),
            of: HashMap::new(),
            parts: HashMap::new(),
            constants: HashMap::new(),
            variables: HashMap::new(),
            pointers: HashMap::new(),
            built_in: HashMap::new(),
            body: Vec::new(),
            labels: HashMap::new(),
            functions: HashMap::new(),
            start: 0,
            group: 1,
            wave: u32::MAX,
            report: None,
            shared: HashMap::new(),
            memory,
        };
        let mut rest = &words[5..];
        let mut is_in_function = false;
        while let Some(&first) = rest.first() {
            let (own, next) = rest.split_at((first >> 16) as usize);
            machine.read(first & 0xffff, &own[1..], &mut is_in_function);
            rest = next;
        }
        machine
    }

    fn read(&mut self, op: u32, words: &[u32], is_in_function: &mut bool) {
        // No other word can be that of a type here.
        if let (Some(first), Some(&id)) = (words.first(), words.get(1))
            && let Some(&ty) = self.types.get(first)
        {
            self.of.insert(id, ty);
        }
        if op == op::FUNCTION {
            *is_in_function = true;
            self.functions.insert(words[1], self.body.len());
            return;
        }
        if *is_in_function {
            if op == op::LABEL {
                self.labels.insert(words[0], self.body.len());
            }
            self.body.push(Instruction { op, words: words.to_vec() });
            return;
        }
        match op {
            op::ENTRY_POINT => self.start = words[1],
            op::EXECUTION_MODE if words[1] == 17 => self.group = words[2],
            op::DECORATE if words[1] == 11 => _ = self.built_in.insert(words[0], words[2]),
            op::TYPE_BOOL => _ = self.types.insert(words[0], Ty::Bool),
            op::TYPE_INT => _ = self.types.insert(words[0], Ty::Int(words[1])),
            op::TYPE_FLOAT => _ = self.types.insert(words[0], Ty::Float(words[1])),
            op::TYPE_ARRAY => {
                _ = self
                    .parts
                    .insert(words[0], (number(&self.constants[&words[2]]) as u32, words[1]))
            }
            op::TYPE_POINTER => _ = self.parts.insert(words[0], (1, words[2])),
            op::CONSTANT_TRUE => _ = self.constants.insert(words[1], Value::Number(1)),
            op::CONSTANT_FALSE => _ = self.constants.insert(words[1], Value::Number(0)),
            op::CONSTANT => {
                let high = words.get(3).copied().unwrap_or(0);
                self.constants
                    .insert(words[1], Value::Number(u64::from(words[2]) | (u64::from(high) << 32)));
            }
            op::CONSTANT_NULL => {
                let zero = Value::Number(0);
                let value = match self.parts.get(&words[0]) {
                    Some(&(count, _)) => Value::Many(vec![Some(zero); count as usize]),
                    None => zero,
                };
                self.constants.insert(words[1], value);
            }
            op::CONSTANT_COMPOSITE => {
                let parts = words[2..]
                    .iter()
                    .map(|part| Some(self.constants[part].clone()))
                    .collect();
                self.constants.insert(words[1], Value::Many(parts));
            }
            op::VARIABLE => {
                let value = words.get(3).map(|value| self.constants[value].clone());
                self.variables.insert(words[1], (words[2], value));
                self.pointers.insert(words[1], words[0]);
            }
            _ => {}
        }
    }

    /// Runs so many threads, each of which is given `words`.
    pub fn run(&mut self, threads: u32, words: &[u32]) {
        for first in (0..threads).step_by(self.group as usize) {
            let numbers = first..(first + self.group).min(threads);
            let of_group = self
                .variables
                .iter()
                .filter(|(_, (class, _))| *class == storage::WORKGROUP);
            self.shared = of_group
                .map(|(&id, (_, value))| {
                    let value = value.clone().or_else(|| self.room(self.pointers[&id]));
                    (id, value)
                })
                .collect();
            let mut all: Vec<Thread> = numbers.map(|thread| self.begin(thread, words)).collect();
            loop {
                for thread in all.iter_mut().filter(|thread| thread.stop.is_none()) {
                    thread.stop = Some(self.go_on(thread));
                    if self.report.is_some() {
                        return;
                    }
                }
                let wave = self.wave.min(self.group) as usize;
                let taken = all.chunks_mut(wave).filter_map(|wave| self.take_together(wave)).count();
                if taken > 0 {
                    continue;
                }
                let stop = all[0].stop;
                assert!(all.iter().all(|thread| thread.stop == stop), "only some threads wait");
                if stop == Some(Stop::End) {
                    break;
                }
                all.iter_mut().for_each(|thread| thread.stop = None);
                // Another order may not change what they do, nor may other waves.
                all.reverse();
            }
        }
    }

    /// Does the instruction before which threads of this wave are, with the numbers of them all.
    fn take_together(&self, wave: &mut [Thread]) -> Option<()> {
        let mut wave: Vec<&mut Thread> = wave
            .iter_mut()
            .filter(|thread| thread.stop == Some(Stop::Wave))
            .collect();
        let at = wave.first()?.at;
        assert!(
            wave.iter().all(|thread| thread.at == at),
            "the threads of a wave are apart"
        );
        let Instruction { op, words } = &self.body[at];
        let of_bools = matches!(*op, op::WAVE_ALL | op::WAVE_ANY);
        let (from, is_before) = if of_bools { (words[3], false) } else { (words[4], words[3] == 2) };
        let ty = self.types[&words[0]];
        let all: Vec<u64> = wave.iter().map(|thread| number(&thread.values[&from])).collect();
        for (index, thread) in wave.iter_mut().enumerate() {
            let own = if is_before { &all[..index] } else { &all[..] };
            let made = own.iter().copied().reduce(|a, b| wave_math(*op, ty, a, b)).unwrap_or(0);
            thread.values.insert(words[1], Value::Number(made));
            thread.at += 1;
            thread.stop = None;
        }
        Some(())
    }

    /// What a variable that has no value yet holds: room for its parts, if it has any
    fn room(&self, pointer: u32) -> Option<Value> {
        let (_, to) = self.parts[&pointer];
        self.parts
            .get(&to)
            .map(|&(count, _)| Value::Many(vec![None; count as usize]))
    }

    fn begin(&self, thread: u32, given: &[u32]) -> Thread {
        let mut values: HashMap<u32, Value> = self.constants.clone();
        let mut held: HashMap<u32, Option<Value>> = HashMap::new();
        for (&id, (class, value)) in &self.variables {
            let all = |numbers: &[u32]| {
                Value::Many(
                    numbers
                        .iter()
                        .map(|&number| Some(Value::Number(number.into())))
                        .collect(),
                )
            };
            let value = match *class {
                storage::WORKGROUP => None,
                storage::INPUT if self.built_in[&id] == 29 => Some(Value::Number((thread % self.group).into())),
                storage::INPUT => Some(all(&match self.built_in[&id] {
                    26 => [thread / self.group, 0, 0],
                    27 => [thread % self.group, 0, 0],
                    _ => [thread, 0, 0],
                })),
                // A block with one array
                storage::PUSH_CONSTANT => Some(Value::Many(vec![Some(all(given))])),
                _ => value.clone(),
            };
            held.insert(id, value);
            values.insert(id, Value::Pointer(id, Vec::new()));
        }
        let at = self.functions[&self.start];
        Thread { values, held, at, calls: Vec::new(), stop: None }
    }

    /// Runs `thread` until it ends, or waits for the others.
    fn go_on(&mut self, thread: &mut Thread) -> Stop {
        let Thread { values, held, at, calls, .. } = thread;
        for _ in 0..50_000_000_u64 {
            let Instruction { op, words } = &self.body[*at];
            let words = words.clone();
            let op = *op;
            *at += 1;
            let value = |index: usize| {
                let id = words[index];
                values
                    .get(&id)
                    .unwrap_or_else(|| panic!("%{id} is used before it is there"))
            };
            match op {
                op::LABEL | op::SELECTION_MERGE | op::LOOP_MERGE => {}
                op::CONTROL_BARRIER => return Stop::Barrier,
                op::WAVE_ALL..=op::WAVE_F_MAX => {
                    *at -= 1;
                    return Stop::Wave;
                }
                op::ABORT => {
                    let Value::Many(parts) = value(1) else { panic!("a message is a struct") };
                    let [Some(Value::Many(words))] = &parts[..] else { panic!("it has one array") };
                    let words = words.iter().flatten().map(|word| number(word) as u32);
                    let bytes: Vec<u8> = words.flat_map(u32::to_le_bytes).collect();
                    self.report = Some([&(bytes.len() as u64).to_le_bytes()[..], &bytes].concat());
                    return Stop::Abort;
                }
                op::FUNCTION_CALL => {
                    calls.push((*at, words[1]));
                    *at = self.functions[&words[2]];
                }
                op::RETURN | op::RETURN_VALUE => {
                    let given = (op == op::RETURN_VALUE).then(|| value(0).clone());
                    let Some((next, id)) = calls.pop() else { return Stop::End };
                    values.extend(given.map(|given| (id, given)));
                    *at = next;
                }
                op::BRANCH => *at = self.labels[&words[0]],
                op::BRANCH_CONDITIONAL => {
                    *at = self.labels[&words[if number(value(0)) != 0 { 1 } else { 2 }]];
                }
                op::SWITCH => {
                    let own = number(value(0));
                    let case = words[2..].chunks(2).find(|case| u64::from(case[0]) == own);
                    *at = self.labels[&case.map_or(words[1], |case| case[1])];
                }
                op::VARIABLE => {
                    held.insert(words[1], self.room(words[0]));
                    values.insert(words[1], Value::Pointer(words[1], Vec::new()));
                }
                op::ACCESS_CHAIN => {
                    let Value::Pointer(variable, mut path) = value(2).clone() else { panic!("no pointer") };
                    path.extend(words[3..].iter().map(|index| number(&values[index]) as usize));
                    values.insert(words[1], Value::Pointer(variable, path));
                }
                op::LOAD => {
                    let found = self.load(value(2), words[0], held);
                    values.insert(words[1], found);
                }
                op::STORE => {
                    let (to, from) = (value(0).clone(), value(1).clone());
                    match to {
                        Value::Address(address) => {
                            let bytes = number(&from).to_le_bytes();
                            let at = self.reach(address, words[3]);
                            let size = words[3] as usize;
                            self.memory[at..(at + size)].copy_from_slice(&bytes[..size]);
                        }
                        Value::Pointer(variable, path) => {
                            let shared = self.shared.get_mut(&variable);
                            store(shared.or_else(|| held.get_mut(&variable)), &path, from);
                        }
                        _ => panic!("a store to no pointer"),
                    }
                }
                op::COPY_MEMORY => {
                    let (Value::Pointer(to, _), Value::Pointer(from, _)) = (value(0), value(1)) else {
                        panic!("a copy of no variable")
                    };
                    held.insert(*to, held[from].clone());
                }
                op::MEMORY_BARRIER => {}
                op::ATOMIC_STORE => {
                    let (to, new) = (value(0).clone(), number(value(3)) as u32);
                    self.put_word(&to, new);
                }
                op::ATOMIC_LOAD
                | op::ATOMIC_EXCHANGE
                | op::ATOMIC_COMPARE_EXCHANGE
                | op::ATOMIC_I_ADD
                | op::ATOMIC_I_SUB
                | op::ATOMIC_AND
                | op::ATOMIC_OR
                | op::ATOMIC_XOR => {
                    let of = value(2).clone();
                    let before = self.word(&of);
                    let with = |index: usize| number(value(index)) as u32;
                    let after = match op {
                        op::ATOMIC_LOAD => before,
                        op::ATOMIC_EXCHANGE => with(5),
                        op::ATOMIC_COMPARE_EXCHANGE => {
                            if before == with(7) {
                                with(6)
                            } else {
                                before
                            }
                        }
                        op::ATOMIC_I_ADD => before.wrapping_add(with(5)),
                        op::ATOMIC_I_SUB => before.wrapping_sub(with(5)),
                        op::ATOMIC_AND => before & with(5),
                        op::ATOMIC_OR => before | with(5),
                        _ => before ^ with(5),
                    };
                    self.put_word(&of, after);
                    values.insert(words[1], Value::Number(before.into()));
                }
                op::COMPOSITE_CONSTRUCT => {
                    let parts = words[2..].iter().map(|part| Some(values[part].clone()));
                    let made = Value::Many(parts.collect());
                    values.insert(words[1], made);
                }
                op::BITCAST if let Value::Many(parts) = value(2) => {
                    let parts: Vec<u64> = parts.iter().flatten().map(number).collect();
                    let [low, high] = parts[..] else { panic!("a pair has two parts") };
                    values.insert(words[1], Value::Number(low | (high << 32)));
                }
                // The only type that is no number here is that of a pair.
                op::BITCAST if !self.types.contains_key(&words[0]) => {
                    let all = number(value(2));
                    let parts = [all & u64::from(u32::MAX), all >> 32].map(|part| Some(Value::Number(part)));
                    values.insert(words[1], Value::Many(parts.to_vec()));
                }
                op::COMPOSITE_EXTRACT => {
                    let Value::Many(parts) = value(2) else { panic!("a part of what has none") };
                    let part = parts[words[3] as usize].clone().expect("it is there");
                    values.insert(words[1], part);
                }
                op::U_MUL_EXTENDED | op::S_MUL_EXTENDED => {
                    let (a, b) = (number(value(2)), number(value(3)));
                    // The two parts have the type of the operands, which is that of the pair.
                    let bits = if self.of.get(&words[2]) == Some(&Ty::Int(64)) { 64 } else { 32 };
                    let all = match op {
                        op::U_MUL_EXTENDED => u128::from(a) * u128::from(b),
                        _ => (i128::from(signed(a, bits)) * i128::from(signed(b, bits))) as u128,
                    };
                    let mask = u64::MAX >> (64 - bits);
                    let halves = [all as u64 & mask, (all >> bits) as u64 & mask];
                    values.insert(
                        words[1],
                        Value::Many(halves.map(|half| Some(Value::Number(half))).to_vec()),
                    );
                }
                op::CONVERT_U_TO_PTR => _ = values.insert(words[1], Value::Address(number(value(2)))),
                op::SELECT => {
                    let made = value(if number(value(2)) != 0 { 3 } else { 4 }).clone();
                    values.insert(words[1], made);
                }
                op::EXT_INST => {
                    let args: Vec<u64> = words[4..].iter().map(|arg| number(&values[arg])).collect();
                    let made = Value::Number(known_math(words[3], self.types[&words[0]], &args));
                    values.insert(words[1], made);
                }
                _ => {
                    let args: Vec<u64> = words[2..].iter().map(|arg| number(&values[arg])).collect();
                    let from = self.of.get(&words[2]).copied().unwrap_or(Ty::Other);
                    let made = simple(op, self.types[&words[0]], from, &args);
                    values.insert(words[1], Value::Number(made));
                }
            }
        }
        panic!("a thread does not end");
    }

    /// The word at `of`, which an atomic operation uses
    fn word(&self, of: &Value) -> u32 {
        match of {
            Value::Pointer(..) => number(&self.load(of, 0, &HashMap::new())) as u32,
            _ => {
                let at = self.reach(number(of), 4);
                u32::from_le_bytes(self.memory[at..(at + 4)].try_into().expect("four bytes"))
            }
        }
    }

    fn put_word(&mut self, of: &Value, word: u32) {
        match of {
            Value::Pointer(variable, path) => {
                store(self.shared.get_mut(variable), path, Value::Number(word.into()));
            }
            _ => {
                let at = self.reach(number(of), 4);
                self.memory[at..(at + 4)].copy_from_slice(&word.to_le_bytes());
            }
        }
    }

    fn load(&self, from: &Value, ty: u32, held: &HashMap<u32, Option<Value>>) -> Value {
        match from {
            Value::Address(address) => {
                let size = match self.types[&ty] {
                    Ty::Int(bits) | Ty::Float(bits) => bits / 8,
                    _ => panic!("a load of no number"),
                };
                let at = self.reach(*address, size);
                let mut bytes = [0; 8];
                bytes[..(size as usize)].copy_from_slice(&self.memory[at..(at + (size as usize))]);
                Value::Number(u64::from_le_bytes(bytes))
            }
            Value::Pointer(variable, path) => {
                let mut value = self.shared.get(variable).unwrap_or_else(|| &held[variable]).as_ref();
                for &index in path {
                    let Some(Value::Many(parts)) = value else { panic!("an index into no array") };
                    value = parts[index].as_ref();
                }
                value.cloned().unwrap_or(Value::Nothing)
            }
            _ => panic!("a load from no pointer"),
        }
    }

    /// Where an address is in `memory`, for `size` bytes, which are aligned
    fn reach(&self, address: u64, size: u32) -> usize {
        assert!(
            address.is_multiple_of(size.into()),
            "{address:x} is not aligned for {size} bytes"
        );
        let at = address.checked_sub(START).expect("an address of the memory") as usize;
        assert!(
            (at + (size as usize)) <= self.memory.len(),
            "{address:x} is past the memory"
        );
        at
    }
}

fn store(held: Option<&mut Option<Value>>, path: &[usize], value: Value) {
    let mut to = held.expect("the variable is there");
    for &index in path {
        let Some(Value::Many(parts)) = to else { panic!("an index into no array") };
        to = &mut parts[index];
    }
    *to = Some(value);
}

fn known_math(number: u32, ty: Ty, args: &[u64]) -> u64 {
    let a = args[0];
    match (number, ty) {
        (math::U_MIN, _) => a.min(args[1]),
        (math::FIND_U_MSB, _) => u64::from((a as u32).checked_ilog2().unwrap_or(u32::MAX)),
        (math::FIND_I_LSB, _) => match a {
            0 => u32::MAX.into(),
            _ => a.trailing_zeros().into(),
        },
        (_, Ty::Float(32)) => {
            let [x, y, z] = [0, 1, 2].map(|index| f32::from_bits(args.get(index).copied().unwrap_or(0) as u32));
            let made = match number {
                math::TRUNC => x.trunc(),
                math::F_ABS => x.abs(),
                math::FLOOR => x.floor(),
                math::CEIL => x.ceil(),
                math::SQRT => x.sqrt(),
                math::FMA => x.mul_add(y, z),
                _ => math::early(number, x.into(), y.into()).expect("a known function") as f32,
            };
            made.to_bits().into()
        }
        _ => {
            let [x, y, z] = [0, 1, 2].map(|index| f64::from_bits(args.get(index).copied().unwrap_or(0)));
            let made = match number {
                math::TRUNC => x.trunc(),
                math::F_ABS => x.abs(),
                math::FLOOR => x.floor(),
                math::CEIL => x.ceil(),
                math::SQRT => x.sqrt(),
                math::FMA => x.mul_add(y, z),
                _ => panic!("the function {number}"),
            };
            made.to_bits()
        }
    }
}

/// What a wave makes of the numbers `a` and `b` of two threads, which have the type `ty`
fn wave_math(op: u32, ty: Ty, a: u64, b: u64) -> u64 {
    let bits = if let Ty::Int(bits) = ty { bits } else { 64 };
    let float = |bits: u64| match ty {
        Ty::Float(32) => f32::from_bits(bits as u32).into(),
        _ => f64::from_bits(bits),
    };
    let is = |test: bool| if test { a } else { b };
    match op {
        op::WAVE_ALL => a & b,
        op::WAVE_ANY => a | b,
        op::WAVE_I_ADD => simple(op::I_ADD, ty, ty, &[a, b]),
        op::WAVE_F_ADD => simple(op::F_ADD, ty, ty, &[a, b]),
        op::WAVE_U_MIN => a.min(b),
        op::WAVE_U_MAX => a.max(b),
        op::WAVE_S_MIN => is(signed(a, bits) < signed(b, bits)),
        op::WAVE_S_MAX => is(signed(a, bits) > signed(b, bits)),
        op::WAVE_F_MIN => is((float(a) < float(b)) || float(b).is_nan()),
        op::WAVE_F_MAX => is((float(a) > float(b)) || float(b).is_nan()),
        _ => panic!("the instruction {op}"),
    }
}

/// What an instruction gives that makes a number of the type `ty` of others, the first of which is of
/// the type `from`
fn simple(op: u32, ty: Ty, from: Ty, args: &[u64]) -> u64 {
    let a = args[0];
    let b = args.get(1).copied().unwrap_or(0);
    let bits = match (ty, from) {
        (Ty::Int(bits), _) | (_, Ty::Int(bits)) => bits,
        _ => 64,
    };
    let mask = u64::MAX >> (64 - bits);
    let (i, j) = (signed(a, bits), signed(b, bits));
    let is_single = (ty == Ty::Float(32)) || (from == Ty::Float(32));
    let float = |bits: u64| match is_single {
        true => f32::from_bits(bits as u32).into(),
        false => f64::from_bits(bits),
    };
    let made_float = |value: f64| match ty {
        Ty::Float(32) => (value as f32).to_bits().into(),
        _ => value.to_bits(),
    };
    let from_bits = match from {
        Ty::Int(bits) => bits,
        _ => 32,
    };
    match op {
        op::I_ADD => a.wrapping_add(b) & mask,
        op::I_SUB => a.wrapping_sub(b) & mask,
        op::I_MUL => a.wrapping_mul(b) & mask,
        op::U_DIV => a / b,
        op::U_MOD => a % b,
        op::S_DIV => (i / j) as u64 & mask,
        op::S_REM => (i % j) as u64 & mask,
        op::BITWISE_AND => a & b,
        op::BITWISE_OR => a | b,
        op::BITWISE_XOR | op::LOGICAL_NOT_EQUAL => a ^ b,
        op::LOGICAL_AND => a & b,
        op::LOGICAL_OR => a | b,
        op::LOGICAL_NOT => 1 - a,
        op::LOGICAL_EQUAL | op::I_EQUAL => (a == b).into(),
        op::I_NOT_EQUAL => (a != b).into(),
        op::SHIFT_LEFT_LOGICAL => (a << b) & mask,
        op::SHIFT_RIGHT_LOGICAL => a >> b,
        op::SHIFT_RIGHT_ARITHMETIC => (i >> b) as u64 & mask,
        op::U_LESS => (a < b).into(),
        op::U_LESS_EQUAL => (a <= b).into(),
        op::U_GREATER => (a > b).into(),
        op::U_GREATER_EQUAL => (a >= b).into(),
        op::S_LESS => (i < j).into(),
        op::S_LESS_EQUAL => (i <= j).into(),
        op::S_GREATER => (i > j).into(),
        op::S_GREATER_EQUAL => (i >= j).into(),
        op::BIT_COUNT => a.count_ones().into(),
        op::BIT_REVERSE => (a as u32).reverse_bits().into(),
        op::BITCAST => a,
        op::U_CONVERT => a & mask,
        op::S_CONVERT => signed(a, from_bits) as u64 & mask,
        op::CONVERT_U_TO_F => match ty {
            Ty::Float(32) => (a as f32).to_bits().into(),
            _ => (a as f64).to_bits(),
        },
        op::CONVERT_S_TO_F => match ty {
            Ty::Float(32) => (signed(a, from_bits) as f32).to_bits().into(),
            _ => (signed(a, from_bits) as f64).to_bits(),
        },
        op::CONVERT_F_TO_U => float(a) as u64 & mask,
        op::CONVERT_F_TO_S => float(a) as i64 as u64 & mask,
        op::F_CONVERT => match from {
            Ty::Float(32) => f64::from(f32::from_bits(a as u32)).to_bits(),
            _ => (f64::from_bits(a) as f32).to_bits().into(),
        },
        op::F_NEGATE => made_float(-float(a)),
        op::F_ADD | op::F_SUB | op::F_MUL | op::F_DIV | op::F_REM if is_single => {
            let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
            let made = match op {
                op::F_ADD => x + y,
                op::F_SUB => x - y,
                op::F_MUL => x * y,
                op::F_DIV => x / y,
                _ => x % y,
            };
            made.to_bits().into()
        }
        op::F_ADD => (float(a) + float(b)).to_bits(),
        op::F_SUB => (float(a) - float(b)).to_bits(),
        op::F_MUL => (float(a) * float(b)).to_bits(),
        op::F_DIV => (float(a) / float(b)).to_bits(),
        op::F_REM => (float(a) % float(b)).to_bits(),
        op::F_EQUAL => (float(a) == float(b)).into(),
        op::F_UNORD_NOT_EQUAL => (float(a) != float(b)).into(),
        op::F_LESS => (float(a) < float(b)).into(),
        op::F_LESS_EQUAL => (float(a) <= float(b)).into(),
        op::F_GREATER => (float(a) > float(b)).into(),
        op::F_GREATER_EQUAL => (float(a) >= float(b)).into(),
        _ => panic!("the instruction {op}"),
    }
}
