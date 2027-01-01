//! A module of SPIR-V as it is written: types, constants, and variables, each once, and the
//! functions. Whoever writes it asks for a type or a constant when it needs one.

use std::collections::BTreeSet;

use hex_syntax::{fx::HashMap, symbol::Symbol};

use super::tidy::tidy;
use crate::types::ty::TyId;

/// The number of an instruction
pub mod op {
    macro_rules! numbers {
        ($($name:ident = $number:literal,)*) => {
            $(pub const $name: u32 = $number;)*
        };
    }

    numbers! {
        UNDEF = 1,
        EXTENSION = 10,
        EXT_INST_IMPORT = 11,
        EXT_INST = 12,
        MEMORY_MODEL = 14,
        ENTRY_POINT = 15,
        EXECUTION_MODE = 16,
        CAPABILITY = 17,
        TYPE_VOID = 19,
        TYPE_BOOL = 20,
        TYPE_INT = 21,
        TYPE_FLOAT = 22,
        TYPE_VECTOR = 23,
        TYPE_ARRAY = 28,
        TYPE_STRUCT = 30,
        TYPE_POINTER = 32,
        TYPE_FUNCTION = 33,
        CONSTANT_TRUE = 41,
        CONSTANT_FALSE = 42,
        CONSTANT = 43,
        CONSTANT_COMPOSITE = 44,
        CONSTANT_NULL = 46,
        FUNCTION = 54,
        FUNCTION_END = 56,
        FUNCTION_CALL = 57,
        VARIABLE = 59,
        LOAD = 61,
        STORE = 62,
        COPY_MEMORY = 63,
        ACCESS_CHAIN = 65,
        DECORATE = 71,
        MEMBER_DECORATE = 72,
        COMPOSITE_CONSTRUCT = 80,
        COMPOSITE_EXTRACT = 81,
        CONVERT_F_TO_U = 109,
        CONVERT_F_TO_S = 110,
        CONVERT_S_TO_F = 111,
        CONVERT_U_TO_F = 112,
        U_CONVERT = 113,
        S_CONVERT = 114,
        F_CONVERT = 115,
        CONVERT_U_TO_PTR = 120,
        BITCAST = 124,
        F_NEGATE = 127,
        I_ADD = 128,
        F_ADD = 129,
        I_SUB = 130,
        F_SUB = 131,
        I_MUL = 132,
        F_MUL = 133,
        U_DIV = 134,
        S_DIV = 135,
        F_DIV = 136,
        U_MOD = 137,
        S_REM = 138,
        F_REM = 140,
        U_MUL_EXTENDED = 151,
        S_MUL_EXTENDED = 152,
        LOGICAL_EQUAL = 164,
        LOGICAL_NOT_EQUAL = 165,
        LOGICAL_OR = 166,
        LOGICAL_AND = 167,
        LOGICAL_NOT = 168,
        SELECT = 169,
        I_EQUAL = 170,
        I_NOT_EQUAL = 171,
        U_GREATER = 172,
        S_GREATER = 173,
        U_GREATER_EQUAL = 174,
        S_GREATER_EQUAL = 175,
        U_LESS = 176,
        S_LESS = 177,
        U_LESS_EQUAL = 178,
        S_LESS_EQUAL = 179,
        F_EQUAL = 180,
        F_UNORD_NOT_EQUAL = 183,
        F_LESS = 184,
        F_GREATER = 186,
        F_LESS_EQUAL = 188,
        F_GREATER_EQUAL = 190,
        SHIFT_RIGHT_LOGICAL = 194,
        SHIFT_RIGHT_ARITHMETIC = 195,
        SHIFT_LEFT_LOGICAL = 196,
        BITWISE_OR = 197,
        BITWISE_XOR = 198,
        BITWISE_AND = 199,
        BIT_REVERSE = 204,
        BIT_COUNT = 205,
        CONTROL_BARRIER = 224,
        MEMORY_BARRIER = 225,
        ATOMIC_LOAD = 227,
        ATOMIC_STORE = 228,
        ATOMIC_EXCHANGE = 229,
        ATOMIC_COMPARE_EXCHANGE = 230,
        ATOMIC_I_ADD = 234,
        ATOMIC_I_SUB = 235,
        ATOMIC_AND = 240,
        ATOMIC_OR = 241,
        ATOMIC_XOR = 242,
        LOOP_MERGE = 246,
        SELECTION_MERGE = 247,
        LABEL = 248,
        BRANCH = 249,
        BRANCH_CONDITIONAL = 250,
        SWITCH = 251,
        RETURN = 253,
        RETURN_VALUE = 254,
        UNREACHABLE = 255,
        WAVE_ALL = 334,
        WAVE_ANY = 335,
        WAVE_I_ADD = 349,
        WAVE_F_ADD = 350,
        WAVE_S_MIN = 353,
        WAVE_U_MIN = 354,
        WAVE_F_MIN = 355,
        WAVE_S_MAX = 356,
        WAVE_U_MAX = 357,
        WAVE_F_MAX = 358,
        ABORT = 5121,
    }
}

/// The number of an instruction of `GLSL.std.450`
pub mod math {
    pub const TRUNC: u32 = 3;
    pub const F_ABS: u32 = 4;
    pub const FLOOR: u32 = 8;
    pub const CEIL: u32 = 9;
    pub const SQRT: u32 = 31;
    pub const U_MIN: u32 = 38;
    pub const FMA: u32 = 50;
    pub const FIND_I_LSB: u32 = 73;
    pub const FIND_U_MSB: u32 = 75;

    /// What such an instruction gives for numbers that are known as a program is compiled. This is
    /// for those that only a library calls, through `core::spirv::math`. The second number is for
    /// those that take two.
    pub fn early(number: u32, x: f64, y: f64) -> Option<f64> {
        Some(match number {
            13 => x.sin(),
            14 => x.cos(),
            15 => x.tan(),
            16 => x.asin(),
            17 => x.acos(),
            18 => x.atan(),
            25 => x.atan2(y),
            26 => x.powf(y),
            27 => x.exp(),
            28 => x.ln(),
            29 => x.exp2(),
            30 => x.log2(),
            _ => return None,
        })
    }
}

/// The number of a storage class
pub mod storage {
    pub const INPUT: u32 = 1;
    pub const OUTPUT: u32 = 3;
    pub const WORKGROUP: u32 = 4;
    pub const PRIVATE: u32 = 6;
    pub const FUNCTION: u32 = 7;
    pub const PUSH_CONSTANT: u32 = 9;
    pub const PHYSICAL: u32 = 5349;
}

/// The number of a capability
pub mod capability {
    pub const SHADER: u32 = 1;
    pub const FLOAT_64: u32 = 10;
    pub const INT_64: u32 = 11;
    pub const INT_64_ATOMICS: u32 = 12;
    pub const WAVES: u32 = 61;
    pub const WAVE_VOTE: u32 = 62;
    pub const WAVE_ARITHMETIC: u32 = 63;
    pub const KEEPS_NAN: u32 = 4466;
    pub const ABORT: u32 = 5120;
    pub const STORAGE_16: u32 = 4433;
    pub const STORAGE_8: u32 = 4448;
    pub const VULKAN_MEMORY_MODEL: u32 = 5345;
    pub const PHYSICAL_ADDRESSES: u32 = 5347;
}

/// The number of an execution mode, for floats of so many bits: zeros keep their sign, and NaN and the
/// infinities are not taken for impossible
const KEEPS_NAN: u32 = 4461;

/// The number of a decoration
pub mod decoration {
    pub const BLOCK: u32 = 2;
    pub const ARRAY_STRIDE: u32 = 6;
    pub const BUILT_IN: u32 = 11;
    pub const OFFSET: u32 = 35;
}

/// Which threads something is for
pub mod scope {
    pub const GROUP: u32 = 2;
    /// Those of a group that the GPU runs together
    pub const WAVE: u32 = 3;
    /// All that work on the same queue of the GPU
    pub const QUEUE_FAMILY: u32 = 5;
}

/// What else an atomic operation or a barrier orders, in bits
pub mod order {
    pub const ACQUIRE: u32 = 0x2;
    pub const RELEASE: u32 = 0x4;
    pub const ACQUIRE_RELEASE: u32 = 0x8;
    /// Memory of the GPU, and that of a group
    pub const MEMORY: u32 = 0x40;
    pub const GROUP_MEMORY: u32 = 0x100;
    /// What was written is there for others, and what others wrote is there.
    pub const AVAILABLE: u32 = 0x2000;
    pub const VISIBLE: u32 = 0x4000;
}

/// What is said of each access of memory that other threads may use, too
pub const SHARED: u32 = 0x20;

/// The name of a type, a value, a variable, or a place in the code
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Id(pub u32);

/// The type of a value that an instruction makes. An integer has no sign: the instruction says how
/// it takes one. Those of less than 32 bits are only in memory of the GPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Bool,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
}

impl Ty {
    pub fn bytes(self) -> u32 {
        match self {
            Ty::Bool | Ty::U8 => 1,
            Ty::U16 => 2,
            Ty::U32 | Ty::F32 => 4,
            Ty::U64 | Ty::F64 => 8,
        }
    }

    pub fn uint(bytes: u64) -> Ty {
        match bytes {
            0 | 1 => Ty::U8,
            2 => Ty::U16,
            3 | 4 => Ty::U32,
            _ => Ty::U64,
        }
    }
}

/// A variable that the functions of a module share, by what `core::spirv::variable` was given
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Outside {
    pub name: Symbol,
    pub storage: u32,
    pub ty: TyId,
    /// Which of the numbers in the type it has
    pub leaf: u32,
}

#[derive(Clone, Default)]
pub struct Module {
    last: u32,
    capabilities: BTreeSet<u32>,
    /// How many bits the floats have that there are
    floats: BTreeSet<u32>,
    math: Option<Id>,
    /// The functions that are entry points
    starts: Vec<Id>,
    entries: Vec<u32>,
    modes: Vec<u32>,
    decorations: Vec<u32>,
    /// Types, constants, and variables
    globals: Vec<u32>,
    functions: Vec<u32>,
    pub outside: HashMap<Outside, Id>,
    /// The variable for each value of the GPU, by its number and its type
    built_in: HashMap<(u32, Id), Id>,
    /// The array and the struct of each `block`, by its length
    blocks: HashMap<u32, (Id, Id)>,
    /// What the CPU gives to the entry point that is being written
    pub given: Option<(Outside, Id)>,
    /// Each type and constant that there is, by its instruction without its name
    known: HashMap<Box<[u32]>, Id>,
    /// The bits of each constant that is a number
    numbers: HashMap<Id, (Ty, u64)>,
}

/// Adds an instruction to `out`.
pub fn push(out: &mut Vec<u32>, op: u32, words: &[u32]) {
    out.push((((words.len() as u32) + 1) << 16) | op);
    out.extend_from_slice(words);
}

/// `text` as an instruction has it: its bytes, and a zero after them
fn text(text: &str) -> Vec<u32> {
    let mut bytes = text.as_bytes().to_vec();
    bytes.resize((bytes.len() + 1).next_multiple_of(4), 0);
    let (words, _) = bytes.as_chunks::<4>();
    words.iter().map(|&word| u32::from_le_bytes(word)).collect()
}

impl Module {
    pub fn id(&mut self) -> Id {
        self.last += 1;
        Id(self.last)
    }

    pub fn need(&mut self, capability: u32) {
        self.capabilities.insert(capability);
    }

    /// The whole module, as a file has it
    pub fn finish(mut self) -> Vec<u32> {
        const MAGIC: u32 = 0x0723_0203;
        const VERSION: u32 = 0x0001_0600;
        const PHYSICAL_64: u32 = 5348;
        const VULKAN: u32 = 3;
        for always in [
            capability::SHADER,
            capability::VULKAN_MEMORY_MODEL,
            capability::PHYSICAL_ADDRESSES,
        ] {
            self.need(always);
        }
        for bits in std::mem::take(&mut self.floats) {
            self.need(capability::KEEPS_NAN);
            for start in self.starts.clone() {
                self.mode(start, KEEPS_NAN, &[bits]);
            }
        }
        let mut out = vec![MAGIC, VERSION, 0, self.last + 1, 0];
        for &capability in &self.capabilities {
            push(&mut out, op::CAPABILITY, &[capability]);
        }
        if self.capabilities.contains(&capability::ABORT) {
            push(&mut out, op::EXTENSION, &text("SPV_KHR_abort"));
        }
        if let Some(Id(math)) = self.math {
            let mut words = vec![math];
            words.extend(text("GLSL.std.450"));
            push(&mut out, op::EXT_INST_IMPORT, &words);
        }
        push(&mut out, op::MEMORY_MODEL, &[PHYSICAL_64, VULKAN]);
        for part in [self.entries, self.modes, self.decorations, self.globals, self.functions] {
            out.extend(part);
        }
        out
    }

    // ---------------------------------------------------------------------
    // Entry points

    pub fn entry(&mut self, stage: u32, function: Id, name: &str, variables: &[Id]) {
        self.starts.push(function);
        let mut words = vec![stage, function.0];
        words.extend(text(name));
        words.extend(variables.iter().map(|id| id.0));
        push(&mut self.entries, op::ENTRY_POINT, &words);
    }

    pub fn mode(&mut self, function: Id, number: u32, operands: &[u32]) {
        push(
            &mut self.modes,
            op::EXECUTION_MODE,
            &[&[function.0, number], operands].concat(),
        );
    }

    /// A function that is given nothing, and gives a `bool` if `gives`
    pub fn function(&mut self, id: Id, gives: bool, variables: &[u32], body: &[u32]) {
        let result = self.result(gives);
        let ty = self.global(op::TYPE_FUNCTION, &[result.0]);
        push(&mut self.functions, op::FUNCTION, &[result.0, id.0, 0, ty.0]);
        let first = self.id();
        push(&mut self.functions, op::LABEL, &[first.0]);
        self.functions.extend(tidy(&[variables, body].concat()));
        push(&mut self.functions, op::FUNCTION_END, &[]);
    }

    /// The type of what a function gives: a `bool`, or nothing
    pub fn result(&mut self, gives: bool) -> Id {
        if gives { self.ty(Ty::Bool) } else { self.global(op::TYPE_VOID, &[]) }
    }

    pub fn decorate(&mut self, id: Id, number: u32, operands: &[u32]) {
        push(
            &mut self.decorations,
            op::DECORATE,
            &[&[id.0, number], operands].concat(),
        );
    }

    /// The variable with the value of the GPU that has this number. An entry point may only have
    /// one for each.
    pub fn built_in(&mut self, number: u32, ty: Id) -> Id {
        if let Some(&known) = self.built_in.get(&(number, ty)) {
            return known;
        }
        let id = self.variable(storage::INPUT, ty, None);
        self.decorate(id, decoration::BUILT_IN, &[number]);
        self.built_in.insert((number, ty), id);
        id
    }

    // ---------------------------------------------------------------------
    // Types

    /// The type that this instruction makes, which is there once.
    fn global(&mut self, op: u32, operands: &[u32]) -> Id {
        let key: Box<[u32]> = [&[op], operands].concat().into();
        if let Some(&known) = self.known.get(&key) {
            return known;
        }
        let id = self.id();
        push(&mut self.globals, op, &[&[id.0], operands].concat());
        self.known.insert(key, id);
        id
    }

    pub fn ty(&mut self, ty: Ty) -> Id {
        match ty {
            Ty::Bool => self.global(op::TYPE_BOOL, &[]),
            Ty::U8 => self.global(op::TYPE_INT, &[8, 0]),
            Ty::U16 => self.global(op::TYPE_INT, &[16, 0]),
            Ty::U32 => self.global(op::TYPE_INT, &[32, 0]),
            Ty::U64 => {
                self.need(capability::INT_64);
                self.global(op::TYPE_INT, &[64, 0])
            }
            Ty::F32 => {
                self.floats.insert(32);
                self.global(op::TYPE_FLOAT, &[32])
            }
            Ty::F64 => {
                self.need(capability::FLOAT_64);
                self.floats.insert(64);
                self.global(op::TYPE_FLOAT, &[64])
            }
        }
    }

    pub fn vector(&mut self, ty: Ty, len: u32) -> Id {
        let ty = self.ty(ty);
        self.global(op::TYPE_VECTOR, &[ty.0, len])
    }

    pub fn array(&mut self, ty: Ty, len: u32) -> Id {
        let ty = self.ty(ty);
        let len = self.number(Ty::U32, len.into());
        self.global(op::TYPE_ARRAY, &[ty.0, len.0])
    }

    /// A struct with two `ty`s
    pub fn pair(&mut self, ty: Ty) -> Id {
        let ty = self.ty(ty);
        self.global(op::TYPE_STRUCT, &[ty.0, ty.0])
    }

    pub fn pointer(&mut self, storage: u32, to: Id) -> Id {
        self.global(op::TYPE_POINTER, &[storage, to.0])
    }

    /// An array of `len` words, and a struct with one, which the CPU fills or reads
    pub fn block(&mut self, len: u32) -> (Id, Id) {
        if let Some(&known) = self.blocks.get(&len) {
            return known;
        }
        let count = len;
        let ty = self.ty(Ty::U32);
        let len = self.number(Ty::U32, len.into());
        // An array of its own, since this one says how far apart its elements are
        let array = self.id();
        push(&mut self.globals, op::TYPE_ARRAY, &[array.0, ty.0, len.0]);
        self.decorate(array, decoration::ARRAY_STRIDE, &[4]);
        let block = self.id();
        push(&mut self.globals, op::TYPE_STRUCT, &[block.0, array.0]);
        self.decorate(block, decoration::BLOCK, &[]);
        push(
            &mut self.decorations,
            op::MEMBER_DECORATE,
            &[block.0, 0, decoration::OFFSET, 0],
        );
        self.blocks.insert(count, (array, block));
        (array, block)
    }

    // ---------------------------------------------------------------------
    // Constants and variables

    /// The number of the type `ty` with these bits. A `bool` is 0 or 1.
    pub fn number(&mut self, ty: Ty, bits: u64) -> Id {
        let own = self.ty(ty).0;
        let (bits, op) = match ty {
            Ty::Bool => (
                u64::from(bits != 0),
                if bits == 0 { op::CONSTANT_FALSE } else { op::CONSTANT_TRUE },
            ),
            _ => (bits & (u64::MAX >> (64 - (8 * ty.bytes()))), op::CONSTANT),
        };
        let words = [bits as u32, (bits >> 32) as u32];
        let words = match ty {
            Ty::Bool => &words[..0],
            Ty::U64 | Ty::F64 => &words[..],
            _ => &words[..1],
        };
        // Not by `global`, since the type comes before the name here
        let key: Box<[u32]> = [&[op, own], words].concat().into();
        if let Some(&known) = self.known.get(&key) {
            return known;
        }
        let id = self.id();
        push(&mut self.globals, op, &[&[own, id.0], words].concat());
        self.known.insert(key, id);
        self.numbers.insert(id, (ty, bits));
        id
    }

    /// The bits of `id`, if it is a number that is known
    pub fn known(&self, id: Id) -> Option<u64> {
        self.numbers.get(&id).map(|&(_, bits)| bits)
    }

    /// An array of the type `ty` with these values
    pub fn composite(&mut self, ty: Id, parts: &[Id]) -> Id {
        let id = self.id();
        let mut words = vec![ty.0, id.0];
        words.extend(parts.iter().map(|part| part.0));
        push(&mut self.globals, op::CONSTANT_COMPOSITE, &words);
        id
    }

    /// The value of the type `ty` in which every number is 0
    pub fn zeros(&mut self, ty: Id) -> Id {
        // Not by `global`, since the type comes before the name here
        let key: Box<[u32]> = [op::CONSTANT_NULL, ty.0].into();
        if let Some(&known) = self.known.get(&key) {
            return known;
        }
        let id = self.id();
        push(&mut self.globals, op::CONSTANT_NULL, &[ty.0, id.0]);
        self.known.insert(key, id);
        id
    }

    /// A variable outside the functions
    pub fn variable(&mut self, storage: u32, ty: Id, value: Option<Id>) -> Id {
        let ty = self.pointer(storage, ty);
        let id = self.id();
        let mut words = vec![ty.0, id.0, storage];
        words.extend(value.map(|value| value.0));
        push(&mut self.globals, op::VARIABLE, &words);
        id
    }

    /// What `GLSL.std.450` is called here
    pub fn math(&mut self) -> Id {
        match self.math {
            Some(known) => known,
            None => {
                let id = self.id();
                *self.math.insert(id)
            }
        }
    }
}
