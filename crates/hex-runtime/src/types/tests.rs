//! Rust values through registers and VM memory, and the checks on values
//! coming from the VM. That the ABI types match the compiler's layouts is
//! tested in `hex-lang` (`codegen::host_type_tests`).

use hex_vm::{
    Trap,
    abi::{Int, Ty, tag},
    word,
};

use super::{Bytes, BytesMut, HexType, Ref, Str, Words, WordsMut, traced};
use crate::HOST_INVALID;

#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[hex(name = "test::Shape")]
enum Shape {
    Circle(f32),
    Square(i16),
    Pair { a: u8, b: i64 },
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[repr(u8)]
#[hex(name = "test::Mode")]
enum Mode {
    On = 1,
    Off = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[hex(name = "test::Thing")]
struct Thing {
    flag: bool,
    shape: Shape,
    count: Option<i8>,
    name: Option<Str>,
    owner: Ref<u64>,
}

/// `struct Node { value: i64, next: ?&Node }`: refers to itself.
#[derive(Clone, Copy, Debug, PartialEq, HexType)]
#[hex(name = "test::Node")]
struct Node(i64, Option<Ref<Node>>);

fn thing() -> Thing {
    Thing {
        flag: true,
        shape: Shape::Square(-3),
        count: Some(-1),
        name: Str::from_parts(4096, 5),
        owner: Ref::from_addr(8192).expect("not 0"),
    }
}

/// The value of `T` in `words`.
fn load<T: HexType>(words: &[word]) -> Result<T, Trap> {
    T::load(Words::new(words))
}

/// `value` stored into registers, and loaded back.
fn through_registers<T: HexType + PartialEq + core::fmt::Debug>(value: T) -> Vec<word> {
    let mut words = vec![0; usize::from(T::FORM.words.expect("fits in registers"))];
    value.store(WordsMut::new(&mut words)).expect("room for the value");
    assert_eq!(load::<T>(&words).expect("valid words"), value);
    words
}

/// `value` written into bytes, and read back.
fn through_memory<T: HexType + PartialEq + core::fmt::Debug>(value: T) -> Vec<u8> {
    let mut bytes = vec![0u8; T::FORM.layout.size as usize];
    value.write(BytesMut::new(&mut bytes)).expect("room for the value");
    assert_eq!(T::read(Bytes::new(&bytes)).expect("valid bytes"), value);
    bytes
}

// rule: 12.6.1, 12.6.2
#[test]
fn values_round_trip_through_registers() {
    // Signed scalars are sign-extended; a union's tag comes first, then the
    // variant's payload; `f32` is its bits.
    assert_eq!(
        through_registers(Shape::Circle(1.5))[..2],
        [0, u64::from(1.5f32.to_bits())]
    );
    assert_eq!(through_registers(Shape::Square(-3))[..2], [1, (-3i64) as u64]);
    assert_eq!(through_registers(Shape::Pair { a: 7, b: -2 }), [2, 7, (-2i64) as u64]);
    assert_eq!(through_registers(Shape::None)[0], 3);
    assert_eq!(through_registers(Mode::Off), [3]);
    assert_eq!(through_registers(Some(-1i8)), [1, (-1i64) as u64]);
    assert_eq!(through_registers(Str::from_parts(4096, 5)), [4096, 5]);
    assert_eq!(through_registers(Node(5, Ref::from_addr(64))), [5, 64]);
    // A bool, three registers of union, two of `?i8`, two of `?&str` and
    // one reference: past the limit, so passed in memory.
    assert_eq!(Thing::FORM.words, None);
}

// rule: 12.6.2
#[test]
fn values_round_trip_through_memory() {
    through_memory(thing());
    let bytes = through_memory(Shape::Pair { a: 9, b: 1 << 40 });
    assert_eq!(&bytes[..4], &2u32.to_le_bytes());
    through_memory(Node(-4, Ref::from_addr(32)));
    through_memory([Mode::On, Mode::Off, Mode::On]);
}

#[test]
fn null_optionals() {
    assert_eq!(load::<Option<Str>>(&[0, 0]).expect("null is valid"), None);
    assert_eq!(load::<Option<i32>>(&[0, 0]).expect("null is valid"), None);
    assert_eq!(load::<Option<i32>>(&[1, 7]).expect("a value"), Some(7));
    // A `?&T` is the reference's own address; a `?T` is a union.
    assert_eq!(<Option<Ref<u8>>>::FORM, <Ref<u8>>::FORM);
    assert_eq!(<Option<i32>>::FORM.layout.size, 8);
}

// rule: 12.1.13, 12.3.7, 12.3.8
#[test]
fn invalid_values_from_the_vm_are_refused() {
    let invalid = |result: Result<(), Trap>| matches!(result, Err(Trap::Host(HOST_INVALID)));
    assert!(invalid(load::<bool>(&[2]).map(drop)));
    assert!(invalid(load::<char>(&[0xD800]).map(drop)));
    assert!(invalid(load::<Shape>(&[4, 0, 0]).map(drop)));
    assert!(invalid(load::<Mode>(&[2]).map(drop)));
    assert!(invalid(load::<Ref<u64>>(&[0]).map(drop)));
    assert!(invalid(load::<Option<i32>>(&[2, 0]).map(drop)));
}

/// Whether `result` is the trap for a part outside its view.
fn outside<T>(result: Result<T, Trap>) -> bool {
    matches!(result, Err(Trap::MemoryOOB))
}

// rule: 12.6.1
#[test]
fn views_too_short_for_a_value_trap() {
    // Every move checks its view, built-in or derived, so a value given too
    // few registers or bytes traps where slicing would have panicked.
    assert!(outside(load::<i64>(&[])));
    assert!(outside(load::<Str>(&[4096])));
    assert!(outside(load::<Shape>(&[2, 7])));
    assert!(outside(load::<Option<i32>>(&[1])));
    assert!(outside(Thing::read(Bytes::new(&[1; 8]))));
    assert!(outside(<[u64; 2]>::read(Bytes::new(&[0; 15]))));
    let mut words = [0; 2];
    assert!(outside(Shape::Pair { a: 1, b: 2 }.store(WordsMut::new(&mut words))));
    let mut bytes = [0; 4];
    assert!(outside(thing().write(BytesMut::new(&mut bytes))));
    assert!(outside(1.5f64.write(BytesMut::new(&mut bytes))));
}

/// A hand-written type whose moves reach past the one register and the
/// eight bytes its `TY` gives it.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Overreach(u64);

impl HexType for Overreach {
    const TY: &'static Ty<'static> = &Ty::Int(Int::U64);

    fn load(regs: Words<'_>) -> Result<Self, Trap> {
        regs.word(1).map(Overreach)
    }

    fn store(&self, mut regs: WordsMut<'_>) -> Result<(), Trap> {
        regs.set(1, self.0)
    }

    fn read(bytes: Bytes<'_>) -> Result<Self, Trap> {
        bytes.word(4).map(Overreach)
    }

    fn write(&self, mut bytes: BytesMut<'_>) -> Result<(), Trap> {
        bytes.put(4, &self.0.to_le_bytes())
    }
}

// rule: 12.6.1
#[test]
fn a_type_reaching_past_its_value_traps() {
    // Inside a struct the views stop at the field's own registers and bytes,
    // even when the struct's have room past them.
    assert!(outside(Words::new(&[1, 2, 3]).load::<Overreach>(0)));
    assert!(outside(Bytes::new(&[0; 24]).read::<Overreach>(0)));
    let mut words = [0; 3];
    assert!(outside(WordsMut::new(&mut words).store(0, &Overreach(9))));
    let mut bytes = [0; 24];
    assert!(outside(BytesMut::new(&mut bytes).write(8, &Overreach(9))));
    assert_eq!((words, bytes), ([0; 3], [0; 24]));
}

#[test]
fn types_describe_themselves_for_the_collector() {
    // A recursive type's tag is its name's.
    assert_eq!(
        tag(Node::TY),
        tag(&hex_vm::abi::Ty::Named("test::Node", &hex_vm::abi::VOID))
    );
    assert!(traced(Thing::TY));
    assert!(!traced(Mode::TY));
    let mut found = Vec::new();
    thing().addrs(&mut |addr| found.push(addr));
    assert_eq!(found, [4096, 8192]);
}
