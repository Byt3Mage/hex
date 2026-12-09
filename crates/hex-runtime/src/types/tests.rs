//! Rust values through registers and VM memory, and the checks on values
//! coming from the VM. That the ABI types match the compiler's layouts is
//! tested in `hex-lang` (`codegen::host_type_tests`).

use hex_vm::{Trap, abi::tag, word};

use super::{HexType, Ref, Str, traced};
use crate::ABORT_INVALID;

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

/// `value` stored into registers, and loaded back.
fn through_registers<T: HexType + PartialEq + core::fmt::Debug>(value: T) -> Vec<word> {
    let mut words = vec![0; usize::from(T::FORM.words.expect("fits in registers"))];
    value.store(&mut words);
    assert_eq!(T::load(&words).expect("valid words"), value);
    words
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
    let value = thing();
    let mut bytes = vec![0u8; Thing::FORM.layout.size as usize];
    value.write(&mut bytes);
    assert_eq!(Thing::read(&bytes).expect("valid bytes"), value);

    let pair = Shape::Pair { a: 9, b: 1 << 40 };
    let mut bytes = vec![0u8; Shape::FORM.layout.size as usize];
    pair.write(&mut bytes);
    assert_eq!(&bytes[..4], &2u32.to_le_bytes());
    assert_eq!(Shape::read(&bytes).expect("valid bytes"), pair);
}

#[test]
fn null_optionals() {
    assert_eq!(<Option<Str>>::load(&[0, 0]).expect("null is valid"), None);
    assert_eq!(<Option<i32>>::load(&[0, 0]).expect("null is valid"), None);
    assert_eq!(<Option<i32>>::load(&[1, 7]).expect("a value"), Some(7));
    // A `?&T` is the reference's own address; a `?T` is a union.
    assert_eq!(<Option<Ref<u8>>>::FORM, <Ref<u8>>::FORM);
    assert_eq!(<Option<i32>>::FORM.layout.size, 8);
}

// rule: 12.1.13, 12.3.7, 12.3.8
#[test]
fn invalid_values_from_the_vm_are_refused() {
    let invalid = |result: Result<(), Trap>| matches!(result, Err(Trap::Abort(ABORT_INVALID)));
    assert!(invalid(bool::load(&[2]).map(drop)));
    assert!(invalid(char::load(&[0xD800]).map(drop)));
    assert!(invalid(Shape::load(&[4, 0, 0]).map(drop)));
    assert!(invalid(Mode::load(&[2]).map(drop)));
    assert!(invalid(<Ref<u64>>::load(&[0]).map(drop)));
    assert!(invalid(<Option<i32>>::load(&[2, 0]).map(drop)));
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
