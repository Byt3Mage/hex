//! The ABI's rules on a fixed table of types. A change to any expected value
//! here is a change to the ABI, and needs a new `ABI_VERSION`.

use core::fmt::Write;

use crate::abi::{
    Fields, Float, Form, Int, Layout, Signature, Tag, Ty, VOID, Variants, field, form, layout, payload_offset, tag,
    words,
};

const I8: Ty = Ty::Int(Int::I8);
const U8: Ty = Ty::Int(Int::U8);
const I16: Ty = Ty::Int(Int::I16);
const I32: Ty = Ty::Int(Int::I32);
const U32: Ty = Ty::Int(Int::U32);
const I64: Ty = Ty::Int(Int::I64);
const U64: Ty = Ty::Int(Int::U64);
const F32: Ty = Ty::Float(Float::F32);
const F64: Ty = Ty::Float(Float::F64);

/// `{ u8, i32, i16 }`: padding after the `u8`, and at the end.
const PADDED: Ty = Ty::Struct(&[U8, I32, I16]);
/// `&str`: an address of bytes, then a length.
const STR: Ty = Ty::Struct(&[Ty::Addr(&Ty::Named("str", &Ty::Unsized(&U8))), U64]);
/// `?i32`: `null`, or an `i32`.
const OPT_I32: Ty = Ty::Union(&[VOID, I32]);
/// A union with a 16-byte payload aligned to 8.
const WIDE_UNION: Ty = Ty::Union(&[VOID, Ty::Struct(&[I64, U8])]);
/// Nine registers' worth: passed in memory.
const NINE: Ty = Ty::Array(&I64, 9);

#[test]
fn layouts_follow_c() {
    let cases: [(Ty, Layout); 12] = [
        (I8, Layout { size: 1, align: 1 }),
        (F32, Layout { size: 4, align: 4 }),
        (F64, Layout { size: 8, align: 8 }),
        (Ty::Addr(&I8), Layout { size: 8, align: 8 }),
        (VOID, Layout { size: 0, align: 1 }),
        (PADDED, Layout { size: 12, align: 4 }),
        (STR, Layout { size: 16, align: 8 }),
        (OPT_I32, Layout { size: 8, align: 4 }),
        (WIDE_UNION, Layout { size: 24, align: 8 }),
        (Ty::Union(&[VOID, U8]), Layout { size: 8, align: 4 }),
        (Ty::Array(&I16, 3), Layout { size: 6, align: 2 }),
        (Ty::Named("game::P", &PADDED), Layout { size: 12, align: 4 }),
    ];
    for (ty, expected) in cases {
        assert_eq!(layout(&ty), expected, "{ty:?}");
    }
}

#[test]
fn offsets_follow_c() {
    assert_eq!([0, 1, 2].map(|i| field(&PADDED, i).0), [0, 4, 8]);
    assert_eq!(payload_offset(&OPT_I32), 4);
    assert_eq!(payload_offset(&WIDE_UNION), 8);
    assert_eq!(payload_offset(&Ty::Union(&[VOID, U8])), 4);
}

#[test]
fn register_forms() {
    let cases: [(Ty, Option<u8>); 11] = [
        (I8, Some(1)),
        (VOID, Some(0)),
        (PADDED, Some(3)),
        (STR, Some(2)),
        (OPT_I32, Some(2)),
        (WIDE_UNION, Some(3)),
        (Ty::Array(&I64, 8), Some(8)),
        (NINE, None),
        (Ty::Struct(&[I64, NINE]), None),
        (Ty::Struct(&[I64; 9]), None),
        (Ty::Struct(&[VOID, I64, VOID]), Some(1)),
    ];
    for (ty, expected) in cases {
        assert_eq!(words(&ty), expected, "{ty:?}");
    }
    let nested = Ty::Struct(&[U8, STR, OPT_I32]);
    assert_eq!([0, 1, 2].map(|i| field(&nested, i).1), [0, 1, 3]);
}

/// The builders, fed each part's form, agree with the walks over whole
/// types.
#[test]
fn builders_match_walks() {
    let mut fields = Fields::new();
    let offsets = [U8, I32, I16].map(|ty| fields.add(form(&ty)).0);
    assert_eq!(offsets, [0, 4, 8]);
    assert_eq!(fields.finish(), form(&PADDED));

    let mut variants = Variants::new();
    variants.add(Form::VOID);
    variants.add(form(&Ty::Struct(&[I64, U8])));
    assert_eq!(variants.finish(), (form(&WIDE_UNION), 8));

    assert_eq!(Form::int(Int::I64).array(9), form(&NINE));
    assert_eq!(VOID_ARRAY_FORM, Form::VOID);
}

/// Many elements of no bytes take no bytes and no registers.
const VOID_ARRAY_FORM: Form = Form::VOID.array(1000);

#[test]
fn integers_extend_by_signedness() {
    assert_eq!(Int::I8.extend(0xFF), u64::MAX);
    assert_eq!(Int::U8.extend(0xFF), 0xFF);
    assert_eq!(Int::I32.extend(0x8000_0000), 0xFFFF_FFFF_8000_0000);
    assert_eq!(Int::U32.extend(0x1_8000_0000), 0x8000_0000);
    assert_eq!(Int::I64.extend(u64::MAX), u64::MAX);
}

/// `struct Node { value: i64, next: ?&Node }`: the recursion passes
/// through the name, so its tag is finite.
static NODE: Ty = Ty::Named("app::Node", &Ty::Struct(&[I64, Ty::Addr(&NODE)]));

#[test]
fn tags_are_nominal_and_structural() {
    let p = Ty::Named("game::P", &PADDED);
    let q = Ty::Named("game::Q", &PADDED);
    assert_ne!(tag(&p), tag(&q));
    assert_eq!(tag(&p), tag(&Ty::Named("game::P", &STR)));
    assert_ne!(tag(&Ty::Addr(&p)), tag(&Ty::Addr(&q)));
    assert_ne!(tag(&I32), tag(&U32));
    assert_ne!(tag(&Ty::Array(&I32, 2)), tag(&Ty::Array(&I32, 3)));
    assert_ne!(tag(&Ty::Struct(&[I32, I32])), tag(&Ty::Union(&[I32, I32])));
    assert_ne!(tag(&Ty::Named("ab", &I8)), tag(&Ty::Named("a", &I8)));
    assert_ne!(
        tag(&Ty::Struct(&[Ty::Named("ab", &I8), Ty::Named("c", &I8)])),
        tag(&Ty::Struct(&[Ty::Named("a", &I8), Ty::Named("bc", &I8)]))
    );
    assert_eq!(tag(&NODE), tag(&Ty::Named("app::Node", &VOID)));
    assert_eq!(alloc::format!("{:?}", Ty::Addr(&NODE)), "Addr(Named(\"app::Node\"))");
}

/// A name written in pieces hashes as the same name written whole.
#[test]
fn names_stream() {
    let mut streamed = Tag::new();
    streamed.addr_of().begin_name();
    let arg = "i32";
    write!(streamed, "game::Box({arg})").unwrap();
    streamed.end_name();
    assert_eq!(streamed.value(), tag(&Ty::Addr(&Ty::Named("game::Box(i32)", &VOID))));
}

/// A signature's tag, described in constant evaluation.
const fn sig(params: &[Ty], result: &Ty) -> u64 {
    let mut sig = Signature::new();
    let mut index = 0;
    while index < params.len() {
        sig.param().ty(&params[index]);
        index += 1;
    }
    sig.result().ty(result);
    sig.finish()
}

#[test]
fn signatures_tell_parameters_from_results() {
    const ONE: u64 = sig(&[I64], &VOID);
    const OTHER: u64 = sig(&[], &I64);
    const SWAPPED: u64 = sig(&[F64, I64], &VOID);
    const BOTH: u64 = sig(&[I64, F64], &VOID);
    assert_ne!(ONE, OTHER);
    assert_ne!(SWAPPED, BOTH);
    assert_eq!(BOTH, sig(&[I64, F64], &VOID));
}

/// The rules run in constant evaluation.
const _: () = {
    assert!(layout(&PADDED).size == 12);
    assert!(field(&PADDED, 2).0 == 8);
    assert!(matches!(words(&STR), Some(2)));
};
