//! The runtime's Rust types describe Hexlang types by the VM's ABI
//! (`hex_runtime::types`). These tests write the same types in Hexlang and
//! as Rust `HexType`s and require the two sides to agree on everything a
//! call or the collector depends on: the layout, how many registers a call
//! passes the value in, the pointer offsets and unions the collector traces,
//! and the signature tags.

use hex_runtime::{
    library::shapes::traced,
    types::{HexList, HexString, HexType, Ref, RefMut, Slice, SliceMut, Str, signature},
};
use hex_vm::abi::Ty;

use super::hash;
use crate::{db::Db, sema::test_support::probe, sema::ty::TyId};

#[derive(Clone, Copy, HexType)]
#[hex(name = "app::P")]
struct P {
    x: i64,
    flag: bool,
    name: Str,
}

#[derive(Clone, Copy, HexType)]
#[repr(u8)]
#[hex(name = "app::E")]
#[allow(dead_code)]
enum E {
    A = 1,
    B = 3,
}

#[derive(Clone, Copy, HexType)]
#[hex(name = "app::U")]
#[allow(dead_code)]
enum U {
    A(i64),
    B,
}

#[derive(Clone, Copy, HexType)]
#[hex(name = "app::Big")]
struct Big {
    a: [i64; 10],
}

#[derive(Clone, Copy, HexType)]
#[hex(name = "app::W")]
struct W {
    small: u8,
    u: U,
    o: Option<i32>,
    r: Ref<P>,
    pair: [u16; 3],
}

const SRC: &str = "struct P { x: int, flag: bool, name: &str }
                   enum(u8) E { A = 1, B = 3 }
                   union U { a: int, b }
                   struct Big { a: [int; 10] }
                   struct W { small: u8, u: U, o: ?i32, r: &P, pair: [u16; 3] }
                   fn probe(a: i64, b: u8, c: bool, d: char, e: f32, f: &str, g: &[u8], h: &mut [i64],
                            i: List(i64), j: String, k: ?&P, l: ?i32, m: [i32; 3], n: E, o: U, p: P,
                            q: Big, r: &mut List(P), s: W, t: ?&str, u: void, v: f64) {}";

/// The Rust side of each of `probe`'s parameters, in order.
const TYS: [&Ty; 22] = [
    i64::TY,
    u8::TY,
    bool::TY,
    char::TY,
    f32::TY,
    Str::TY,
    <Slice<u8>>::TY,
    <SliceMut<i64>>::TY,
    <HexList<i64>>::TY,
    HexString::TY,
    <Option<Ref<P>>>::TY,
    <Option<i32>>::TY,
    <[i32; 3]>::TY,
    E::TY,
    U::TY,
    P::TY,
    Big::TY,
    <RefMut<HexList<P>>>::TY,
    W::TY,
    <Option<Str>>::TY,
    <()>::TY,
    f64::TY,
];

/// Requires the compiler's view of `ty` and the ABI's of `abi` to agree.
fn agree(db: &mut Db, ty: TyId, abi: &Ty) {
    let compiled = db.layout(ty);
    let form = hex_vm::abi::form(abi);
    assert_eq!(
        (compiled.size, compiled.align, compiled.words),
        (form.layout.size, form.layout.align, form.words),
        "layout of {abi:?}"
    );
    let traced = traced(abi);
    assert_eq!(compiled.pointers.to_vec(), traced.pointers, "pointers of {abi:?}");
    let compiled_unions: Vec<(u64, u64, usize)> = compiled
        .unions
        .iter()
        .map(|u| (u.tag, u.payload, u.variants.len()))
        .collect();
    let traced_unions: Vec<(u64, u64, usize)> = traced
        .unions
        .iter()
        .map(|&(tag, payload, variants)| (tag, payload, variants.len()))
        .collect();
    assert_eq!(compiled_unions, traced_unions, "unions of {abi:?}");
}

#[test]
fn rust_types_are_laid_out_as_the_compiler_lays_out_hexlang_types() {
    let (mut db, _, params) = probe(SRC);
    for (&ty, abi) in params.iter().zip(TYS) {
        agree(&mut db, ty, abi);
    }
}

#[test]
fn signature_tags_agree() {
    let (mut db, _, params) = probe(SRC);
    let ret = db.types.prim(crate::sema::ty::Prim::I64);
    let compiled = hash::signature_tag(&db, &params, ret);
    let described = signature(&TYS.map(|ty| *ty), i64::TY);
    assert_eq!(compiled, described);
}
