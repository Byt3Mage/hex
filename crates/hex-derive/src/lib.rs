//! `#[derive(HexType)]`: says which Hexlang type a Rust type is, for
//! `hex_runtime::types::HexType`. The Hexlang type's ABI name is required,
//! since Rust module paths have nothing to do with Hexlang's:
//!
//! ```text
//! #[derive(Clone, Copy, HexType)]
//! #[hex(name = "game::Vec2")]
//! struct Vec2 { x: f32, y: f32 }
//! ```
//!
//! - a struct, with named or positional fields, is a struct, its fields in
//!   order;
//! - an enum with fields is a union: a variant without fields carries
//!   `void`, one field carries that field, and several carry an anonymous
//!   struct of them;
//! - a fieldless enum is a plain enum, backed by its integer `repr` if it
//!   has one and by `i64` otherwise, and valid only at its variants' values.
//!
//! A reference to a struct or union names its name alone (`POINTEE`), so a
//! type may refer to itself. Each field is moved at an offset and a register
//! fixed at compile time (`hex_vm::abi::field`), so the Rust type needs no
//! particular layout, and through views that check the field lies inside
//! the value (`hex_runtime::types::Words` and the rest), so no layout the
//! types describe can make a move panic. Generic types are refused: a generic Rust type cannot
//! build its Hexlang name at compile time.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::{Data, DataEnum, DeriveInput, Error, Fields, Ident, LitStr, Member, Type, parse_macro_input};

#[proc_macro_derive(HexType, attributes(hex))]
pub fn derive_hex_type(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match expand(&input) {
        Ok(tokens) => tokens.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

fn expand(input: &DeriveInput) -> Result<Tokens, Error> {
    if !input.generics.params.is_empty() {
        return Err(Error::new_spanned(
            &input.generics,
            "`HexType` cannot be derived for a generic type",
        ));
    }
    let name = hex_name(input)?;
    let body = match &input.data {
        Data::Struct(data) => structure(&input.ident, &name, &data.fields),
        Data::Enum(data) if data.variants.iter().all(|variant| variant.fields.is_empty()) => {
            plain_enum(input, &name, data)?
        }
        Data::Enum(data) => union(&input.ident, &name, data),
        Data::Union(_) => {
            return Err(Error::new_spanned(&input.ident, "a Rust union has no tag; use an enum"));
        }
    };
    Ok(quote! {
        const _: () = {
            use ::hex_runtime::{
                library::LibraryTypes as __LibraryTypes,
                types::{
                    Bytes as __Bytes, BytesMut as __BytesMut, HexType as __Hex, Words as __Words,
                    WordsMut as __WordsMut, invalid as __invalid,
                },
                vm::{Trap as __Trap, abi as __abi, word as __word},
            };
            #body
        };
    })
}

/// One field: how a value reaches it, and its type.
struct Field {
    member: Member,
    ty: Type,
}

fn fields_of(fields: &Fields) -> Vec<Field> {
    fields
        .members()
        .zip(fields.iter())
        .map(|(member, field)| Field { member, ty: field.ty.clone() })
        .collect()
}

/// `T0::TY` and the rest, by value, for a list of ABI types.
fn tys(fields: &[Field]) -> Vec<Tokens> {
    fields
        .iter()
        .map(|field| {
            let ty = &field.ty;
            quote!(*<#ty as __Hex>::TY)
        })
        .collect()
}

/// The value built of `parts`, one for each of `fields`: `S { a: .. }`,
/// `S(..)` or `S`, for the struct or variant at `path`.
fn build(path: &Tokens, fields: &Fields, parts: Vec<Tokens>) -> Tokens {
    match fields {
        Fields::Named(_) => {
            let names = fields.members();
            quote!(#path { #(#names: #parts),* })
        }
        Fields::Unnamed(_) => quote!(#path(#(#parts),*)),
        Fields::Unit => quote!(#path),
    }
}

/// The parts of `load`, `store`, `read`, `write` and `addrs` that move each
/// of a struct's or variant's fields.
struct Moves {
    load: Vec<Tokens>,
    read: Vec<Tokens>,
    store: Vec<Tokens>,
    write: Vec<Tokens>,
    addrs: Vec<Tokens>,
    reach: Vec<Tokens>,
}

/// The moves of `fields`, laid out as the ABI struct `layout`, from
/// register `reg` and byte `byte` on, through the views `regs` and `bytes`,
/// which check that each field lies inside them. `value(index)` is a
/// reference to each field's value when storing.
fn moves(fields: &[Field], layout: &Tokens, reg: &Tokens, byte: &Tokens, value: impl Fn(usize) -> Tokens) -> Moves {
    let mut out = Moves {
        load: Vec::new(),
        read: Vec::new(),
        store: Vec::new(),
        write: Vec::new(),
        addrs: Vec::new(),
        reach: Vec::new(),
    };
    for (index, field) in fields.iter().enumerate() {
        let ty = &field.ty;
        let at_reg = quote!(const { (#reg) + (__abi::field(&#layout, #index).1 as usize) });
        let at_byte = quote!(const { (#byte) + (__abi::field(&#layout, #index).0 as usize) });
        let value = value(index);
        out.load.push(quote!(regs.load::<#ty>(#at_reg)?));
        out.read.push(quote!(bytes.read::<#ty>(#at_byte)?));
        out.store.push(quote!(regs.store::<#ty>(#at_reg, #value)?;));
        out.write.push(quote!(bytes.write::<#ty>(#at_byte, #value)?;));
        out.addrs.push(quote!(<#ty as __Hex>::addrs(#value, each);));
        out.reach.push(quote!(<#ty as __Hex>::reach(types);));
    }
    out
}

/// A struct: `Named(name, Struct(fields))`.
fn structure(ident: &Ident, name: &LitStr, fields: &Fields) -> Tokens {
    let list = fields_of(fields);
    let tys = tys(&list);
    let layout = quote!((*<#ident as __Hex>::TY));
    let Moves { load, read, store, write, addrs, reach } = moves(&list, &layout, &quote!(0), &quote!(0), |index| {
        let member = &list[index].member;
        quote!(&self.#member)
    });
    let path = quote!(#ident);
    let loaded = build(&path, fields, load);
    let read = build(&path, fields, read);
    quote! {
        impl __Hex for #ident {
            const TY: &'static __abi::Ty<'static> = &__abi::Ty::Named(#name, &__abi::Ty::Struct(&[#(#tys),*]));
            const POINTEE: &'static __abi::Ty<'static> = &__abi::Ty::Named(#name, &__abi::VOID);

            #[allow(unused_variables)]
            fn load(regs: __Words<'_>) -> ::core::result::Result<Self, __Trap> {
                ::core::result::Result::Ok(#loaded)
            }

            #[allow(unused_mut, unused_variables)]
            fn store(&self, mut regs: __WordsMut<'_>) -> ::core::result::Result<(), __Trap> {
                #(#store)*
                ::core::result::Result::Ok(())
            }

            #[allow(unused_variables)]
            fn read(bytes: __Bytes<'_>) -> ::core::result::Result<Self, __Trap> {
                ::core::result::Result::Ok(#read)
            }

            #[allow(unused_mut, unused_variables)]
            fn write(&self, mut bytes: __BytesMut<'_>) -> ::core::result::Result<(), __Trap> {
                #(#write)*
                ::core::result::Result::Ok(())
            }

            fn addrs(&self, each: &mut impl FnMut(__word)) {
                #(#addrs)*
            }

            fn reach(types: &mut __LibraryTypes) {
                if types.object::<Self>() {
                    #(#reach)*
                }
            }
        }
    }
}

/// A fieldless enum: `Named(name, Int(backing))`, valid at its variants'
/// values only.
fn plain_enum(input: &DeriveInput, name: &LitStr, data: &DataEnum) -> Result<Tokens, Error> {
    let ident = &input.ident;
    let backing = backing(input)?;
    let variants = data.variants.iter().map(|variant| &variant.ident);
    let checks = variants.map(|variant| {
        quote! {
            if value == (#ident::#variant as #backing) {
                return ::core::result::Result::Ok(#ident::#variant);
            }
        }
    });
    Ok(quote! {
        /// The variant whose value is `value`.
        fn __variant(value: #backing) -> ::core::result::Result<#ident, __Trap> {
            #(#checks)*
            ::core::result::Result::Err(__invalid())
        }

        impl __Hex for #ident {
            const TY: &'static __abi::Ty<'static> = &__abi::Ty::Named(#name, <#backing as __Hex>::TY);

            fn load(regs: __Words<'_>) -> ::core::result::Result<Self, __Trap> {
                __variant(<#backing as __Hex>::load(regs)?)
            }

            fn store(&self, regs: __WordsMut<'_>) -> ::core::result::Result<(), __Trap> {
                <#backing as __Hex>::store(&(*self as #backing), regs)
            }

            fn read(bytes: __Bytes<'_>) -> ::core::result::Result<Self, __Trap> {
                __variant(<#backing as __Hex>::read(bytes)?)
            }

            fn write(&self, bytes: __BytesMut<'_>) -> ::core::result::Result<(), __Trap> {
                <#backing as __Hex>::write(&(*self as #backing), bytes)
            }
        }
    })
}

/// An enum with fields: `Named(name, Union(payloads))`. A payload of
/// several fields is an anonymous struct of them.
fn union(ident: &Ident, name: &LitStr, data: &DataEnum) -> Tokens {
    let mut payloads = Vec::new();
    let (mut load, mut read, mut store, mut write, mut addrs, mut reach) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (tag, variant) in data.variants.iter().enumerate() {
        let tag32 = tag as u32;
        let tag64 = tag as u64;
        let list = fields_of(&variant.fields);
        // The payload's own layout: the one field's type, or an anonymous
        // struct of all of them.
        let layout = match list.len() {
            0 => {
                payloads.push(quote!(__abi::VOID));
                quote!(__abi::VOID)
            }
            1 => {
                let ty = &list[0].ty;
                payloads.push(quote!(*<#ty as __Hex>::TY));
                quote!(__abi::Ty::Struct(&[*<#ty as __Hex>::TY]))
            }
            _ => {
                let tys = tys(&list);
                let payload = quote!(__abi::Ty::Struct(&[#(#tys),*]));
                payloads.push(payload.clone());
                payload
            }
        };
        let bound: Vec<Ident> = (0..list.len()).map(|index| format_ident!("__f{}", index)).collect();
        let moves = moves(&list, &layout, &quote!(1), &quote!(__PAYLOAD), |index| {
            let bound = &bound[index];
            quote!(&#bound)
        });
        let variant_ident = &variant.ident;
        let path = quote!(#ident::#variant_ident);
        let pattern = build(
            &path,
            &variant.fields,
            bound.iter().map(|bound| quote!(#bound)).collect(),
        );
        let loaded = build(&path, &variant.fields, moves.load);
        let read_value = build(&path, &variant.fields, moves.read);
        let (moved_store, moved_write, moved_addrs) = (moves.store, moves.write, moves.addrs);
        reach.extend(moves.reach);
        load.push(quote!(#tag64 => #loaded,));
        read.push(quote!(#tag32 => #read_value,));
        store.push(quote! {
            #[allow(unused_variables)]
            #pattern => {
                regs.set(0, #tag64)?;
                #(#moved_store)*
            }
        });
        write.push(quote! {
            #[allow(unused_variables)]
            #pattern => {
                bytes.write::<u32>(0, &#tag32)?;
                #(#moved_write)*
            }
        });
        addrs.push(quote! {
            #[allow(unused_variables)]
            #pattern => {
                #(#moved_addrs)*
            }
        });
    }
    quote! {
        /// Where the payload starts in memory.
        const __PAYLOAD: usize = __abi::payload_offset(<#ident as __Hex>::TY) as usize;

        impl __Hex for #ident {
            const TY: &'static __abi::Ty<'static> = &__abi::Ty::Named(#name, &__abi::Ty::Union(&[#(#payloads),*]));
            const POINTEE: &'static __abi::Ty<'static> = &__abi::Ty::Named(#name, &__abi::VOID);

            fn load(regs: __Words<'_>) -> ::core::result::Result<Self, __Trap> {
                ::core::result::Result::Ok(match regs.word(0)? {
                    #(#load)*
                    _ => return ::core::result::Result::Err(__invalid()),
                })
            }

            fn store(&self, mut regs: __WordsMut<'_>) -> ::core::result::Result<(), __Trap> {
                match *self {
                    #(#store)*
                }
                ::core::result::Result::Ok(())
            }

            fn read(bytes: __Bytes<'_>) -> ::core::result::Result<Self, __Trap> {
                ::core::result::Result::Ok(match bytes.read::<u32>(0)? {
                    #(#read)*
                    _ => return ::core::result::Result::Err(__invalid()),
                })
            }

            fn write(&self, mut bytes: __BytesMut<'_>) -> ::core::result::Result<(), __Trap> {
                match *self {
                    #(#write)*
                }
                ::core::result::Result::Ok(())
            }

            fn addrs(&self, each: &mut impl FnMut(__word)) {
                match *self {
                    #(#addrs)*
                }
            }

            fn reach(types: &mut __LibraryTypes) {
                if types.object::<Self>() {
                    #(#reach)*
                }
            }
        }
    }
}

/// The ABI name from `#[hex(name = "...")]`.
fn hex_name(input: &DeriveInput) -> Result<LitStr, Error> {
    let mut name = None;
    for attr in input.attrs.iter().filter(|attr| attr.path().is_ident("hex")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("name") {
                name = Some(meta.value()?.parse::<LitStr>()?);
                Ok(())
            } else {
                Err(meta.error("expected `name = \"...\"`"))
            }
        })?;
    }
    name.ok_or_else(|| Error::new_spanned(&input.ident, "`HexType` needs `#[hex(name = \"package::Type\")]`"))
}

/// A plain enum's backing type: its integer `repr`, or `i64`.
fn backing(input: &DeriveInput) -> Result<Ident, Error> {
    let mut found = None;
    for attr in input.attrs.iter().filter(|attr| attr.path().is_ident("repr")) {
        attr.parse_nested_meta(|meta| {
            if let Some(ident) = meta.path.get_ident()
                && matches!(
                    ident.to_string().as_str(),
                    "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
                )
            {
                found = Some(ident.clone());
            }
            Ok(())
        })?;
    }
    Ok(found.unwrap_or_else(|| Ident::new("i64", proc_macro2::Span::call_site())))
}
