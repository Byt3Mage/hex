//! Tests of merging units' shapes and of linking them against bindings.

use alloc::{
    boxed::Box,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use hex_vm::{Export, Function, RawModule, SyscallInfo, Syscalls, inst, ret, syscall, word};

use crate::{
    ArrayShape, Bindings, FnKind, FunctionBuf, Image, ImportBuf, LinkError, ModuleBuf, NATIVE, Shape, ShapeId,
    SyscallBuf, UnionShape, Unit, load_shape,
};

/// A bytecode function whose code starts at `entry_pc`, returning one word.
fn function(entry_pc: usize) -> FunctionBuf {
    FunctionBuf {
        kind: FnKind::Bytecode { entry_pc },
        narg: 0,
        nret: 1,
        nreg: 2,
    }
}

/// A struct shape of two words, the first a pointer.
fn pair() -> Shape {
    Shape::Struct {
        size: 16,
        pointers: Box::new([0]),
        unions: Box::new([]),
        arrays: Box::new([]),
    }
}

/// A unit named `name` with one function, which loads each of `loads`, its
/// own shape ids, into register 0 in turn, then returns.
fn unit(name: &str, shapes: Vec<Shape>, loads: &[u16]) -> Unit {
    let mut instructions = Vec::new();
    let mut shape_sites = Vec::new();
    for &id in loads {
        shape_sites.push(instructions.len() as u32);
        instructions.extend(load_shape(0, ShapeId(id)));
    }
    instructions.push(ret());
    Unit {
        module: ModuleBuf {
            name: name.to_string(),
            instructions,
            functions: vec![function(0)],
            ..ModuleBuf::default()
        },
        shapes,
        shape_sites,
        resources: Vec::new(),
        type_ids: Vec::new(),
    }
}

/// The shape id the `load_shape` at `at` in `module` loads.
fn loaded(module: &ModuleBuf, at: usize) -> u32 {
    assert_eq!(inst::a(module.instructions[at]), 0, "the site keeps its register");
    module.instructions[at + 1]
}

#[test]
fn every_shape_is_kept_once_and_sites_load_its_merged_id() {
    let first = unit(
        "first",
        vec![Shape::Leaf, pair(), Shape::Array { elem: ShapeId(1), stride: 16 }],
        &[2, 1],
    );
    // The same pair under another id, after a shape the first unit lacks.
    let second = unit(
        "second",
        vec![Shape::Leaf, Shape::Array { elem: ShapeId::LEAF, stride: 8 }, pair()],
        &[2, 1, 0],
    );
    let image = Image::new(vec![first, second]).expect("the units are well formed");
    assert_eq!(
        image.shapes(),
        &[
            Shape::Leaf,
            pair(),
            Shape::Array { elem: ShapeId(1), stride: 16 },
            Shape::Array { elem: ShapeId::LEAF, stride: 8 },
        ]
    );
    let [first, second] = image.modules() else { panic!("two modules") };
    assert_eq!([loaded(first, 0), loaded(first, 3)], [2, 1]);
    assert_eq!([loaded(second, 0), loaded(second, 3), loaded(second, 6)], [1, 3, 0]);
}

#[test]
fn unions_name_merged_variants() {
    let union = |variant| Shape::Struct {
        size: 24,
        pointers: Box::new([]),
        unions: Box::new([UnionShape {
            tag: 0,
            payload: 8,
            variants: Box::new([ShapeId::LEAF, variant]),
        }]),
        arrays: Box::new([]),
    };
    let first = unit("first", vec![Shape::Leaf, pair()], &[1]);
    let second = unit(
        "second",
        vec![
            Shape::Leaf,
            Shape::Array { elem: ShapeId::LEAF, stride: 1 },
            pair(),
            union(ShapeId(2)),
        ],
        &[3],
    );
    let image = Image::new(vec![first, second]).expect("the units are well formed");
    // The union's variant is the pair, which is shape 1 once merged.
    assert_eq!(image.shapes()[3], union(ShapeId(1)));
    assert_eq!(loaded(&image.modules()[1], 0), 3);
}

#[test]
fn malformed_units_are_refused() {
    let forward = unit(
        "forward",
        vec![Shape::Leaf, Shape::Array { elem: ShapeId(2), stride: 8 }, pair()],
        &[],
    );
    assert!(matches!(Image::new(vec![forward]), Err(LinkError::MalformedShapes { module }) if module == "forward"));

    let no_leaf = unit("no_leaf", vec![pair()], &[]);
    assert!(matches!(
        Image::new(vec![no_leaf]),
        Err(LinkError::MalformedShapes { .. })
    ));

    let mut outside = unit("outside", vec![Shape::Leaf], &[0]);
    outside.module.instructions[1] = 5;
    assert!(matches!(
        Image::new(vec![outside]),
        Err(LinkError::MalformedSite { at: 0, .. })
    ));

    let mut stray = unit("stray", vec![Shape::Leaf], &[0]);
    stray.shape_sites.push(3);
    assert!(matches!(
        Image::new(vec![stray]),
        Err(LinkError::MalformedSite { at: 3, .. })
    ));

    // A site listed twice would be rewritten twice, its merged id read
    // back as one of the unit's own.
    let mut twice = unit("twice", vec![Shape::Leaf], &[0]);
    twice.shape_sites.push(0);
    assert!(matches!(
        Image::new(vec![twice]),
        Err(LinkError::RepeatedSite { at: 0, .. })
    ));
}

/// A host with no natives, the syscalls `syscalls` numbered in order, and
/// the resources `resources`.
struct Host {
    syscalls: Vec<(&'static str, u64)>,
    resources: Vec<&'static str>,
}

impl Syscalls for Host {
    fn find(&self, name: &str) -> Option<SyscallInfo> {
        let code = self.syscalls.iter().position(|&(path, _)| path == name)?;
        Some(SyscallInfo {
            code: code as u16,
            sig: self.syscalls[code].1,
            narg: 0,
            nret: 0,
        })
    }

    fn fingerprint(&self) -> u64 {
        0
    }
}

impl Bindings for Host {
    fn natives(&self) -> RawModule<'_> {
        const NONE: [Function; 0] = [];
        const EXPORTS: [Export<'static>; 0] = [];
        RawModule {
            name: NATIVE,
            instructions: &[],
            functions: &NONE,
            handlers: &[],
            imports: &[],
            exports: &EXPORTS,
            syscalls: &[],
            data: &[],
            relocations: &[],
        }
    }

    fn resources(&self) -> impl Iterator<Item = &str> {
        self.resources.iter().copied()
    }

    fn data_start(&self) -> word {
        64
    }
}

/// A unit whose one function calls the native `path`.
fn calls_native(path: &str) -> Unit {
    let mut unit = unit("app", vec![Shape::Leaf], &[]);
    unit.module.imports.push(ImportBuf {
        module: NATIVE.to_string(),
        name: path.to_string(),
        sig: 7,
    });
    unit.module.functions.push(FunctionBuf {
        kind: FnKind::Import { import: 0 },
        narg: 0,
        nret: 0,
        nreg: 0,
    });
    unit
}

/// A unit whose one function makes the syscall `path` with tag `sig`.
fn calls_syscall(path: &str, sig: u64) -> Unit {
    let mut unit = unit("app", vec![Shape::Leaf], &[]);
    let mut code: Vec<u32> = syscall(0, 0, 0, 0).into();
    code.push(ret());
    unit.module.instructions = code;
    unit.module
        .syscalls
        .push(SyscallBuf { name: path.to_string(), sig, narg: 0, nret: 0 });
    unit
}

fn link(units: Vec<Unit>, host: &Host) -> Result<(), LinkError> {
    let image = Image::new(units)?;
    let program = image.program();
    program.link(host).map(|_| ())
}

fn host(syscalls: &[(&'static str, u64)], resources: &[&'static str]) -> Host {
    Host {
        syscalls: syscalls.to_vec(),
        resources: resources.to_vec(),
    }
}

// rule: 12.4.1
#[test]
fn natives_and_syscalls_are_named_by_path() {
    let none = host(&[], &[]);
    assert!(matches!(
        link(vec![calls_native("lib::f")], &none),
        Err(LinkError::NotProvided { kind: "native", path }) if path == "lib::f"
    ));
    assert!(matches!(
        link(vec![calls_syscall("lib::g", 3)], &none),
        Err(LinkError::NotProvided { kind: "syscall", path }) if path == "lib::g"
    ));
    assert!(matches!(
        link(vec![calls_syscall("lib::g", 3)], &host(&[("lib::g", 4)], &[])),
        Err(LinkError::Mismatched { kind: "syscall", path }) if path == "lib::g"
    ));
    assert!(link(vec![calls_syscall("lib::g", 3)], &host(&[("lib::g", 3)], &[])).is_ok());
}

// rule: 12.3.18
#[test]
fn declared_resources_match_provided_ones() {
    let declaring = |paths: &[&str]| {
        let mut unit = unit("app", vec![Shape::Leaf], &[]);
        unit.resources = paths.iter().map(|&path| String::from(path)).collect();
        unit
    };
    assert!(link(vec![declaring(&["fs::File"])], &host(&[], &["fs::File"])).is_ok());
    assert!(matches!(
        link(vec![declaring(&["fs::File"])], &host(&[], &[])),
        Err(LinkError::NotProvided { kind: "resource", path }) if path == "fs::File"
    ));
    assert!(matches!(
        link(vec![declaring(&[])], &host(&[], &["fs::File"])),
        Err(LinkError::Undeclared(path)) if path == "fs::File"
    ));
}

#[test]
fn modules_follow_the_natives() {
    let image = Image::new(vec![
        unit("a", vec![Shape::Leaf], &[]),
        unit("b", vec![Shape::Leaf], &[]),
    ])
    .expect("the units are well formed");
    let program = image.program();
    let none = host(&[], &[]);
    let set = program.link(&none).expect("the modules link");
    let view = set.view();
    assert_eq!(view.find(NATIVE), Some(0));
    assert_eq!([view.find("a"), view.find("b")], [Some(1), Some(2)]);
}

// rule: 12.4.6
#[test]
fn one_type_id_names_one_type() {
    let naming = |name: &str, types: &[(u64, &str)]| {
        let mut unit = unit(name, vec![Shape::Leaf], &[]);
        unit.type_ids = types.iter().map(|&(id, name)| (id, name.to_string())).collect();
        unit
    };
    // The same type in two units is one type.
    let same = [
        naming("a", &[(7, "game::P")]),
        naming("b", &[(7, "game::P"), (9, "List(int)")]),
    ];
    assert!(Image::new(same.to_vec()).is_ok());
    // Two types with one id are refused, and both are named.
    let clash = [naming("a", &[(7, "game::P")]), naming("b", &[(7, "game::Q")])];
    assert!(matches!(
        Image::new(clash.to_vec()),
        Err(LinkError::TypeIdCollision { first, second }) if (first == "game::P") && (second == "game::Q")
    ));
}

/// A unit holding every kind of entry the encoding has.
fn everything() -> Unit {
    let mut unit = unit(
        "everything",
        vec![
            Shape::Leaf,
            pair(),
            Shape::Array { elem: ShapeId(1), stride: 16 },
            Shape::Struct {
                size: 24,
                pointers: Box::new([]),
                unions: Box::new([UnionShape {
                    tag: 0,
                    payload: 8,
                    variants: Box::new([ShapeId::LEAF, ShapeId(1)]),
                }]),
                arrays: Box::new([]),
            },
            Shape::Struct {
                size: 72,
                pointers: Box::new([0]),
                unions: Box::new([]),
                arrays: Box::new([ArrayShape { offset: 8, count: 4, stride: 16, elem: ShapeId(1) }]),
            },
        ],
        &[1, 3, 4],
    );
    let module = &mut unit.module;
    module.imports.push(ImportBuf {
        module: NATIVE.to_string(),
        name: "lib::f".to_string(),
        sig: 7,
    });
    module.functions.push(FunctionBuf {
        kind: FnKind::Import { import: 0 },
        narg: 2,
        nret: 1,
        nreg: 2,
    });
    module
        .exports
        .push(crate::ExportBuf { name: "main".to_string(), function: 0, sig: 11 });
    module.syscalls.push(SyscallBuf {
        name: "lib::g".to_string(),
        sig: 13,
        narg: 1,
        nret: 2,
    });
    module.data = vec![1, 2, 3, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8];
    module.relocations = vec![
        hex_vm::Relocation {
            offset: 8,
            target: hex_vm::RelocTarget::Data { offset: 1 },
        },
        hex_vm::Relocation {
            offset: 16,
            target: hex_vm::RelocTarget::Function { function: 0 },
        },
    ];
    unit.resources = vec!["fs::File".to_string()];
    unit.type_ids = vec![(5, "fs::File".to_string()), (6, "List(é)".to_string())];
    unit
}

#[test]
fn units_read_back_as_written() {
    let unit = everything();
    let bytes = unit.encode().expect("the unit encodes");
    let read = Unit::decode(&bytes).expect("the bytes are a unit");
    // Read back, it encodes to the same bytes.
    assert_eq!(read.encode(), Ok(bytes));
    assert_eq!(read.module.functions, unit.module.functions);
    assert_eq!(read.shapes, unit.shapes);
    assert_eq!(read.shape_sites, unit.shape_sites);
    assert_eq!(read.type_ids, unit.type_ids);
    assert_eq!(read.module.instructions, unit.module.instructions);
    assert_eq!(read.module.relocations, unit.module.relocations);
}

#[test]
fn bytes_that_are_no_unit_are_refused() {
    use crate::DecodeError;
    let bytes = everything().encode().expect("the unit encodes");
    assert_eq!(Unit::decode(b"HXLB").err(), Some(DecodeError::Magic("unit")));
    assert_eq!(Unit::decode(&bytes[..2]).err(), Some(DecodeError::Magic("unit")));
    let mut later = bytes.clone();
    later[4] = 99;
    assert_eq!(
        Unit::decode(&later).err(),
        Some(DecodeError::Version { found: 99, supported: crate::codec::VERSION })
    );
    // Every proper prefix ends early.
    for end in 6..bytes.len() {
        assert_eq!(
            Unit::decode(&bytes[..end]).err(),
            Some(DecodeError::Truncated),
            "cut at {end}"
        );
    }
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(Unit::decode(&longer).err(), Some(DecodeError::Trailing));
}

#[test]
fn library_files_read_back_as_written() {
    use crate::{LibraryFile, source_hash};
    let files = vec![
        (
            "physics.hxl".to_string(),
            "pub fn step(x: int): int { x + 1 }".to_string(),
        ),
        ("physics/collide.hxl".to_string(), "pub fn hit(): int { 1 }".to_string()),
    ];
    let library = LibraryFile {
        compiler: "test".to_string(),
        name: "physics".to_string(),
        sources: source_hash(files.iter().map(|(path, text)| (path.as_str(), text.as_str()))),
        dependencies: vec!["math".to_string()],
        hashes: vec![("math".to_string(), 3), ("time".to_string(), 4)],
        files,
        unit: everything(),
    };
    let bytes = library.encode().expect("the file encodes");
    let read = LibraryFile::decode(&bytes).expect("the bytes are a library file");
    assert_eq!(read.encode(), Ok(bytes.clone()));
    assert_eq!((read.name.as_str(), read.sources), ("physics", library.sources));
    assert_eq!(read.files, library.files);
    assert_eq!(read.unit.encode(), library.unit.encode());
    assert_eq!(
        LibraryFile::decode(&everything().encode().expect("the unit encodes")).err(),
        Some(crate::DecodeError::Magic("library file"))
    );
    for end in 6..bytes.len() {
        assert!(LibraryFile::decode(&bytes[..end]).is_err(), "cut at {end}");
    }
}

#[test]
fn source_hashes_tell_files_apart() {
    use crate::source_hash;
    let hash = |files: &[(&str, &str)]| source_hash(files.iter().copied());
    let one = hash(&[("a.hxl", "fn f() {}")]);
    assert_eq!(one, hash(&[("a.hxl", "fn f() {}")]));
    assert_ne!(one, hash(&[("a.hxl", "fn g() {}")]));
    assert_ne!(one, hash(&[("b.hxl", "fn f() {}")]));
    // Moving text between a path and its file changes the hash.
    assert_ne!(hash(&[("ab", "c")]), hash(&[("a", "bc")]));
}
