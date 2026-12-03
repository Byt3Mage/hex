use hex_vm::word;

use super::{Config, Gc, Phase, ShapeId, ShapeTable, UnionShape, class::PAGE_SIZE};
use crate::allocator::Allocator;

/// Shapes used by the tests:
/// - `NODE`: 16 bytes, `[next: ptr][value: u64]`
/// - `PTRS`: array of pointers
/// - `TAGGED`: 24 bytes, `[tag: u32][pad][payload: 16 bytes]`; variant 1 is a `NODE`
struct Shapes {
    table: ShapeTable,
    node: ShapeId,
    ptrs: ShapeId,
    tagged: ShapeId,
}

fn shapes() -> Shapes {
    let mut table = ShapeTable::new();
    let node = table.add_struct(16, &[0], &[]);
    let ptr = table.add_struct(8, &[0], &[]);
    let ptrs = table.add_array(ptr, 8);
    let union = UnionShape {
        tag_offset: 0,
        payload_offset: 8,
        variants: vec![ShapeId::LEAF, node],
    };
    let tagged = table.add_struct(24, &[], &[union]);
    Shapes { table, node, ptrs, tagged }
}

fn setup(memory: &mut [u8], config: &Config) -> Shapes {
    let s = shapes();
    let mut allocator = Allocator::new(super::RESERVED);
    Gc::init(memory, &mut allocator, &s.table.encode(), config).unwrap();
    s
}

fn alloc(memory: &mut [u8], size: u64, shape: ShapeId) -> word {
    let obj = Gc::open(memory).unwrap().alloc(size, shape.0 as word).unwrap();
    assert_ne!(obj, 0);
    obj
}

fn write(memory: &mut [u8], at: word, v: word) {
    let at = at as usize;
    memory[at..(at + 8)].copy_from_slice(&v.to_le_bytes());
}

fn read(memory: &[u8], at: word) -> word {
    let at = at as usize;
    u64::from_le_bytes(memory[at..(at + 8)].try_into().unwrap())
}

/// A full stop-the-world collection with `roots` as the only roots.
fn collect(memory: &mut [u8], roots: &[word]) {
    let mut gc = Gc::open(memory).unwrap();
    gc.finish().unwrap();
    assert!(gc.begin_cycle().unwrap());
    for &r in roots {
        gc.mark_root(r).unwrap();
    }
    gc.finish().unwrap();
}

fn used(memory: &mut [u8]) -> u64 {
    Gc::open(memory).unwrap().stats().unwrap().used
}

#[test]
fn unreachable_objects_are_freed_and_reused() {
    let mut memory = vec![0u8; 4 << 20];
    let s = setup(&mut memory, &Config::default());

    let a = alloc(&mut memory, 16, s.node);
    let b = alloc(&mut memory, 16, s.node);
    let garbage = alloc(&mut memory, 16, s.node);
    write(&mut memory, a, b);
    assert_eq!(used(&mut memory), 48);

    collect(&mut memory, &[a]);
    assert_eq!(used(&mut memory), 32);
    assert_eq!(read(&memory, a), b);

    // The freed slot is handed out again, zeroed.
    write(&mut memory, garbage + 8, 7);
    let again = alloc(&mut memory, 16, s.node);
    assert_eq!(again, garbage);
    assert_eq!(read(&memory, again + 8), 0);
}

#[test]
fn interior_pointers_keep_objects_alive() {
    let mut memory = vec![0u8; 4 << 20];
    let s = setup(&mut memory, &Config::default());

    let small = alloc(&mut memory, 16, s.node);
    let large = alloc(&mut memory, 3 * (PAGE_SIZE as u64), ShapeId::LEAF);
    collect(&mut memory, &[small + 8, large + 20_000]);
    assert_eq!(used(&mut memory), 16 + (4 * (PAGE_SIZE as u64)));

    collect(&mut memory, &[]);
    assert_eq!(used(&mut memory), 0);
}

#[test]
fn arrays_are_traced_in_chunks() {
    let mut memory = vec![0u8; 8 << 20];
    let s = setup(&mut memory, &Config::default());

    let count = 2000;
    let array = Gc::open(&mut memory)
        .unwrap()
        .alloc_array(s.ptrs.0 as word, count)
        .unwrap();
    assert_eq!(read(&memory, array), count);
    for i in 0..count {
        let node = alloc(&mut memory, 16, s.node);
        write(&mut memory, array + 8 + (8 * i), node);
    }
    let before = used(&mut memory);

    collect(&mut memory, &[array]);
    assert_eq!(used(&mut memory), before);
}

#[test]
fn union_payloads_are_traced_by_tag() {
    let mut memory = vec![0u8; 4 << 20];
    let s = setup(&mut memory, &Config::default());

    let tagged = alloc(&mut memory, 24, s.tagged);
    let node = alloc(&mut memory, 16, s.node);
    write(&mut memory, tagged, 1);
    write(&mut memory, tagged + 8, node);
    collect(&mut memory, &[tagged]);
    assert_eq!(used(&mut memory), 24 + 16);

    // Variant 0 is a leaf, so the same word no longer counts as a pointer.
    write(&mut memory, tagged, 0);
    collect(&mut memory, &[tagged]);
    assert_eq!(used(&mut memory), 24);
}

#[test]
fn gray_stack_overflow_loses_nothing() {
    let mut memory = vec![0u8; 8 << 20];
    let config = Config { gray_capacity: 2, ..Config::default() };
    let s = setup(&mut memory, &config);

    let count = 300;
    let array = Gc::open(&mut memory)
        .unwrap()
        .alloc_array(s.ptrs.0 as word, count)
        .unwrap();
    for i in 0..count {
        let node = alloc(&mut memory, 16, s.node);
        let child = alloc(&mut memory, 16, s.node);
        write(&mut memory, node, child);
        write(&mut memory, array + 8 + (8 * i), node);
    }
    let before = used(&mut memory);

    collect(&mut memory, &[array]);
    assert_eq!(used(&mut memory), before);
}

#[test]
fn barrier_preserves_the_snapshot() {
    let mut memory = vec![0u8; 4 << 20];
    let s = setup(&mut memory, &Config::default());

    let root = alloc(&mut memory, 16, s.node);
    let old = alloc(&mut memory, 16, s.node);
    write(&mut memory, root, old);

    {
        let mut gc = Gc::open(&mut memory).unwrap();
        assert!(gc.begin_cycle().unwrap());
        gc.mark_root(root).unwrap();
    }

    // The mutator moves `old` into a register and overwrites the only heap pointer to it.
    // The barrier shades it, so it survives this cycle even though no root holds it.
    Gc::open(&mut memory).unwrap().barrier(root).unwrap();
    let fresh = alloc(&mut memory, 16, s.node);
    write(&mut memory, root, fresh);

    Gc::open(&mut memory).unwrap().finish().unwrap();
    assert_eq!(used(&mut memory), 48);

    // The next cycle frees it.
    collect(&mut memory, &[root]);
    assert_eq!(used(&mut memory), 32);
}

#[test]
fn allocation_paces_the_cycle() {
    let mut memory = vec![0u8; 4 << 20];
    let config = Config { step_size: 256, ..Config::default() };
    let s = setup(&mut memory, &config);

    let mut gc = Gc::open(&mut memory).unwrap();
    for _ in 0..1000 {
        gc.alloc(16, s.node.0 as word).unwrap();
    }
    assert!(gc.begin_cycle().unwrap());
    assert_eq!(gc.stats().unwrap().phase, Phase::Mark);

    // Nothing is rooted, so allocation alone drives the cycle through marking and sweeping.
    for _ in 0..1000 {
        gc.alloc(16, s.node.0 as word).unwrap();
        if gc.stats().unwrap().phase == Phase::Idle {
            break;
        }
    }
    let stats = gc.stats().unwrap();
    assert_eq!(stats.phase, Phase::Idle);
    assert!(stats.used < 1000 * 16);
}

#[test]
fn stacks_and_large_spans_return_pages() {
    let mut memory = vec![0u8; 4 << 20];
    setup(&mut memory, &Config::default());

    let mut gc = Gc::open(&mut memory).unwrap();
    let (lo, hi) = gc.alloc_stack(64 << 10).unwrap().unwrap();
    assert_eq!(hi - lo, 64 << 10);
    gc.free_stack(lo).unwrap();
    let (again, _) = gc.alloc_stack(64 << 10).unwrap().unwrap();
    assert_eq!(again, lo);

    // A pointer into a stack is not a heap object.
    gc.begin_cycle().unwrap();
    gc.mark_root((lo + 8) as word).unwrap();
    gc.finish().unwrap();
    assert_eq!(gc.stats().unwrap().used, 0);
}

#[test]
fn exhaustion_returns_null() {
    let mut memory = vec![0u8; 1 << 20];
    let s = setup(&mut memory, &Config::default());
    let mut gc = Gc::open(&mut memory).unwrap();
    let capacity = gc.stats().unwrap().capacity;
    assert_eq!(gc.alloc(capacity, s.node.0 as word).unwrap(), 0);
    assert_eq!(gc.alloc(capacity + 1, s.node.0 as word).unwrap(), 0);
}
