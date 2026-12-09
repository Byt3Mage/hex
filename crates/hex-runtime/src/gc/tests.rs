use hex_vm::{Trap, word};

use super::{Config, Gc, Phase, ShapeId, ShapeTable, Stack, UnionShape, class::PAGE_SIZE};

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
    let node = table.add_struct(16, &[0], &[], &[]);
    let ptr = table.add_struct(8, &[0], &[], &[]);
    let ptrs = table.add_array(ptr, 8);
    let union = UnionShape {
        tag_offset: 0,
        payload_offset: 8,
        variants: vec![ShapeId::LEAF, node],
    };
    let tagged = table.add_struct(24, &[], &[union], &[]);
    Shapes { table, node, ptrs, tagged }
}

fn setup(memory: &mut [u8], config: &Config) -> Shapes {
    let s = shapes();
    Gc::init(memory, super::RESERVED, &s.table.encode(), config).unwrap();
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

// rule: 10.4.4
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

// rule: 10.4.8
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

// rule: 10.4.3, 10.4.5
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

// rule: 10.4.6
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
    let Stack { lo, hi, .. } = gc.alloc_stack(64 << 10).unwrap().unwrap();
    assert_eq!(hi - lo, 64 << 10);
    gc.free_stack(lo).unwrap();
    let Stack { lo: again, .. } = gc.alloc_stack(64 << 10).unwrap().unwrap();
    assert_eq!(again, lo);

    // A pointer into a stack is not a heap object.
    gc.begin_cycle().unwrap();
    gc.mark_root((lo + 8) as word).unwrap();
    gc.finish().unwrap();
    assert_eq!(gc.stats().unwrap().used, 0);
}

// rule: 10.4.7
#[test]
fn exhaustion_returns_null() {
    let mut memory = vec![0u8; 1 << 20];
    let s = setup(&mut memory, &Config::default());
    let mut gc = Gc::open(&mut memory).unwrap();
    let capacity = gc.stats().unwrap().capacity;
    assert_eq!(gc.alloc(capacity, s.node.0 as word).unwrap(), 0);
    assert_eq!(gc.alloc(capacity + 1, s.node.0 as word).unwrap(), 0);
}

/// Every resource on the release list: cell and finalizer, taken from it.
fn take_all(memory: &mut [u8]) -> Vec<(word, u32)> {
    let mut gc = Gc::open(memory).unwrap();
    let mut out = Vec::new();
    while let Some(found) = gc.take_released().unwrap() {
        out.push(found);
    }
    out.sort_unstable();
    out
}

fn alloc_resource(memory: &mut [u8], size: u64, shape: ShapeId, cost: u64) -> word {
    let cell = Gc::open(memory)
        .unwrap()
        .alloc_resource(size, shape.0 as word, cost)
        .unwrap();
    assert_ne!(cell, 0);
    cell
}

fn external(memory: &mut [u8]) -> u64 {
    Gc::open(memory).unwrap().stats().unwrap().external
}

// rule: 12.3.15
#[test]
fn dead_open_resources_are_released_once_then_freed() {
    let mut memory = vec![0u8; 64 * PAGE_SIZE];
    let mut table = ShapeTable::new();
    let small = table.add_final(7);
    let large = table.add_final(9);
    Gc::init(&mut memory, super::RESERVED, &table.encode(), &Config::default()).unwrap();
    let a = alloc_resource(&mut memory, 16, small, 10);
    let b = alloc_resource(&mut memory, 16, small, 20);
    let closed = alloc_resource(&mut memory, 16, small, 40);
    let big = alloc_resource(&mut memory, (2 * PAGE_SIZE) as u64, large, 80);
    assert_eq!(external(&mut memory), 150);
    assert!(super::resource_open(&memory, a).unwrap());

    // Closing takes the cost off, once.
    assert!(Gc::open(&mut memory).unwrap().close_resource(closed).unwrap());
    assert!(!Gc::open(&mut memory).unwrap().close_resource(closed).unwrap());
    assert!(!super::resource_open(&memory, closed).unwrap());
    assert_eq!(external(&mut memory), 110);

    // A live resource is kept; dead open ones are released, and stay
    // allocated on the list; the dead closed one is freed.
    let before = used(&mut memory);
    collect(&mut memory, &[big]);
    assert_eq!(external(&mut memory), 80);
    assert!(super::release_pending(&memory).unwrap());
    assert!(used(&mut memory) < before);
    // A cycle before the list is taken keeps what waits on it.
    collect(&mut memory, &[big]);
    assert_eq!(take_all(&mut memory), [(a, 7), (b, 7)]);
    assert!(!super::release_pending(&memory).unwrap());
    assert!(!super::resource_open(&memory, a).unwrap());

    // The next cycle frees the taken ones, and releases the large one,
    // now dead; once taken, it is freed too, and never released again.
    collect(&mut memory, &[]);
    assert_eq!(take_all(&mut memory), [(big, 9)]);
    assert_eq!(external(&mut memory), 0);
    collect(&mut memory, &[]);
    assert!(take_all(&mut memory).is_empty());
    assert_eq!(used(&mut memory), 0);
}

// rule: 12.3.16
#[test]
fn open_cost_requests_cycles() {
    let mut memory = vec![0u8; 64 * PAGE_SIZE];
    let mut table = ShapeTable::new();
    let shape = table.add_final(0);
    let config = Config { external_threshold: 1000, ..Config::default() };
    Gc::init(&mut memory, super::RESERVED, &table.encode(), &config).unwrap();

    // Small cells that hold much outside the heap ask for a cycle.
    alloc_resource(&mut memory, 8, shape, 600);
    assert!(!Gc::open(&mut memory).unwrap().take_request().unwrap());
    let kept = alloc_resource(&mut memory, 8, shape, 600);
    assert!(Gc::open(&mut memory).unwrap().take_request().unwrap());

    // After a cycle, the threshold follows the open cost: `pause` percent
    // of the 600 still open, 1200, above the least it can be.
    collect(&mut memory, &[kept]);
    take_all(&mut memory);
    assert_eq!(external(&mut memory), 600);
    alloc_resource(&mut memory, 8, shape, 300);
    assert!(!Gc::open(&mut memory).unwrap().take_request().unwrap());
    alloc_resource(&mut memory, 8, shape, 300);
    assert!(Gc::open(&mut memory).unwrap().take_request().unwrap());
}

#[test]
fn linked_shapes_keep_their_ids() {
    use hex_link::{Shape, ShapeId as LinkedId, UnionShape as LinkedUnion};
    // A struct without pointers is a `LEAF` record of its own, so the ids
    // after it still match the linker's.
    let linked = [
        Shape::Leaf,
        Shape::Struct {
            size: 8,
            pointers: Box::new([]),
            unions: Box::new([]),
            arrays: Box::new([]),
        },
        Shape::Struct {
            size: 16,
            pointers: Box::new([0]),
            unions: Box::new([]),
            arrays: Box::new([]),
        },
        Shape::Array { elem: LinkedId(2), stride: 16 },
        Shape::Struct {
            size: 24,
            pointers: Box::new([]),
            unions: Box::new([LinkedUnion {
                tag: 0,
                payload: 8,
                variants: Box::new([LinkedId(1), LinkedId(2)]),
            }]),
            arrays: Box::new([]),
        },
    ];
    let table = ShapeTable::of(&linked).expect("the shapes are well formed");
    let encoded = table.encode();
    let count = u32::from_le_bytes(encoded[0..4].try_into().unwrap());
    assert_eq!(count, 5, "one record per linked shape");
    let record = |i: usize| {
        let at = u32::from_le_bytes(encoded[(8 + (4 * i))..(12 + (4 * i))].try_into().unwrap()) as usize;
        encoded[at]
    };
    // Each record starts with its kind: `LEAF`, `LEAF`, `STRUCT`, `ARRAY`, `STRUCT`.
    assert_eq!([record(0), record(1), record(2), record(3), record(4)], [0, 0, 1, 2, 1]);
}

#[test]
fn inline_arrays_trace_each_element() {
    let mut memory = vec![0u8; 4 << 20];
    let mut table = ShapeTable::new();
    let node = table.add_struct(16, &[0], &[], &[]);
    // `[n: u64][kids: [ptr; 3]]`, the array kept whole in the shape.
    let ptr = table.add_struct(8, &[0], &[], &[]);
    let array = super::ArrayShape { offset: 8, count: 3, stride: 8, elem: ptr };
    let holder = table.add_struct(32, &[], &[], &[array]);
    Gc::init(&mut memory, super::RESERVED, &table.encode(), &Config::default()).unwrap();

    let parent = alloc(&mut memory, 32, holder);
    let first = alloc(&mut memory, 16, node);
    let last = alloc(&mut memory, 16, node);
    let garbage = alloc(&mut memory, 16, node);
    write(&mut memory, parent + 8, first);
    write(&mut memory, parent + 24, last);
    write(&mut memory, first + 8, 11);
    write(&mut memory, last + 8, 33);
    assert_eq!(used(&mut memory), 80);

    collect(&mut memory, &[parent]);
    // Both elements that hold objects keep them; the unreachable one goes.
    assert_eq!(used(&mut memory), 64);
    assert_eq!((read(&memory, first + 8), read(&memory, last + 8)), (11, 33));
    let _ = garbage;
}

#[test]
fn shapes_past_32_bit_offsets_are_refused() {
    use hex_link::{ArrayShape as LinkedArray, Shape, ShapeId as LinkedId};
    let shapes = [
        Shape::Leaf,
        Shape::Struct {
            size: 8,
            pointers: Box::new([0]),
            unions: Box::new([]),
            arrays: Box::new([]),
        },
        Shape::Struct {
            size: 8 << 32,
            pointers: Box::new([]),
            unions: Box::new([]),
            arrays: Box::new([LinkedArray {
                offset: 0,
                count: 1 << 32,
                stride: 8,
                elem: LinkedId(1),
            }]),
        },
    ];
    assert_eq!(ShapeTable::of(&shapes).err(), Some(super::ShapeError::TooLarge));
    // An element after the object's end is malformed, not traced.
    let shapes = [
        Shape::Leaf,
        Shape::Struct {
            size: 8,
            pointers: Box::new([0]),
            unions: Box::new([]),
            arrays: Box::new([]),
        },
        Shape::Struct {
            size: 16,
            pointers: Box::new([]),
            unions: Box::new([]),
            arrays: Box::new([LinkedArray { offset: 8, count: 2, stride: 8, elem: LinkedId(1) }]),
        },
    ];
    assert_eq!(ShapeTable::of(&shapes).err(), Some(super::ShapeError::Malformed));
}

#[test]
fn layout_words_the_program_overwrote_trap() {
    // The collector's own words are in memory unsafe code can write. Whatever they hold,
    // opening the collector or using it traps, and never overflows an address.
    let mut memory = vec![0u8; 1 << 20];
    setup(&mut memory, &Config::default());
    let control = super::mem::read64(&memory, super::ADDR_CONTROL).unwrap() as usize;
    for (at, value) in [
        (super::ADDR_CONTROL, u64::MAX),
        (super::ADDR_CONTROL, u64::MAX - 7),
        (control + super::F_HEAP, u64::MAX - 100),
        (control + super::F_NPAGES, u64::MAX / 2),
        (control + super::F_TABLE, u64::MAX - 3),
        (control + super::F_GRAY, u64::MAX - 15),
        (control + super::F_GRAY_CAP, u64::MAX / 16),
        // No room for a gray object, which would leave marking rescanning forever.
        (control + super::F_GRAY_CAP, 0),
    ] {
        let mut broken = memory.clone();
        broken[at..(at + 8)].copy_from_slice(&value.to_le_bytes());
        assert!(
            matches!(Gc::open(&mut broken), Err(Trap::MemoryOOB)),
            "word {at} = {value}"
        );
    }
    // A shape table moved to the end of the addresses, and a barrier over a range that
    // wraps around them.
    let mut broken = memory.clone();
    let shapes = control + super::F_SHAPES;
    broken[shapes..(shapes + 8)].copy_from_slice(&(u64::MAX - 4).to_le_bytes());
    let mut gc = Gc::open(&mut broken).unwrap();
    assert!(gc.shape_record(0).is_err());
    assert!(matches!(
        gc.mark_range(usize::MAX - 3, usize::MAX),
        Err(Trap::MemoryOOB)
    ));
}

#[test]
fn a_shadow_stack_ending_before_it_starts_traps() {
    // The stack's bounds are words unsafe code can write too: a limit above the base is
    // refused when the stack is read, before marking clamps the pointer between them.
    let mut memory = vec![0u8; 1 << 20];
    setup(&mut memory, &Config::default());
    Gc::open(&mut memory)
        .unwrap()
        .set_stack(Stack { lo: 4096, hi: 8192 }, 8192)
        .unwrap();
    write(&mut memory, super::ADDR_STACK_LIMIT as word, 1 << 40);
    let mut gc = Gc::open(&mut memory).unwrap();
    assert!(matches!(gc.stack(), Err(Trap::MemoryOOB)));
    assert!(matches!(gc.mark_stack(), Err(Trap::MemoryOOB)));
}

#[test]
fn a_gray_stack_holds_one_entry_at_least() {
    let mut memory = vec![0u8; 1 << 20];
    let config = Config { gray_capacity: 0, ..Config::default() };
    assert!(matches!(
        Gc::init(&mut memory, super::RESERVED, &shapes().table.encode(), &config),
        Err(Trap::MemoryOOB)
    ));
}

#[test]
fn a_gray_stack_longer_than_its_capacity_traps() {
    // Marking pops at most the stack's capacity: a length written past it is refused
    // rather than read as entries beyond the stack.
    let mut memory = vec![0u8; 1 << 20];
    setup(&mut memory, &Config::default());
    let a = alloc(&mut memory, 16, shapes().node);
    {
        let mut gc = Gc::open(&mut memory).unwrap();
        gc.begin_cycle().unwrap();
        gc.mark_registers(&[a]).unwrap();
    }
    let control = super::mem::read64(&memory, super::ADDR_CONTROL).unwrap();
    write(&mut memory, control + (super::F_GRAY_LEN as word), 1 << 40);
    assert!(matches!(Gc::open(&mut memory).unwrap().finish(), Err(Trap::MemoryOOB)));
}
