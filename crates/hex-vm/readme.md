# hex-vm

A register-based bytecode VM in Rust. `no_std`, with no allocation in the
interpreter and zero `unsafe` blocks. Built for embedded targets and game
scripting, where you run one small VM per device or script.

```toml
[features]
default = ["std"]   # std  => alloc + std error impls
alloc = []          # HeapVM, ModuleSetBuf, Module::verify_alloc, disassembler
```

## Targeting hex in five steps

1. Emit a `RawModule`: instructions, function table, handler table, imports,
   exports and syscalls.
2. Verify it with `Module::verify(raw, scratch)` (or `verify_alloc`). This is
   the only way to get a `Module`.
3. Link modules into a set with `link_modules(...)`, `link_syscalls(...)` and
   `ModuleSet::new(...)`, or with `ModuleSetBuf::link(vec, &host, data_start)`.
   A program with a single module and no imports or syscalls can use
   `ModuleSet::single(&module)`.
4. Create a VM with `HeapVM::new(regs)` or `VM::from_parts(regs, frames)`,
   then call `vm.set_entry(set, module_id, function_id, args)`.
5. Loop on `run(vm.runner(), set, &mut host, &mut memory)` until you get a
   terminal outcome.

```rust
let module = Module::verify_alloc(raw)?;
let set    = ModuleSetBuf::link(vec![engine, module], &host, 8)?;
let mut vm = HeapVM::from_entry(set.view(), 1, main_id, &[], 1024)?;
loop {
    match hex_vm::run(vm.runner(), set.view(), &mut host, &mut mem)? {
        RunOutcome::Completed   => break,                        // returns in vm.registers(..nret)
        RunOutcome::Suspended   => { /* host work, then resume */ }
        RunOutcome::OutOfBudget => vm.set_budget(SLICE),
        RunOutcome::Trapped(t)  => return Err(t.into()),
    }
}
```

## Execution model

- **Values.** Every register holds a 64-bit `word`. Types are not tagged at
  runtime, so each opcode decides how it reads its operands (u64, i64, f64,
  bool).
- **Registers.** All frames share one register file. Each frame has a window
  `r0..nreg` starting at its `base`. A call traps with `StackOverflow` if the
  callee's window (`nreg` for bytecode, `max(narg, nret)` for native functions
  and syscalls) doesn't fit.
- **Frames.** Frames are held in a fixed-size frame slab. The VM never grows
  storage, instead it traps with `StackOverflow` when it runs out.
- **Memory.** One linear byte array (`&mut [u8]`) passed to `run`. All modules
  in a set share the same memory. Little-endian. Every access is bounds-checked, and an out-of-bounds access traps with `MemoryOOB`. The VM has no heap allocator or GC; a language runtime can implement those.
- **Addressable locals** go on a shadow stack that the compiler manages inside
  linear memory, the same approach as Wasm and Clang. The VM knows nothing
  about it.

## Instruction encoding

Each instruction is a 32-bit word with an 8-bit opcode in the low byte.

| Format | Layout                         | Used by                          |
|--------|--------------------------------|----------------------------------|
| ABC    | `op · a(8) · b(8) · c(8)`      | most ops                         |
| ABx    | `op · a(8) · bx(16)`           | LOADI, JMP_T/F, CALL, JTABLE, FREF |
| Ax     | `op · ax(24)`                  | JMP, RET, HALT                   |

Some instructions are followed by extra words:

| Instruction            | Extra words                               |
|------------------------|-------------------------------------------|
| `LOADW`, `*K` ops      | 2 (a 64-bit constant, low word first)     |
| compare-branches `J*`  | 1 (absolute target pc)                    |
| `SYSCALL`              | 1 (index into the module's syscall table) |
| `JTABLE r, #n`         | n + 1 (default target, then n case targets) |

All jump targets are absolute pcs within the module.

## Instruction set

| Group        | Opcodes |
|--------------|---------|
| Moves        | `COPY`, `LOADI` (±32767), `LOADW` (64-bit) |
| Integer      | `ADD SUB MUL` (wrapping), `SDIV SREM UDIV UREM` (divide by zero traps; `MIN / -1` wraps), `ADDI SUBI MULI` (imm8), `ADDK SUBK MULK`, `ADDO SUBO MULO UADDO USUBO UMULO` (signed and unsigned; throw the following word on overflow) |
| Bitwise      | `AND OR XOR SHL LSHR ASHR` (shift amount taken mod 64), `INOT` |
| Float (f64)  | `FADD FSUB FMUL FDIV FREM FNEG`, `FADDK FSUBK FMULK FDIVK` |
| Compare      | `EQ NE`, `SLT SGT SLE SGE`, `ULT UGT ULE UGE`, `FEQ FNE FLT FGT FLE FGE`, `BNOT` |
| Convert      | `ITOF UTOF FTOI FTOU` (saturating, NaN becomes 0), `F32TOF64 F64TOF32`, `SEXT8 SEXT16 SEXT32` |
| Branch       | `JMP`, `JMP_T JMP_F`, compare-and-branch `JEQ … JFGE`, `JTABLE` |
| Memory       | `LOAD`/`STORE` (word), `LOAD8/16/32{S,U}`, `STORE8/16/32`. Address is `R[b] + c`, where `c` is a byte offset 0–255 |
| Bulk memory  | `MCOPY dst, src, len` (memmove), `MFILL dst, byte, len`, `MSIZE` |
| Calls        | `CALL TCALL` (by function id), `CALLR TCALLR` (by function reference), `FREF`, `RET`, `SYSCALL` |
| Control      | `THROW`, `UNREACHABLE`, `HALT` |

`f32` values exist only in memory and as raw bits in a register. To work with
one, load it with `LOAD32U` and widen it with `F32TOF64`, do the arithmetic in
f64, then narrow with `F64TOF32` and store it with `STORE32`.

## Calling convention

- `CALL a, #f`: the caller puts the arguments in its own `r[a..a+narg]`. The
  callee's frame starts at that register, so the callee sees them as
  `r0..narg`.
- Results: the callee leaves them in its `r0..nret` and executes `RET`. The
  caller finds them in `r[a..a+nret]`. `RET` doesn't copy anything; caller and
  callee share those registers.
- `TCALL a, #f`: copies `r[a..a+narg]` down to `r0`, then replaces the current
  frame with the callee. No frame is pushed.
- Function references: `FREF r, #f` produces a reference that includes the
  module, `(module << 16) | function`. Calling through a reference
  (`CALLR`/`TCALLR`) is how callbacks across modules work. Never store a raw
  function id in a register and call through it.
- Native callees and syscalls use the same argument/result window
  (`base..base+max(narg, nret)`).
- `SYSCALL a, narg, nret, !s`: calls the host with the window at `r[a]`,
  `narg` arguments and `nret` results; `!s` (the word after the instruction)
  indexes the module's syscall table. The host answers with
  `Host::syscall(code, ctx)`, returning `Continue`, `Suspend` or `Trap`. A
  suspended syscall resumes at the next instruction; the host writes the
  results before calling `run` again.

| Function kind | Behaviour |
|---------------|-----------|
| `Hxvm`   | bytecode; pushes a frame |
| `Native` | `fn(Ctx) -> Flow<!>`. Synchronous: gets the register window and memory, can only `Continue` or `Trap` |
| `Extern` | an import; resolved through the module set at call time |

## Modules and linking

- A **`Module`** is immutable, borrowed and shareable. Put it in ROM, or share
  one copy between every VM.
- Imports name `(module name, export name)`. Each imported function sits in the
  importer's function table as `Extern { import }` and is called like a local
  function.
- `link_modules` resolves every import to a direct `Link` to a function defined
  in another module. **An export can't name an import (no re-exports).**
- Syscalls name the host's syscall and carry a signature tag and the register
  counts their `SYSCALL`s pass. `link_syscalls` asks the host
  (`Syscalls::find`) for each name's syscode, tag and counts; a name the host
  doesn't answer, or a different tag or count, fails to link. A module keeps
  names, not syscodes, so one module links against any host that answers
  them. The linked set records the host's `Syscalls::fingerprint`
  (`ModuleSet::host`), so a host can refuse a set linked against syscodes it
  gives other meanings.
  Imports and exports each carry an opaque `sig` tag computed by the compiler
  from the function's signature, and linking fails with `SignatureMismatch`
  unless they're equal. The VM never interprets the tag; a language that
  doesn't need the check can use `0`.
- A **`ModuleSet`** is a `Copy` view over the modules and their links. Module
  ids are positions in the set. The VM stores only ids, never references, so
  it doesn't borrow the set between `run` calls.
- Load or unload modules only between `run` calls. Only unload a module once no
  VM has a frame in it. Every `run` must be given a set in which the VM's
  module ids still refer to the same modules.
- A static linker that merges modules into one is optional and needs no
  support from the VM.

## Verification invariants

`Module::verify` checks these, once per module, in time linear in its size.

1. **Layout.** Bytecode functions appear in id order with strictly increasing
   `entry_pc`, the first at pc 0. Each function's code runs to the next one's
   entry, so together they cover all the code. `narg, nret <= nreg`.
2. **Decoding.** Every opcode is known, and every extra word lies inside its
   function.
3. **Control flow.** Every jump, table entry and handler target is the start of
   an instruction in the same function. Every function ends with a
   terminator: `RET TCALL TCALLR JMP JTABLE HALT THROW UNREACHABLE`.
4. **Registers.** Every operand is below `nreg`. For `CALL`/`TCALL` to a
   non-extern function, `a + callee.narg <= nreg`. For `SYSCALL`,
   `a + max(narg, nret) <= nreg`.
5. **References.** Function ids used by `CALL`, `TCALL` and `FREF`, `Extern`
   import indices, `SYSCALL` table indices, and exports are all in range.
   Each `SYSCALL` passes the register counts its table entry lists. Exports
   name non-extern functions.
6. **Handlers.** Handler spans lie inside the handler table. Each handler's pc
   range is inside its function, its entry is an instruction start, and
   `catch_reg < nreg`.

`ModuleSet::new` adds two more: every link points at an existing, non-extern
function, and every module's syscode range lies inside the syscode table.

The VM's memory safety doesn't depend on any of these. Verification guarantees
that a verified program never panics the host and never runs past the end of a
function.

## Outcomes, errors and traps

- **`Trap`**: the program faulted in a defined way, and the program can catch
  it. The variants are `UncaughtThrow`, `DivisionByZero`, `MemoryOOB`,
  `StackOverflow`, `Unreachable` and `Abort(code)`.
- **`Error`**: the host or the module set is inconsistent (bad module id,
  register file too small, unknown syscall, …). Execution can't continue.
- **Handlers.** A `Handler { start_pc, end_pc, entry_pc, catch_reg }` catches
  traps raised inside `start_pc..end_pc`; the innermost match wins. Frames
  unwind until a handler matches. `THROW r` passes `R[r]`; a fault passes its
  code: 0 throw, 1 division, 2 memory, 3 stack, 4 unreachable, `0x100 | n` for
  abort n.
- **`Suspended`** and **`OutOfBudget`** are both resumable: call `run` again.

## Budget

`vm.set_budget(n)` limits how far a run can go. Each backward jump, each
call and each syscall costs one unit. Straight-line code is free, so the limit bounds every loop
and every recursion. When the budget reaches zero, `run` returns `OutOfBudget`
before the instruction takes effect, and resuming re-runs it. The default,
`UNLIMITED_BUDGET`, effectively disables the limit.

## Limits

| Item | Limit |
|------|-------|
| Registers per frame | 256 |
| Functions, imports, modules | 65536 each |
| `JMP_T/F` target | pc < 65536 (use a compare-branch beyond that) |
| `JMP` target | pc < 2²⁴ |
| `LOADI` immediate | ±32767 |
| `*I` immediate | −128…127 |
| Memory offset immediate | 0…255 |

## Sizing an embedding

- Register file length: at least the largest `base + nreg` over all frames.
- Frame slab: at least the deepest call nesting.

Both can be computed statically from the call graph. Tail calls cost no extra
depth, and only recursion through non-tail calls makes the size unbounded.
Without such a bound, choose a size and rely on `StackOverflow`.
