//! What the program begins with, and the functions of the prelude that its global
//! allocator and its trap handler stand behind (spec 14.5).

use std::fmt::Write;

use hex_syntax::list::List;

use super::{Failed, Writer};
use crate::{
    bodies::tree::FnRef,
    hooks::Start,
    mir::instance::{self, Code, Target},
    resolve::{DefId, DefKind},
    target::{Arch, Os},
    types::{
        items::ConstKind,
        ty::{Arg, TyId, TyKind},
    },
};

/// Linux jumps to `_start`, and so does what loads a program for no system, with nothing on the
/// stack that anything returns to. The frame register is 0, which ends a list of calls. Linux
/// aligns the stack already, and this does it for whoever calls `_start` otherwise.
fn entry_of(arch: Arch) -> &'static str {
    match arch {
        Arch::X86_64 => {
            "\
__attribute__((used, visibility(\"hidden\"))) void hex_begin(P stack) { begin(stack); }
__asm__(\".text\\n.globl _start\\n.type _start, @function\\n_start:\\n\"
        \"xorl %ebp, %ebp\\nmovq %rsp, %rdi\\nandq $-16, %rsp\\ncall hex_begin\\nud2\\n\");
"
        }
        Arch::Aarch64 => {
            "\
__attribute__((used, visibility(\"hidden\"))) void hex_begin(P stack) { begin(stack); }
__asm__(\".text\\n.globl _start\\n.type _start, %function\\n.p2align 2\\n_start:\\n\"
        \"mov x29, xzr\\nmov x30, xzr\\nmov x0, sp\\nand sp, x0, #-16\\nbl hex_begin\\nbrk #1\\n\");
"
        }
        // The first bit of an address says that there is Thumb code, and `sp` takes no mask.
        Arch::Arm => {
            "\
__attribute__((used, visibility(\"hidden\"))) void hex_begin(P stack) { begin(stack); }
__asm__(\".text\\n.syntax unified\\n.globl _start\\n.type _start, %function\\n.p2align 2\\n.thumb_func\\n_start:\\n\"
        \"movs r7, #0\\nmov lr, r7\\nmov r0, sp\\nbic r1, r0, #7\\nmov sp, r1\\nbl hex_begin\\nudf #0\\n\");
"
        }
        // The linker shortens addresses near where `gp` points, once it does.
        Arch::Riscv32 | Arch::Riscv64 => {
            "\
__attribute__((used, visibility(\"hidden\"))) void hex_begin(P stack) { begin(stack); }
__asm__(\".text\\n.globl _start\\n.type _start, @function\\n_start:\\n\"
        \".option push\\n.option norelax\\nlla gp, __global_pointer$\\n.option pop\\n\"
        \"mv s0, zero\\nmv a0, sp\\nandi sp, sp, -16\\ncall hex_begin\\nunimp\\n\");
"
        }
        Arch::Spirv => unreachable!("no program is for it"),
    }
}

/// Windows calls `mainCRTStartup`, as it does what a library of C has by this name.
const WINDOWS_ENTRY: &str = "\
__attribute__((used)) void mainCRTStartup(void) { begin(__builtin_frame_address(0)); }
#ifdef _MSC_VER
#pragma comment(linker, \"/subsystem:console /entry:mainCRTStartup\")
#endif
";

/// What compilers for Windows expect of any program.
///
/// A function with a large frame calls one that touches each page of it in turn, so that the
/// stack grows. The size is in `rax`, or in `x15` in units of 16 bytes, and nothing else may
/// change that the caller does not expect. The compiler of Microsoft also looks for a number
/// that says that there are floats.
const WINDOWS_PARTS: &str = "\
#ifdef _MSC_VER
__attribute__((used)) int _fltused = 0;
#endif
#ifdef __x86_64__
__asm__(\".text\\n.globl __chkstk\\n.globl ___chkstk_ms\\n__chkstk:\\n___chkstk_ms:\\n\"
        \"pushq %rcx\\npushq %rax\\nleaq 24(%rsp), %rcx\\n\"
        \"1: cmpq $4096, %rax\\njb 2f\\nsubq $4096, %rcx\\ntestl %eax, (%rcx)\\nsubq $4096, %rax\\njmp 1b\\n\"
        \"2: subq %rax, %rcx\\ntestl %eax, (%rcx)\\npopq %rax\\npopq %rcx\\nret\\n\");
#endif
#ifdef __aarch64__
__asm__(\".text\\n.globl __chkstk\\n.p2align 2\\n__chkstk:\\n\"
        \"lsl x16, x15, #4\\nmov x17, sp\\n\"
        \"1: sub x17, x17, #4096\\nsubs x16, x16, #4096\\nldr xzr, [x17]\\nb.gt 1b\\nret\\n\");
#endif
";

/// Where Windows finds what thread-local statics start with. It gives each thread its own, and
/// the number of the program among all that have some.
const WINDOWS_THREAD_LOCALS: &str = "\
#ifndef __clang__
#error thread-local statics on Windows need clang, as gcc has them only with its own library
#endif
unsigned int _tls_index;
__attribute__((section(\".tls\"))) char _tls_start = 0;
__attribute__((section(\".tls$ZZZ\"))) char _tls_end = 0;
__attribute__((section(\".rdata$T\"), used)) const struct { P start, end, index, calls; u32 zeros, flags; } _tls_used =
    {(P)&_tls_start, (P)&_tls_end, (P)&_tls_index, 0, 0, 0};
";

impl Writer<'_> {
    /// What the system begins with: a few instructions that give the start function where the
    /// stack was, or on Windows only its call.
    pub(super) fn start(&mut self, start: Start) -> Result<String, Failed> {
        let begin = self.code(Code::Fn(start.function));
        let main = self.value_of_code(Code::Fn(FnRef { def: start.main, args: List::EMPTY }))?;
        let entry = match self.db.target().os {
            Os::Linux | Os::Freestanding => Some(entry_of(self.db.target().arch)),
            Os::Windows => Some(WINDOWS_ENTRY),
            _ => None,
        };
        let Some(entry) = entry else {
            return Err(self.failed("a program for this system".to_string()));
        };
        Ok(format!(
            "\nstatic void begin(P stack) {{ {begin}(stack, (P){main}); }}\n{entry}"
        ))
    }

    /// What the system needs of a program, however that begins.
    pub(super) fn system_parts(&self) -> String {
        if self.db.target().os != Os::Windows {
            return String::new();
        }
        let locals = if self.has_thread_locals { WINDOWS_THREAD_LOCALS } else { "" };
        format!("{WINDOWS_PARTS}{locals}")
    }

    /// `trap_with`
    pub(super) fn trap_handler(&mut self, handler: Option<DefId>) -> Result<(), Failed> {
        let act = match handler {
            None => "__builtin_trap();".to_string(),
            Some(def) => {
                // Its only parameters known at compile time are origins.
                let count = self.db.param_shapes(def).len();
                let erased = Arg::Origin(self.db.types.erased);
                let args = self.db.types.list_of(&vec![erased; count]);
                let name = self.code(Code::Fn(FnRef { def, args }));
                let info = self.db.signature(def).params[0];
                let TyKind::Ref { to, .. } = self.db.types.kind(info) else {
                    return Err(self.failed("this trap handler".to_string()));
                };
                let to = self.db.types.erase(to);
                let info = self.ty(to)?;
                format!(
                    "{info} info = {{ .f0 = code, .f1 = message, .f2 = at->file, .f3 = at->line, \
                     .f4 = at->column }};\n    {name}(&info);"
                )
            }
        };
        let _ = writeln!(
            self.out.bodies,
            "\nstatic NEVER void trap_with(u32 code, S message, const Place *at) {{\n    {act}\n}}"
        );
        Ok(())
    }

    /// `heap_alloc`, `heap_free`, and `heap_resize`
    pub(super) fn heap(&mut self, allocator: Option<DefId>) -> Result<(), Failed> {
        let Some(def) = allocator else {
            return Err(self.failed("`Global` in a program without a global allocator, which `std` has,".to_string()));
        };
        let ConstKind::Value { ty, .. } = self.db.const_item(def).kind else {
            return Err(self.failed("this global allocator".to_string()));
        };
        let ty = self.db.types.erase(ty);
        let own = format!("(P)&{}", self.static_data(def)?);
        let layout = self.db.core_def("Layout").expect("`core` has `Layout`");
        let layout = self.db.types.intern(TyKind::Named { def: layout, args: List::EMPTY });
        let layout = self.ty(layout)?;
        let [alloc, free, resize] = ["alloc", "free", "resize"].map(|name| self.allocator_method(name, ty));
        let (alloc, free, resize) = (alloc?, free?, resize?);
        let _ = writeln!(
            self.out.bodies,
            "
static inline P heap_alloc(W size, W align) {{
    return {alloc}({own}, ({layout}){{ .f0 = size, .f1 = align }});
}}

static inline void heap_free(P block, W size, W align) {{
    {free}({own}, block, ({layout}){{ .f0 = size, .f1 = align }});
}}

static inline P heap_resize(P block, W size, W align, W new_size) {{
    return {resize}({own}, block, ({layout}){{ .f0 = size, .f1 = align }}, ({layout}){{ .f0 = new_size, .f1 = align }});
}}"
        );
        Ok(())
    }

    /// The function that the global allocator, of the type `ty`, has for the
    /// method `name` of `Allocator`
    fn allocator_method(&mut self, name: &str, ty: TyId) -> Result<std::rc::Rc<str>, Failed> {
        let of = self.db.core_def("Allocator").expect("`core` has `Allocator`");
        let symbol = self.db.interner.intern(name);
        let method = self.db.member(of, symbol, DefKind::Fn);
        let args = self.db.types.list_of(&[Arg::Ty(ty)]);
        let target = method.map(|def| instance::resolve(self.db, FnRef { def, args }));
        match target {
            Some(Target::Code(code)) => self.value_of_code(code),
            _ => Err(self.failed(format!("`{name}` of the global allocator"))),
        }
    }
}
