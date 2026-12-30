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
    types::{
        items::ConstKind,
        ty::{Arg, TyId, TyKind},
    },
};

impl Writer<'_> {
    /// The function that C begins with. What C calls the arguments of the program
    /// are, on some systems, where the stack begins, after their number.
    pub(super) fn start(&mut self, start: Start) -> Result<String, Failed> {
        let begin = self.code(Code::Fn(start.function));
        let main = self.value_of_code(Code::Fn(FnRef { def: start.main, args: List::EMPTY }))?;
        Ok(format!(
            "int main(int count, char **args) {{ {begin}((P)((u64 *)args - 1), (P){main}); }}\n"
        ))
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
static inline P heap_alloc(u64 size, u64 align) {{
    return {alloc}({own}, ({layout}){{ .f0 = size, .f1 = align }});
}}

static inline void heap_free(P block, u64 size, u64 align) {{
    {free}({own}, block, ({layout}){{ .f0 = size, .f1 = align }});
}}

static inline P heap_resize(P block, u64 size, u64 align, u64 new_size) {{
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
