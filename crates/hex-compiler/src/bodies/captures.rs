//! What each closure captures, how, and which call traits it then implements
//! (spec 10.14). It runs once every type in the body is known.
//!
//! A closure captures each place its body names, in the weakest way that its
//! uses of the place allow. A path to a place stops at a raw pointer, an
//! element, or a variant, and the place above it is captured. A capture that
//! moves stops earlier (`Checker::stop_move`). One closure's
//! captures are uses in the closure around it, and calling a closure uses it
//! as its own kind says, so each is worked out when it is first asked for.

use hex_syntax::stack;

use super::{
    Checker,
    places::Shape,
    tree::{Capture, CaptureMode, Cond, Kind, Node, PatKind, PatNode, Step, Stmt},
};
use crate::{
    resolve::LocalId,
    types::{
        closures::CallKind,
        traits,
        ty::{Arg, TyId, TyKind},
    },
};

/// A place in a local that a closure captures, and how it is used.
type Use = (LocalId, Vec<Step>, CaptureMode);

struct Walk {
    /// The closure whose body is walked.
    index: usize,
    uses: Vec<Use>,
}

impl Checker<'_> {
    pub fn capture_all(&mut self) {
        for index in 0..self.body.closures.len() {
            self.capture(index);
        }
        for index in 0..self.body.exprs.len() {
            if let Kind::CallTrait { callee, kind: None, .. } = self.body.exprs[index].kind {
                let kind = self.closure_kind(callee);
                if let Kind::CallTrait { kind: own, .. } = &mut self.body.exprs[index].kind {
                    *own = Some(kind);
                }
            }
        }
    }

    /// How the closure in the place `callee` is called.
    pub fn closure_kind(&mut self, callee: Node) -> CallKind {
        let TyKind::Closure { id, .. } = self.db.types.kind(self.body[callee].ty) else {
            return CallKind::Call;
        };
        if let Some(&kind) = self.called_as.get(&id) {
            return kind;
        }
        self.capture_id(id.0);
        self.db.closures[id.0 as usize].kind.unwrap_or(CallKind::Call)
    }

    fn capture_id(&mut self, id: u32) {
        if let Some(index) = self.body.closures.iter().position(|closure| closure.id.0 == id) {
            self.capture(index);
        }
    }

    /// Works out the captures of every closure whose type is in `ty`, which
    /// tell its traits.
    fn capture_in(&mut self, ty: TyId) {
        if !self.db.types.has_closures(Arg::Ty(ty)) {
            return;
        }
        let kind = self.db.types.kind(ty);
        if let TyKind::Closure { id, .. } = kind {
            self.capture_id(id.0);
            return;
        }
        let mut parts = Vec::new();
        self.db.types.each_part(kind, &mut |part| {
            if let Arg::Ty(part) = part {
                parts.push(part);
            }
        });
        for part in parts {
            self.capture_in(part);
        }
    }

    fn copies(&mut self, ty: TyId) -> bool {
        self.capture_in(ty);
        self.is_copy(ty)
    }

    fn capture(&mut self, index: usize) {
        let closure = &self.body.closures[index];
        let (id, moves) = (closure.id, closure.moves);
        let body = closure.body;
        if self.db.closures[id.0 as usize].kind.is_some() {
            return;
        }
        // What asks for a closure while it is worked out finds one that does
        // nothing, which happens only with an error.
        self.db.closures[id.0 as usize].kind = Some(CallKind::Call);
        self.db.closures[id.0 as usize].captures = Some(Vec::new());
        self.db.solver.forget();
        let mut walk = Walk { index, uses: Vec::new() };
        if let Some(body) = body {
            stack::deep(|| self.walk_value(&mut walk, body));
        }
        for own in self.captured.remove(&index).unwrap_or_default() {
            walk.uses.push((own.local, own.path, own.mode));
        }
        let mut kind = CallKind::Call;
        let mut captures: Vec<Capture> = Vec::new();
        for (local, mut path, mode) in walk.uses {
            kind = kind.max(match mode {
                CaptureMode::Shared => CallKind::Call,
                CaptureMode::Mutable => CallKind::CallMut,
                CaptureMode::Move => CallKind::CallOnce,
            });
            let mode = if moves { CaptureMode::Move } else { mode };
            if mode == CaptureMode::Move {
                self.stop_move(local, &mut path);
            }
            // One place is captured once, as the shortest path to it.
            let mut merged = Capture {
                local,
                path,
                mode,
                ty: self.body.locals[local.index()].ty,
            };
            captures.retain(|other| {
                let overlaps = (other.local == local)
                    && (other.path.starts_with(&merged.path) || merged.path.starts_with(&other.path));
                if overlaps {
                    merged.mode = merged.mode.max(other.mode);
                    if other.path.len() < merged.path.len() {
                        merged.path = other.path.clone();
                    }
                }
                !overlaps
            });
            captures.push(merged);
        }
        for capture in &mut captures {
            capture.ty = self.ty_at(capture.local, &capture.path);
        }
        let mut held = Vec::with_capacity(captures.len());
        for capture in &captures {
            held.push(match capture.mode {
                CaptureMode::Move => capture.ty,
                mode => self.reference(mode == CaptureMode::Mutable, capture.ty),
            });
        }
        self.body.closures[index].captures = captures;
        let closure = &mut self.db.closures[id.0 as usize];
        closure.kind = Some(kind);
        closure.captures = Some(held);
        self.db.solver.forget();
    }

    /// Shortens the path to a place that is captured by moving it to the part
    /// that can be: what is behind a pointer stays there, and so does a field of
    /// a type with a `drop` (spec 10.14.2).
    fn stop_move(&mut self, local: LocalId, path: &mut Vec<Step>) {
        if let Some(deref) = path.iter().position(|step| *step == Step::Deref) {
            path.truncate(deref);
        }
        let ty = self.ty_at(local, path);
        if self.copies(ty) {
            return;
        }
        let Some(drop) = self.db.core_def("Drop") else { return };
        for index in 0..path.len() {
            let owner = self.ty_at(local, &path[..index]);
            if let TyKind::Named { def, .. } = self.db.types.kind(owner)
                && traits::impl_for(self.db, drop, def).is_some()
            {
                path.truncate(index);
                return;
            }
        }
    }

    fn ty_at(&mut self, local: LocalId, path: &[Step]) -> TyId {
        let mut ty = self.body.locals[local.index()].ty;
        for step in path {
            ty = match (*step, self.db.types.kind(ty)) {
                (Step::Deref, TyKind::Ref { to, .. } | TyKind::Own(to)) => to,
                (Step::Field(index), _) => match self.parts(ty) {
                    Some(parts) => parts.fields[index as usize].ty,
                    None => ty,
                },
                _ => ty,
            };
        }
        ty
    }

    /// Whether `local` is declared in the closure `index`, or in one inside
    /// it.
    fn is_inside(&self, local: LocalId, index: usize) -> bool {
        let mut around = self.body.locals[local.index()].closure;
        while let Some(closure) = around.map(|closure| closure as usize) {
            if closure == index {
                return true;
            }
            around = self.body.closures[closure].around;
        }
        false
    }

    fn uses(&mut self, walk: &mut Walk, local: LocalId, path: Vec<Step>, mode: CaptureMode) {
        if !self.is_inside(local, walk.index) {
            walk.uses.push((local, path, mode));
        }
    }

    // ---------------------------------------------------------------------
    // Expressions

    /// `node` is used as a value.
    fn walk_value(&mut self, walk: &mut Walk, node: Node) {
        stack::deep(|| {
            if self.body.is_place(node) {
                let mode = match self.copies(self.body[node].ty) {
                    true => CaptureMode::Shared,
                    false => CaptureMode::Move,
                };
                self.walk_place(walk, node, mode);
            } else {
                self.walk_inside(walk, node);
            }
        });
    }

    /// The place `node` is used as `mode` says, or, for a value, what is in it
    /// is evaluated.
    fn walk_place(&mut self, walk: &mut Walk, node: Node, mode: CaptureMode) {
        let Some((local, path, mode)) = self.path_of(walk, node, mode) else { return };
        self.uses(walk, local, path, mode);
    }

    /// The place that using `node` as `mode` says uses in a local. What is
    /// evaluated on the way is walked.
    fn path_of(&mut self, walk: &mut Walk, node: Node, mode: CaptureMode) -> Option<Use> {
        stack::deep(|| self.path_kind(walk, node, mode))
    }

    fn path_kind(&mut self, walk: &mut Walk, node: Node, mode: CaptureMode) -> Option<Use> {
        match self.body[node].kind {
            Kind::Local(local) => Some((local, Vec::new(), mode)),
            Kind::Field { base, index } if self.body.is_place(base) => {
                let shape = self.parts(self.body[base].ty).map(|parts| parts.shape);
                let (local, mut path, inner) = self.path_of(walk, base, mode)?;
                // The place above this one is used already where the path
                // stopped.
                if matches!(shape, Some(Shape::Struct)) && self.is_whole(base, local, &path) {
                    path.push(Step::Field(index));
                }
                Some((local, path, inner))
            }
            Kind::Deref(base) => {
                let is_place = self.body.is_place(base);
                match self.db.types.kind(self.body[base].ty) {
                    // The pointer is read, whatever is done behind it.
                    TyKind::Raw { .. } => {
                        self.walk_value(walk, base);
                        None
                    }
                    kind @ (TyKind::Ref { .. } | TyKind::Own(_)) if is_place => {
                        let mode = match kind {
                            TyKind::Ref { mutable: false, .. } => CaptureMode::Shared,
                            _ => mode,
                        };
                        let (local, mut path, inner) = self.path_of(walk, base, mode)?;
                        if self.is_whole(base, local, &path) {
                            path.push(Step::Deref);
                        }
                        Some((local, path, inner))
                    }
                    _ => {
                        self.walk_inside(walk, base);
                        None
                    }
                }
            }
            Kind::Index { base, index } => {
                self.walk_value(walk, index);
                self.element_of(walk, base, mode)
            }
            Kind::Slice { base, start, end, .. } => {
                for bound in start.into_iter().chain(end) {
                    self.walk_value(walk, bound);
                }
                self.element_of(walk, base, mode)
            }
            Kind::OptValue(base) | Kind::Unwrap(base) => {
                let base = self.body.optional_place(base);
                self.element_of(walk, base, mode)
            }
            _ => {
                self.walk_inside(walk, node);
                None
            }
        }
    }

    /// The place that using a part of `base` uses, where the path stops.
    fn element_of(&mut self, walk: &mut Walk, base: Node, mode: CaptureMode) -> Option<Use> {
        match self.body.is_place(base) {
            true => self.path_of(walk, base, mode),
            false => {
                self.walk_inside(walk, base);
                None
            }
        }
    }

    /// Whether the path of `node` is `path`, and so did not stop before it.
    fn is_whole(&self, node: Node, local: LocalId, path: &[Step]) -> bool {
        let mut node = node;
        for step in path.iter().rev() {
            node = match (&self.body[node].kind, step) {
                (&Kind::Field { base, index }, Step::Field(own)) if index == *own => base,
                (&Kind::Deref(base), Step::Deref) => base,
                _ => return false,
            };
        }
        matches!(self.body[node].kind, Kind::Local(own) if own == local)
    }

    /// Walks what is in `node`, which is not a place.
    fn walk_inside(&mut self, walk: &mut Walk, node: Node) {
        // A place that is only named, as in a statement, is still read.
        let kind = self.body[node].kind.clone();
        match kind {
            Kind::Borrow { mutable, place } | Kind::RawBorrow { mutable, place } => {
                let mode = if mutable { CaptureMode::Mutable } else { CaptureMode::Shared };
                self.walk_used(walk, place, mode);
            }
            Kind::Assign { place, value } | Kind::AssignOp { place, value, .. } => {
                self.walk_used(walk, place, CaptureMode::Mutable);
                self.walk_value(walk, value);
            }
            Kind::CallTrait { callee, kind, ref args } => {
                let kind = match kind {
                    Some(kind) => kind,
                    None => self.closure_kind(callee),
                };
                match kind {
                    CallKind::Call => self.walk_used(walk, callee, CaptureMode::Shared),
                    CallKind::CallMut => self.walk_used(walk, callee, CaptureMode::Mutable),
                    CallKind::CallOnce => self.walk_value(walk, callee),
                }
                for &arg in args {
                    self.walk_value(walk, arg);
                }
            }
            // Reading a payload reads that alone, though a payload that is not
            // `Copy` moves the union.
            Kind::Payload { base, .. } => {
                let mode = match self.copies(self.body[node].ty) {
                    true => CaptureMode::Shared,
                    false => CaptureMode::Move,
                };
                self.walk_used(walk, base, mode);
            }
            Kind::PayloadRef { mutable, base, .. } => {
                let mode = if mutable { CaptureMode::Mutable } else { CaptureMode::Shared };
                self.walk_used(walk, base, mode);
            }
            Kind::Field { base, .. } | Kind::TupleSlice { base, .. } => self.walk_value(walk, base),
            Kind::OptChain { base, body } => {
                if !self.body.is_place(base) {
                    self.walk_inside(walk, base);
                }
                self.walk_value(walk, body);
            }
            Kind::Closure(inner) => {
                self.capture(inner as usize);
                for capture in self.body.closures[inner as usize].captures.clone() {
                    let mode = match capture.mode {
                        CaptureMode::Move if self.copies(capture.ty) => CaptureMode::Shared,
                        mode => mode,
                    };
                    self.uses(walk, capture.local, capture.path, mode);
                }
            }
            Kind::Match { scrutinee, ref arms } => {
                for arm in arms {
                    self.walk_matched(walk, scrutinee, arm.pat);
                }
                self.walk_scrutinee(walk, scrutinee);
                for arm in arms {
                    if let Some(guard) = arm.guard {
                        self.walk_value(walk, guard);
                    }
                    self.walk_value(walk, arm.body);
                }
            }
            Kind::If { ref cond, then, otherwise } => {
                cond.iter().for_each(|&part| self.walk_cond(walk, part));
                self.walk_value(walk, then);
                otherwise.into_iter().for_each(|node| self.walk_value(walk, node));
            }
            Kind::While { ref cond, body, .. } => {
                cond.iter().for_each(|&part| self.walk_cond(walk, part));
                self.walk_value(walk, body);
            }
            Kind::Block { ref stmts, tail } => {
                for stmt in stmts {
                    match *stmt {
                        Stmt::Let { pat, value, otherwise } => {
                            if let Some(value) = value {
                                self.walk_matched(walk, value, pat);
                                self.walk_scrutinee(walk, value);
                            }
                            otherwise.into_iter().for_each(|node| self.walk_value(walk, node));
                        }
                        Stmt::Expr(node) | Stmt::Defer { body: node, .. } => self.walk_value(walk, node),
                    }
                }
                tail.into_iter().for_each(|node| self.walk_value(walk, node));
            }
            _ => {
                let mut children = Vec::new();
                kind.each_child(&mut |child| children.push(child));
                for child in children {
                    self.walk_value(walk, child);
                }
            }
        }
    }

    /// `node` is borrowed, assigned, or matched, as `mode` says, when it is a
    /// place.
    fn walk_used(&mut self, walk: &mut Walk, node: Node, mode: CaptureMode) {
        stack::deep(|| match self.body.is_place(node) {
            true => self.walk_place(walk, node, mode),
            false => self.walk_inside(walk, node),
        });
    }

    fn walk_cond(&mut self, walk: &mut Walk, cond: Cond) {
        match cond {
            Cond::Expr(node) => self.walk_value(walk, node),
            Cond::Bind { pat, value } => {
                self.walk_matched(walk, value, pat);
                self.walk_scrutinee(walk, value);
            }
        }
    }

    /// Evaluates what is matched. What the patterns take from a place is told
    /// apart from this.
    fn walk_scrutinee(&mut self, walk: &mut Walk, node: Node) {
        self.walk_used(walk, node, CaptureMode::Shared);
    }

    /// Uses the parts of the place `scrutinee` that `pat` binds.
    fn walk_matched(&mut self, walk: &mut Walk, scrutinee: Node, pat: PatNode) {
        if !self.body.is_place(scrutinee) {
            return;
        }
        // What is evaluated on the way is walked with the scrutinee.
        let mut aside = Walk { index: walk.index, uses: Vec::new() };
        let Some((local, path, _)) = self.path_of(&mut aside, scrutinee, CaptureMode::Shared) else {
            return;
        };
        let whole = self.is_whole(scrutinee, local, &path);
        let behind_shared = self.is_behind_shared(scrutinee);
        self.walk_pat(walk, local, &path, whole, behind_shared, pat);
    }

    fn walk_pat(&mut self, walk: &mut Walk, local: LocalId, path: &[Step], whole: bool, shared: bool, pat: PatNode) {
        let below = |step: Step| {
            let mut path = path.to_vec();
            if whole {
                path.push(step);
            }
            path
        };
        stack::deep(|| match self.body[pat].kind.clone() {
            PatKind::Bind { by_ref, .. } => {
                let mode = match by_ref {
                    Some(true) if !shared => CaptureMode::Mutable,
                    Some(_) => CaptureMode::Shared,
                    None if self.copies(self.body[pat].ty) => CaptureMode::Shared,
                    None => CaptureMode::Move,
                };
                self.uses(walk, local, path.to_vec(), mode);
            }
            PatKind::Struct(fields) => {
                for (index, pat) in fields {
                    self.walk_pat(walk, local, &below(Step::Field(index)), whole, shared, pat);
                }
            }
            PatKind::Deref(inner) => {
                let is_shared = matches!(
                    self.db.types.kind(self.body[pat].ty),
                    TyKind::Ref { mutable: false, .. }
                );
                self.walk_pat(walk, local, &below(Step::Deref), whole, shared || is_shared, inner);
            }
            PatKind::Union { payload: Some(inner), .. } => {
                self.walk_pat(walk, local, path, false, shared, inner);
            }
            PatKind::Slice { front, middle, back, .. } => {
                for pat in front.into_iter().chain(middle).chain(back) {
                    self.walk_pat(walk, local, path, false, shared, pat);
                }
            }
            PatKind::Or(alternatives) => {
                for pat in alternatives {
                    self.walk_pat(walk, local, path, whole, shared, pat);
                }
            }
            _ => {}
        });
    }
}
