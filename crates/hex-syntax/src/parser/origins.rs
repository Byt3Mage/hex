//! Origins, `'o` and `{xs, *p, w.items}`, and the lookahead that tells one
//! in braces from a block. A block's value is never a type, so what follows
//! the braces, or what they hold, decides without reading them twice.

use super::Parser;
use crate::{ast::*, tt};

impl Parser<'_> {
    /// ```text
    /// origin = ORIGIN | '{' [ origin_item { ',' origin_item } ] '}' .
    /// ```
    pub(super) fn origin(&mut self) -> Origin {
        let start = self.start();
        let items = if self.at(tt![origin]) {
            let name = self.origin_name();
            self.ast.alloc_list(&[OriginItem::Name(name)])
        } else if self.advance_if(tt!['{']) {
            self.comma_list(tt!['}'], |p| p.origin_item())
        } else {
            self.error_expected("origin");
            List::default()
        };
        Origin { items, span: self.span_from(start) }
    }

    /// ```text
    /// origin_item = ORIGIN | [ '*' ] IDENT { '.' field_name } .
    /// ```
    fn origin_item(&mut self) -> OriginItem {
        if self.at(tt![origin]) {
            return OriginItem::Name(self.origin_name());
        }
        let start = self.start();
        let deref = self.advance_if(tt![*]);
        let root = self.ident();
        let at = self.ast.begin::<FieldName>();
        self.push_field_names();
        let path = self.ast.finish(at);
        OriginItem::Place { deref, root, path, span: self.span_from(start) }
    }

    /// The `ORIGIN` token at the cursor, as a name spelled with its `'`.
    pub(super) fn origin_name(&mut self) -> Ident {
        self.advance_name()
    }

    /// Whether an origin comes next, after `&` or `&mut`: an origin name, or
    /// braces followed by a token that can start a type (spec 3.5.10). After
    /// a block a borrow ends, and no such token can come.
    pub(super) fn at_ref_origin(&self) -> bool {
        match self.peek() {
            tt![origin] => true,
            tt!['{'] => self.past_group(0).is_some_and(|n| {
                matches!(
                    self.nth(n),
                    tt![ident]
                        | tt![Self]
                        | tt![package]
                        | tt![super]
                        | tt![builtin]
                        | tt!['(']
                        | tt!['[']
                        | tt![&]
                        | tt![&&]
                        | tt![?]
                        | tt![*]
                        | tt![unsafe]
                        | tt![notrap]
                        | tt![extern]
                        | tt![fn]
                        | tt![struct]
                        | tt![union]
                        | tt![enum]
                        | tt![type]
                )
            }),
            _ => false,
        }
    }

    /// Whether the argument at the cursor is an origin in braces: they hold
    /// at least one origin item and nothing else, and are the whole argument
    /// (spec 3.5.10). `{}` is the void value, and `({ x })` the value of a
    /// block.
    pub(super) fn at_origin_arg(&self) -> bool {
        if !self.at(tt!['{']) {
            return false;
        }
        let mut n = 1;
        loop {
            match self.nth(n) {
                tt![origin] => n += 1,
                tt![*] | tt![ident] => {
                    n += usize::from(self.nth(n) == tt![*]);
                    if self.nth(n) != tt![ident] {
                        return false;
                    }
                    n += 1;
                    while (self.nth(n) == tt![.]) && matches!(self.nth(n + 1), tt![ident] | tt![int_lit]) {
                        n += 2;
                    }
                }
                _ => return false,
            }
            n += usize::from(self.nth(n) == tt![,]);
            if self.nth(n) == tt!['}'] {
                let next = self.nth(n + 1);
                return matches!(next, tt![,] | tt![')'] | tt![>] | tt![>>] | tt![>=] | tt![>>=]);
            }
            if self.nth(n - 1) != tt![,] {
                return false;
            }
        }
    }
}
