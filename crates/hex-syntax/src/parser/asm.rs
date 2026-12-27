//! `asm` blocks (spec 14.8). A block names its instruction set, and `ISAS`
//! gives the parser of that set's operands. Only shapes are parsed here:
//! which names are registers, and which operands an instruction takes, is
//! checked later against the instruction set's tables.
//!
//! What the instruction sets share, a memory operand's brackets and an
//! expression, is parsed the same way for all of them; each operand parser
//! adds the forms of its own manual.
//!
//! # How to add an instruction set
//!
//! Add a row to `ISAS` with its name, the prefixes its instructions take,
//! and its operand parser, one of those below or a new one.

use super::{ParseErrorKind, Parser, Restrictions};
use crate::{ast::*, tt};

/// How the operands of one instruction set are written.
#[derive(Clone, Copy)]
struct IsaRow {
    name: &'static str,
    /// The words that may come before a mnemonic.
    prefixes: &'static [&'static str],
    /// Parses one operand.
    operand: fn(&mut Parser<'_>) -> AsmOperand,
}

const X86_PREFIXES: &[&str] = &[
    "lock", "rep", "repe", "repz", "repne", "repnz", "xacquire", "xrelease", "bnd", "notrack",
];

#[rustfmt::skip]
const ISAS: &[IsaRow] = &[
    IsaRow { name: "x86_64",  prefixes: X86_PREFIXES, operand: |p| p.x86_operand() },
    IsaRow { name: "aarch64", prefixes: &[],          operand: |p| p.arm_operand() },
    IsaRow { name: "arm",     prefixes: &[],          operand: |p| p.arm_operand() },
    IsaRow { name: "riscv32", prefixes: &[],          operand: |p| p.riscv_operand() },
    IsaRow { name: "riscv64", prefixes: &[],          operand: |p| p.riscv_operand() },
];

/// The shifts and extensions an Arm operand may be followed by, each with
/// an amount.
const ARM_MODIFIERS: &[&str] = &[
    "lsl", "lsr", "asr", "ror", "msl", "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx",
];

impl Parser<'_> {
    /// ```text
    /// asm_stmt = 'asm' IDENT [ '[' asm_bind { ',' asm_bind } ']' ] '{' { asm_item } '}' .
    /// ```
    pub(super) fn asm_stmt(&mut self) -> StmtId {
        let start = self.start();
        self.advance();
        let isa = self.ident();
        let row = ISAS.iter().find(|row| row.name == self.text(isa.span)).copied();
        if row.is_none() && !isa.span.is_empty() {
            self.error(ParseErrorKind::UnknownIsa, isa.span);
        }
        let binds = if self.advance_if(tt!['[']) {
            self.comma_list(tt![']'], |p| p.asm_bind())
        } else {
            List::default()
        };
        let items = match row {
            Some(row) => {
                self.in_asm = true;
                let items = self.asm_items(row);
                self.in_asm = false;
                items
            }
            // The instructions cannot be read, so they are passed over.
            None => {
                let end = self.past_group(0).filter(|_| self.at(tt!['{']));
                for _ in 0..end.unwrap_or(0) {
                    self.advance();
                }
                List::default()
            }
        };
        let span = self.span_from(start);
        self.new_stmt(StmtKind::Asm(AsmBlock { isa, binds, items, span }), span)
    }

    /// ```text
    /// asm_bind = IDENT ':' ( '_' | [ 'mut' ] expr ) .
    /// ```
    fn asm_bind(&mut self) -> AsmBind {
        let reg = self.ident();
        self.expect(tt![:]);
        let value = if self.advance_if(tt![_]) {
            AsmValue::Changed
        } else if self.advance_if(tt![mut]) {
            AsmValue::Out(self.expr())
        } else {
            AsmValue::In(self.expr())
        };
        AsmBind { reg, value }
    }

    /// `'{' { asm_item } '}'`.
    fn asm_items(&mut self, isa: IsaRow) -> List<AsmItem> {
        if !self.expect(tt!['{']) {
            return List::default();
        }
        let at = self.ast.begin::<AsmItem>();
        while !self.at(tt!['}']) && !self.at(tt![eof]) {
            let before = self.pos;
            let item = self.asm_item(isa);
            self.ast.push(item);
            if self.pos == before {
                self.advance();
            }
        }
        self.expect(tt!['}']);
        self.ast.finish(at)
    }

    /// ```text
    /// asm_item = IDENT ':' | mnemonic { asm_token } ';' .
    /// ```
    fn asm_item(&mut self, isa: IsaRow) -> AsmItem {
        if self.at(tt![ident]) && (self.nth(1) == tt![:]) {
            let name = self.ident();
            self.advance();
            return AsmItem::Label(name);
        }
        let start = self.start();
        let at = self.ast.begin::<Ident>();
        while self.at(tt![ident]) && self.at_word(isa.prefixes) && (self.nth(1) != tt![;]) {
            let prefix = self.ident();
            self.ast.push(prefix);
        }
        let prefixes = self.ast.finish(at);
        let mnemonic = self.mnemonic();
        let errors = self.attempts;
        let at = self.ast.begin::<AsmOperand>();
        if !self.at(tt![;]) {
            loop {
                let operand = (isa.operand)(self);
                self.ast.push(operand);
                if !self.advance_if(tt![,]) {
                    break;
                }
            }
        }
        let operands = self.ast.finish(at);
        // After an error inside an operand, one at the `;` says nothing new.
        if !self.advance_if(tt![;]) {
            if self.attempts == errors {
                self.error_expected("`;`");
            }
            self.recover_stmt();
        }
        AsmItem::Inst {
            prefixes,
            mnemonic,
            operands,
            span: self.span_from(start),
        }
    }

    /// ```text
    /// mnemonic = ( IDENT | KEYWORD ) { '.' ( IDENT | KEYWORD | INT ) } .
    /// ```
    /// The parts touch, as in `b.eq`, `fcvt.w.s`, and `vmov.32`. A mnemonic may
    /// be a keyword of Hexlang, as `and` and `loop` are.
    fn mnemonic(&mut self) -> Ident {
        let start = self.start();
        if !self.at(tt![ident]) && !self.peek().is_keyword() {
            self.error_expected("mnemonic");
            return Ident { name: self.missing, span: self.span_from(start) };
        }
        self.advance();
        while self.at(tt![.]) && (self.start() == self.last_end) {
            let part = self.tokens[self.pos + 1];
            let named = part.kind.is_keyword() || matches!(part.kind, tt![ident] | tt![int_lit] | tt![suffixed]);
            if !named || (part.span.start != self.token().span.end) {
                break;
            }
            self.advance();
            self.advance();
        }
        let span = self.span_from(start);
        let text = self.text(span);
        Ident { name: self.interner.intern(text), span }
    }

    /// Whether the text of the token at the cursor is one of `words`.
    fn at_word(&self, words: &[&str]) -> bool {
        words.contains(&self.text(self.token().span))
    }

    /// An x86 operand: a memory operand with an optional segment, a register
    /// with an optional mask, a rounding mode in braces, or an expression.
    fn x86_operand(&mut self) -> AsmOperand {
        if self.at(tt!['{']) {
            return AsmOperand::Rounding(self.braced_word());
        }
        let segment = (self.at(tt![ident]) && (self.nth(1) == tt![:]) && (self.nth(2) == tt!['['])).then(|| {
            let name = self.ident();
            self.advance();
            name
        });
        if self.at(tt!['[']) {
            let address = self.asm_address();
            // `{1to8}` starts with a digit and a mask register does not.
            let broadcast = (self.at(tt!['{']) && (self.nth(1) == tt![suffixed])).then(|| self.braced_word());
            let mask = self.x86_mask();
            let width = self.asm_width();
            return AsmOperand::Mem(AsmMem {
                segment,
                address,
                writeback: false,
                mask,
                broadcast,
                width,
            });
        }
        let reg = self.asm_expr();
        match self.x86_mask() {
            Some(mask) => AsmOperand::Masked { reg, mask },
            None => AsmOperand::Expr(reg),
        }
    }

    /// `{k1}` or `{k1}{z}`, when it comes next.
    fn x86_mask(&mut self) -> Option<AsmMask> {
        if !self.at(tt!['{']) {
            return None;
        }
        self.advance();
        let reg = self.ident();
        self.expect(tt!['}']);
        let zeroing = self.at(tt!['{']);
        if zeroing {
            self.advance();
            if !self.at_word(&["z"]) {
                self.error_expected("`z`");
            }
            self.advance_if(tt![ident]);
            self.expect(tt!['}']);
        }
        Some(AsmMask { reg, zeroing })
    }

    /// One word in braces, as in `{1to8}` or `{rn-sae}`, whatever tokens it
    /// is made of, as a name without the braces.
    fn braced_word(&mut self) -> Ident {
        self.advance();
        let start = self.start();
        while !matches!(self.peek(), tt!['}'] | tt![;] | tt![,] | tt![eof]) {
            self.advance();
        }
        let span = self.span_from(start);
        if span.is_empty() || self.at(tt![;]) {
            self.error_expected("a rounding mode");
        }
        self.expect(tt!['}']);
        let text = self.text(span);
        Ident { name: self.interner.intern(text), span }
    }

    /// An Arm operand, of either width: a memory operand or a register with an
    /// optional writeback, a register list, a shift or extension, or an
    /// expression.
    fn arm_operand(&mut self) -> AsmOperand {
        if self.at(tt!['[']) {
            let address = self.asm_address();
            let writeback = self.advance_if(tt![!]);
            let width = self.asm_width();
            return AsmOperand::Mem(AsmMem {
                segment: None,
                address,
                writeback,
                mask: None,
                broadcast: None,
                width,
            });
        }
        if self.at(tt!['{']) {
            return self.reg_list();
        }
        let amount = matches!(self.nth(1), tt![ident] | tt![int_lit] | tt!['(']);
        if self.at(tt![ident]) && amount && self.at_word(ARM_MODIFIERS) {
            let name = self.ident();
            return AsmOperand::Modified { name, amount: self.asm_expr() };
        }
        if self.at(tt![ident]) && (self.nth(1) == tt![!]) {
            let name = self.ident();
            self.advance();
            return AsmOperand::Writeback(self.new_expr(ExprKind::Name(name), name.span));
        }
        AsmOperand::Expr(self.asm_expr())
    }

    /// `{r4 - r7, lr}`, with a lane as in `{v0.s, v1.s}[1]`, or a `^`. A range
    /// of registers is a subtraction, `r4 - r7`.
    fn reg_list(&mut self) -> AsmOperand {
        self.advance();
        let regs = self.comma_list(tt!['}'], |p| p.asm_expr());
        let lane = self.advance_if(tt!['[']).then(|| {
            let lane = self.asm_expr();
            self.expect(tt![']']);
            lane
        });
        let caret = self.advance_if(tt![^]);
        AsmOperand::RegList { regs, lane, caret }
    }

    /// A RISC-V operand: a memory operand or an expression.
    fn riscv_operand(&mut self) -> AsmOperand {
        if !self.at(tt!['[']) {
            return AsmOperand::Expr(self.asm_expr());
        }
        let address = self.asm_address();
        let width = self.asm_width();
        AsmOperand::Mem(AsmMem {
            segment: None,
            address,
            writeback: false,
            mask: None,
            broadcast: None,
            width,
        })
    }

    /// `'[' expr ']'`: the address of a memory operand, a sum of its base,
    /// scaled index, and offset.
    fn asm_address(&mut self) -> ExprId {
        self.advance();
        let address = self.asm_expr();
        self.expect(tt![']']);
        address
    }

    /// `[ ':' type ]` after a memory operand: the width of the access.
    fn asm_width(&mut self) -> Option<ExprId> {
        self.advance_if(tt![:])
            .then(|| self.prefix_expr(Restrictions::NO_STRUCT))
    }

    /// An expression in an operand. A name that is a keyword of Hexlang, such
    /// as the `if` of `cpsid if`, is a name when it is the whole operand.
    fn asm_expr(&mut self) -> ExprId {
        let token = self.peek();
        let whole = matches!(self.nth(1), tt![,] | tt![;]);
        let value = matches!(token, tt![true] | tt![false] | tt![Self]);
        if token.is_keyword() && whole && !value {
            let name = self.advance_name();
            return self.new_expr(ExprKind::Name(name), name.span);
        }
        self.or_expr(Restrictions::NO_STRUCT)
    }
}
