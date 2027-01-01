// A grammar of Hexlang for editors. It does not parse the whole language: it finds the
// tokens, matches the brackets, and knows the few shapes that colors, the outline, and
// indentation need. So it accepts code that is only half written.
//
// `src/parser.c` is made from this file. After a change here, run
// `npx tree-sitter-cli generate` in this folder.

/// Any tokens between `open` and `close`.
const around = ($, open, close) => seq(open, repeat($._token), close);

module.exports = grammar({
  name: 'hexlang',

  // `src/scanner.c` reads these: block comments, which nest, and the text of a string,
  // where nothing starts a comment.
  externals: $ => [$.block_comment, $._string_text, $._format_text],

  extras: $ => [/\s/, $.comment, $.doc_comment, $.block_comment],

  word: $ => $.identifier,

  inline: $ => [$._name],

  rules: {
    source_file: $ => repeat($._token),

    _token: $ => choice($._inline, $.binding, $.loop_label, ':'),

    // What a piece of a format string may have outside of brackets.
    _inline: $ => choice(
      $._operand,
      $.function,
      $.function_type,
      $.struct,
      $.union,
      $.trait,
      $.impl,
      $.module,
      $.constant,
      $.static,
      $.jump,
      $.keyword,
      alias(choice('$for', '$if', '$else'), $.keyword),
      $.variant,
      $.literal,
      $.block,
      $.attributes,
      $.origin,
      $.char,
      $.operator,
      '<', '>', ',', ';', '::', '#',
    ),

    // A name that a `quote` may put in.
    _name: $ => choice($.identifier, $.insert),

    // -----------------------------------------------------------------------
    // Items

    function: $ => prec.right(seq(
      'fn',
      field('name', $._name),
      optional($.generics),
      optional(seq(
        $.parameters,
        optional(seq(':', field('result', $.head))),
        optional(choice(field('body', $.block), ';')),
      )),
    )),

    function_type: $ => seq('fn', $.parameters),

    struct: $ => prec.right(seq(
      'struct',
      optional(choice(
        seq(
          optional(field('backing', $.parens)),
          field('name', $._name),
          optional($.parameters),
          optional(field('body', $.fields)),
        ),
        field('body', $.fields),
      )),
    )),

    union: $ => prec.right(seq(
      'union',
      optional(choice(
        seq(
          optional(field('backing', $.parens)),
          field('name', $._name),
          optional($.parameters),
          optional(field('body', $.fields)),
        ),
        field('body', $.fields),
      )),
    )),

    fields: $ => around($, '{', '}'),

    trait: $ => prec.right(seq(
      'trait',
      field('name', $._name),
      optional($.parameters),
      optional(seq('is', field('supertraits', $.head))),
      optional(field('body', $.block)),
    )),

    impl: $ => prec.right(seq(
      'impl',
      optional($.generics),
      field('name', $.head),
      optional(field('body', $.block)),
    )),

    module: $ => prec.right(seq(
      'mod',
      field('name', $._name),
      optional(field('body', $.block)),
    )),

    constant: $ => prec.right(seq(
      'const',
      field('name', $._name),
      optional($.parameters),
    )),

    static: $ => seq('static', field('name', $._name)),

    // What comes before the `{` of a body, where no `{` starts a struct literal.
    head: $ => prec.right(repeat1(choice(
      $._operand,
      $.function_type,
      $.struct,
      $.union,
      $.keyword,
      $.origin,
      $.char,
      $.operator,
      '::',
    ))),

    generics: $ => seq(
      '<',
      repeat(choice(
        $.binding,
        $._operand,
        $.function_type,
        $.keyword,
        $.origin,
        $.operator,
        ',', ':', '::',
      )),
      '>',
    ),

    parameters: $ => around($, '(', ')'),

    // -----------------------------------------------------------------------
    // Expressions

    // `name:`, which is a field, a parameter, or a local by where it is.
    binding: $ => prec(1, seq(field('name', $._name), ':')),

    loop_label: $ => prec(2, seq(
      field('name', $._name),
      ':',
      alias(choice('for', 'while', 'loop'), $.keyword),
    )),

    jump: $ => prec.right(seq(
      alias(choice('break', 'continue'), $.keyword),
      optional(seq(':', field('label', $.identifier))),
    )),

    // What a `.name` after it is a field of.
    _operand: $ => prec.right(seq(
      choice(
        $.identifier,
        $.insert,
        $.self_type,
        $.call,
        $.parens,
        $.brackets,
        $.builtin_call,
        $.format_call,
        $.builtin,
        $.string,
        $.number,
        $.boolean,
      ),
      repeat($.field),
    )),

    field: $ => prec.right(seq(
      choice('.', '?.'),
      field('name', choice(
        $._name,
        alias(token.immediate(/[0-9]+/), $.number),
      )),
      optional(field('arguments', $.parens)),
    )),

    call: $ => prec(1, seq(field('function', $._name), field('arguments', $.parens))),

    builtin_call: $ => prec(1, seq(field('function', $.builtin), field('arguments', $.parens))),

    format_call: $ => prec(2, seq(
      field('function', alias(choice('@fmt', '@panic'), $.builtin)),
      '(',
      alias($.format_string, $.string),
      optional(','),
      ')',
    )),

    // `.name`, a variant of the union that is expected.
    variant: $ => seq('.', field('name', $._name)),

    // `.{ ... }`
    literal: $ => around($, '.{', '}'),

    parens: $ => around($, '(', ')'),
    brackets: $ => around($, '[', ']'),
    block: $ => around($, '{', '}'),
    attributes: $ => around($, choice('#[', '#!['), ']'),

    // -----------------------------------------------------------------------
    // Text

    string: $ => seq(
      choice('"', 'c"'),
      repeat(choice($._string_text, $.escape)),
      token.immediate('"'),
    ),

    format_string: $ => seq(
      '"',
      repeat(choice(
        $._format_text,
        $.escape,
        alias(token.immediate(choice('{{', '}}')), $.escape),
        $.piece,
      )),
      token.immediate('"'),
    ),

    piece: $ => seq(token.immediate('{'), repeat($._inline), optional($.format_spec), '}'),

    format_spec: _ => seq(':', token.immediate(/[^}"\\]*/)),

    escape: _ => token.immediate(seq('\\', choice(/x[0-9A-Fa-f]{0,2}/, /u\{[0-9A-Fa-f]*\}/, /[^\r]/))),

    char: _ => token(seq(
      optional('b'),
      '\'',
      choice(/[^'\\\n]/, seq('\\', choice(/x[0-9A-Fa-f]{2}/, /u\{[0-9A-Fa-f]+\}/, /./))),
      '\'',
    )),

    // -----------------------------------------------------------------------
    // Tokens

    // Those that start an item are in its rule.
    keyword: _ => choice(
      'and', 'as', 'asm', 'catch', 'comptime', 'defer', 'else', 'enum', 'errdefer', 'extern',
      'for', 'if', 'in', 'is', 'loop', 'match', 'move', 'mut', 'not', 'or', 'own', 'package',
      'pub', 'return', 'super', 'try', 'type', 'unsafe', 'use', 'where', 'while',
    ),

    self_type: _ => 'Self',
    boolean: _ => choice('true', 'false'),

    identifier: _ => /[A-Za-z_][A-Za-z0-9_]*/,
    // Of a macro in another module, as `@lib::log`, with its path.
    builtin: _ => /@[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*/,
    // What a `quote` puts in: `$name`, or `$(...)`, whose brackets come after.
    insert: _ => /\$([A-Za-z_][A-Za-z0-9_]*)?/,
    origin: _ => /'[A-Za-z_][A-Za-z0-9_]*/,

    // With its suffix, as in `5u3`.
    number: _ => /[0-9][0-9_]*(\.[0-9][0-9_]*)?([eE][+-]?[0-9][0-9_]*)?[A-Za-z0-9_]*/,

    operator: _ => choice(
      '=', ':=', '==', '!=', '<=', '>=', '=>', '->',
      '+', '++', '-', '*', '**', '/', '%', '&', '|', '&&', '||', '^', '~', '<<', '>>',
      '+%', '-%', '*%', '+|', '-|', '*|', '<<|',
      '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<=', '>>=',
      '+%=', '-%=', '*%=', '+|=', '-|=', '*|=', '<<|=',
      '..', '..=', '..+', '..+=', '...', '?', '!',
    ),

    // `///` starts one of documentation, and `////` does not.
    doc_comment: _ => token(/\/\/\/([^\/\n][^\n]*)?/),
    comment: _ => token(choice(/\/\/([^\/\n][^\n]*)?/, /\/\/\/\/[^\n]*/)),
  },
});
