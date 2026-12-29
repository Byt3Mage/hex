; Where two patterns match one node, the last one gives the color.

; Names, by how they are written
(identifier) @variable
((identifier) @type
  (#match? @type "^[A-Z]"))
((identifier) @constant
  (#match? @constant "^[A-Z][A-Z0-9_]+$"))
((identifier) @type.builtin
  (#match? @type.builtin "^([iu][0-9]+|f(16|32|64|128)|usize|isize|bool|char|str|void|never|module|any|some|simd)$"))
((identifier) @variable.special
  (#eq? @variable.special "_"))
(self_type) @type

; Fields and parameters
(field name: (_) @property)
(fields (binding name: (identifier) @property))
(literal (binding name: (identifier) @property))
((identifier) @_type . (block (binding name: (identifier) @property))
  (#match? @_type "^[A-Z]"))
((call function: (identifier) @_type) . (block (binding name: (identifier) @property))
  (#match? @_type "^[A-Z]"))
((self_type) . (block (binding name: (identifier) @property)))
(parameters (binding name: (identifier) @variable.parameter))
([(struct (parameters (binding name: (identifier) @type)))
  (union (parameters (binding name: (identifier) @type)))
  (trait (parameters (binding name: (identifier) @type)))
  (constant (parameters (binding name: (identifier) @type)))]
  (#match? @type "^[A-Z]"))
(generics (binding name: (identifier) @type)
  (#match? @type "^[A-Z]"))

; Variants
(variant name: (identifier) @variant)
((identifier) @_type . "::" . (identifier) @variant
  (#match? @_type "^[A-Z]")
  (#match? @variant "^[a-z]"))

; Functions
(call function: (identifier) @function
  (#match? @function "^[a-z_]"))
(field name: (identifier) @function.method arguments: (_))
(function name: (identifier) @function.definition)
(builtin) @function.builtin
(insert) @variable.special

; Items
(struct name: (identifier) @type)
(union name: (identifier) @type)
(trait name: (identifier) @type.interface)
(static name: (identifier) @constant)
(attributes ["#[" "#!["] @attribute "]" @attribute)
(attributes (identifier) @attribute)
(attributes (call function: (identifier) @attribute))

; Keywords
(keyword) @keyword
["fn" "struct" "union" "trait" "is" "impl" "mod" "const" "static"] @keyword
((identifier) @keyword . (union)
  (#eq? @keyword "raw"))

((identifier) @keyword . (block)
  (#eq? @keyword "quote"))

; Labels and origins
(loop_label name: (identifier) @label)
(jump label: (identifier) @label)
(origin) @label

; Literals
(number) @number
(boolean) @boolean
(char) @string
(string) @string
(escape) @string.escape
(piece ["{" "}"] @punctuation.special)
(format_spec) @string.special

; The rest
(operator) @operator
["<" ">"] @operator
(generics ["<" ">"] @punctuation.bracket)
["(" ")" "[" "]" ".{"] @punctuation.bracket
(block ["{" "}"] @punctuation.bracket)
(fields ["{" "}"] @punctuation.bracket)
(literal "}" @punctuation.bracket)
["," ";" ":" "::" "." "?."] @punctuation.delimiter

; Comments
(comment) @comment
(block_comment) @comment
(doc_comment) @comment.doc
