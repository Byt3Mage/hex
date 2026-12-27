(doc_comment) @annotation
(attributes) @annotation

(function
  "fn" @context
  name: (_) @name) @item

(struct
  "struct" @context
  name: (_) @name) @item

(union
  "union" @context
  name: (_) @name) @item

(trait
  "trait" @context
  name: (_) @name) @item

(impl
  "impl" @context
  name: (_) @name) @item

(module
  "mod" @context
  name: (_) @name) @item

(source_file
  (constant
    "const" @context
    name: (_) @name) @item)

(impl body: (block
  (constant
    "const" @context
    name: (_) @name) @item))

(trait body: (block
  (constant
    "const" @context
    name: (_) @name) @item))

(static
  "static" @context
  name: (_) @name) @item
