("(" @open ")" @close)
("[" @open "]" @close)
("{" @open "}" @close)
(".{" @open "}" @close)
("#[" @open "]" @close)
(generics "<" @open ">" @close)

(string "\"" @open "\"" @close
  (#set! rainbow.exclude))
