// The tokens that no regular expression can read: block comments, which nest, and the
// text of a string, where `//` and `/*` start no comment.

#include "tree_sitter/parser.h"

enum { BLOCK_COMMENT, STRING_TEXT, FORMAT_TEXT };

void *tree_sitter_hexlang_external_scanner_create(void) { return 0; }
void tree_sitter_hexlang_external_scanner_destroy(void *state) {}
unsigned tree_sitter_hexlang_external_scanner_serialize(void *state, char *to) { return 0; }
void tree_sitter_hexlang_external_scanner_deserialize(void *state, const char *from, unsigned size) {}

// The text up to a quote, a backslash, the end of the line, or, in a format string, a brace.
static bool text(TSLexer *lexer, bool is_format) {
    bool is_some = false;
    for (;;) {
        int32_t next = lexer->lookahead;
        bool is_brace = is_format && ((next == '{') || (next == '}'));
        if ((next == '"') || (next == '\\') || is_brace || lexer->eof(lexer)) return is_some;
        lexer->advance(lexer, false);
        is_some = true;
    }
}

// A comment that is not closed goes on to the end of the file.
static bool block_comment(TSLexer *lexer) {
    while ((lexer->lookahead == ' ') || ((lexer->lookahead >= '\t') && (lexer->lookahead <= '\r'))) {
        lexer->advance(lexer, true);
    }
    if (lexer->lookahead != '/') return false;
    lexer->advance(lexer, false);
    if (lexer->lookahead != '*') return false;
    lexer->advance(lexer, false);
    unsigned depth = 1;
    while ((depth > 0) && !lexer->eof(lexer)) {
        int32_t first = lexer->lookahead;
        lexer->advance(lexer, false);
        if ((first == '/') && (lexer->lookahead == '*')) {
            lexer->advance(lexer, false);
            depth += 1;
        } else if ((first == '*') && (lexer->lookahead == '/')) {
            lexer->advance(lexer, false);
            depth -= 1;
        }
    }
    return true;
}

bool tree_sitter_hexlang_external_scanner_scan(void *state, TSLexer *lexer, const bool *valid) {
    // All of them are valid only where the parser looks for a way on after an error.
    bool is_lost = valid[STRING_TEXT] && valid[FORMAT_TEXT];
    if (!is_lost && (valid[STRING_TEXT] || valid[FORMAT_TEXT])) {
        lexer->result_symbol = valid[FORMAT_TEXT] ? FORMAT_TEXT : STRING_TEXT;
        return text(lexer, valid[FORMAT_TEXT]);
    }
    lexer->result_symbol = BLOCK_COMMENT;
    return valid[BLOCK_COMMENT] && block_comment(lexer);
}
