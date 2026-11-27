" Vim syntax file
" Language: morphl (SPEC.md Draft 4)
"
" Mirrors lib/lexer/lexer.zig: `//` and non-nesting `/* */` comments, strings with
" \n \t \\ \" and \u{…} escapes, decimal integers and floats with an optional
" leading `-`, `$keyword`s from SPEC §2.2's table, and `.name` / `.0` projections.
" There is no syntax for a type (SPEC §5.7), so nothing here highlights one.

if exists('b:current_syntax')
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

syn case match

" Comments.
syn keyword morphlTodo        contained TODO FIXME XXX NOTE
syn match   morphlLineComment "//.*$" contains=morphlTodo,@Spell
syn region  morphlBlockComment start="/\*" end="\*/" contains=morphlTodo,@Spell fold

" Strings. An escape not in §2.1's list is an error, as the lexer reports it.
syn match   morphlEscape      contained "\\[nt\\\"]"
syn match   morphlEscape      contained "\\u{\x\+}"
syn match   morphlBadEscape   contained "\\[^nt\\\"u]"
syn region  morphlString      start=+"+ skip=+\\\\\|\\"+ end=+"+ contains=morphlEscape,morphlBadEscape,@Spell

" Numbers: `-` belongs to the literal only directly before a digit; `1.2` is a float and
" `(a, b).1` an index, since a `.` continues a number only when a digit follows.
syn match   morphlNumber      "\<\d\+\>"
syn match   morphlNumber      "\%(\w\|\.\)\@<!-\d\+\>"
syn match   morphlFloat       "\%(\w\|\.\)\@<!-\=\d\+\.\d\+\%([eE][+-]\=\d\+\)\=\>"
syn match   morphlFloat       "\%(\w\|\.\)\@<!-\=\d\+[eE][+-]\=\d\+\>"

syn keyword morphlBoolean     true false

" Keywords, grouped by what they do. An unknown `$name` is the lexer's error.
syn match   morphlBadKeyword  "\$\w*"
syn match   morphlDefine      "\$\%(decl\|prop\|fwd\|template\|override\|impl\|derive\)\>"
syn match   morphlStorage     "\$\%(new\|alloc\|mut\|const\|set\|free\|defer\)\>"
syn match   morphlConditional "\$\%(if\|match\|case\|and\|or\)\>"
syn match   morphlStatement   "\$\%(do\|call\|try\|specialize\)\>"
syn match   morphlStructure   "\$\%(func\|union\|overload\|traitsof\|array\)\>"
syn match   morphlInclude     "\$\%(import\|extern\|primitives\)\>"

" The name a `$decl`, `$prop` or `$fwd` binds, and a parameter's.
syn match   morphlBinder      "\%(\$\%(decl\|prop\|fwd\)\s\+\)\@<=\h\w*"

" A projection: `.name` or a group index `.0`.
syn match   morphlField       "\.\%(\h\w*\|\d\+\)" contains=morphlDot
syn match   morphlDot         contained "\."

" Brackets fold; a string or comment inside one is matched first, so its braces do not count.
syn region  morphlBlock       transparent fold matchgroup=morphlBrace start="{" end="}"
syn region  morphlGroup       transparent fold matchgroup=morphlParen start="(" end=")"
syn match   morphlStray       "[})]"

" Where to start parsing on a redraw. STYLE.md writes top-level items in column 1 and
" nothing nested there, so a line opening with `$decl`, `$fwd`, `$prop` or `$import` is
" inside no bracket. Only a block comment can hold one, and the comment is re-found by
" looking back for its opener.
syn sync ccomment morphlBlockComment
syn sync match morphlSyncTop grouphere NONE "^\ze\$\%(decl\|fwd\|prop\|import\)\>"
syn sync minlines=300 maxlines=2000

hi def link morphlTodo         Todo
hi def link morphlLineComment  Comment
hi def link morphlBlockComment Comment
hi def link morphlEscape       SpecialChar
hi def link morphlBadEscape    Error
hi def link morphlString       String
hi def link morphlNumber       Number
hi def link morphlFloat        Float
hi def link morphlBoolean      Boolean
hi def link morphlBadKeyword   Error
hi def link morphlDefine       Keyword
hi def link morphlStorage      StorageClass
hi def link morphlConditional  Conditional
hi def link morphlStatement    Statement
hi def link morphlStructure    Structure
hi def link morphlInclude      Include
hi def link morphlBinder       Function
hi def link morphlField        Identifier
hi def link morphlDot          Delimiter
hi def link morphlBrace        Delimiter
hi def link morphlParen        Delimiter
hi def link morphlStray        Error

let b:current_syntax = 'morphl'

let &cpo = s:cpo_save
unlet s:cpo_save
