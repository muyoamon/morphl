#!/usr/bin/env python3
# Writes lsp/test/session.in, the recorded session `zig build test-lsp` feeds morphl-lsp;
# its replies must equal lsp/test/session.out byte for byte. After changing the session
# or the server, regenerate both from the repository root:
#
#   python3 lsp/test/session.py > lsp/test/session.in
#   zig-out/bin/morphl-lsp < lsp/test/session.in > lsp/test/session.out
#
# and read the new .out before committing it. Every path is under /nonexistent, so the
# replies do not depend on where the repository is: the documents' text comes from the
# messages, and an `$import` that fails names the path it tried.
import json
import sys

uri = "file:///nonexistent/ws/a%20b.mpl"
# A document over the server's 64 KiB read, so one message takes several reads, with an
# error on its last line.
big = "// filler\n" * 7000 + "$decl z $call add (1, \"q\")\n"

ruri = "file:///nonexistent/ws/r.mpl"
rtext = ("$decl f $func ($decl n 0) $call add (n, 1)\n"
         "$decl g $func () $call f (2)\n"
         "$decl t $template T $func ($decl x T) $call t ($call f (x))\n"
         "$decl h $func ($decl n 0) $if ($call lt (n, 1)) 0 ($call h ($call sub (n, 1)))\n")


suri = "file:///nonexistent/ws/s.mpl"
stext = ("$decl f $func ($decl n 0, $decl s \"\") $call add (n, 1)\n"
         "$decl g $func () $call f (1, $call add (2, \n"
         "$decl z 1\n")


furi = "file:///nonexistent/ws/f.mpl"
ftext = ("// Two lines of comment,\n"
         "// folded together.\n"
         "$decl A $import \"a\"\n"
         "$decl B $import \"b\"\n"
         "$decl f $func ($decl n 0,\n"
         "               $decl m 0) {\n"
         "  $decl r $call add (n,\n"
         "                     m)\n"
         "  $decl ret r\n"
         "}.ret\n"
         "$decl g $func ($decl n 0)\n"
         "  $call f (n, 1)\n"
         "// trailing, not g's\n")

turi = "file:///nonexistent/ws/t.mpl"
ttext = ("// é😀\n"
         "$decl s \"é😀\"  $decl n $call add (1, 2)\n"
         "$decl b { $prop get $func ($decl k 0) k }\n"
         "$decl t $template T $func ($decl x T) $call b.get (x)\n"
         "/* two\n   lines */\n")

curi = "file:///nonexistent/ws/c.mpl"
ctext = "$decl main $func () $call HM.str_hash (\"a\")\n"
cdiag = {"range": {"start": {"line": 0, "character": 26}, "end": {"line": 0, "character": 28}},
         "severity": 1, "message": "unknown name 'HM'"}

duri = "file:///nonexistent/ws/d.mpl"
dtext = ("$decl mk $func ($decl a 0) {\n"
         "  $decl w   {\n"
         "    $decl x a\n"
         "    $derive (eq, show)\n"
         "  }\n"
         "  $decl ret w\n"
         "}.ret\n"
         "$decl p $call mk (1)\n"
         "$decl t $call p.eq ($call mk (2))\n")

muri = "file:///nonexistent/ws/m.mpl"
mtext = ("$decl mk $func ($decl a 0) {\n"
         "  $decl w   {\n"
         "    $decl x a\n"
         "    $prop get $func () w.x\n"
         "  }\n"
         "  $decl ret w\n"
         "}.ret\n"
         "$decl p $call mk (1)\n"
         "$decl t $call add ($call p.get (), $call p.get ())\n")
nuri = "file:///nonexistent/ws/n.mpl"
ntext = mtext + "$decl u $call ($call mk (2)).get ()\n"

iuri = "file:///nonexistent/ws/i.mpl"
itext = "$decl a 1\n$decl s \"é😀\"  $decl b 2\n"


# The position of `word` on line `line` of `text`, `k` characters after it, in UTF-16 units.
def u16(text, line, word, k=0):
    ln = text.split("\n")[line]
    i = ln.index(word) + k
    return {"line": line, "character": len(ln[:i].encode("utf-16-le")) // 2}


def at(line, word):
    return {"line": line, "character": rtext.split("\n")[line].index(word)}


msgs = [
    {"id": 1, "method": "initialize",
     "params": {"rootUri": "file:///nonexistent/ws", "capabilities": {},
                "initializationOptions": {"roots": ["lib", "/abs/lib"]}}},
    {"method": "initialized", "params": {}},
    # A type error, an unknown name after text needing two UTF-16 units, an import that
    # cannot be read.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": uri, "languageId": "morphl", "version": 1,
                "text": "$decl a $call add (1, \"x\")\n$decl s \"é😀\"  $decl b zz\n"
                        "$decl m $import \"nope\"\n"}}},
    # The index, asked of the open document: `b` follows text needing two UTF-16 units for a
    # code point, so its position is converted both ways; `add` is the root block's, which
    # has a type and no definition.
    {"id": 4, "method": "textDocument/hover",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 21}}},
    {"id": 5, "method": "textDocument/definition",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 21}}},
    {"id": 6, "method": "textDocument/hover",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 15}}},
    {"id": 7, "method": "textDocument/definition",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 15}}},
    # Completion after `ad` in `add`: the root block's names starting with it.
    {"id": 8, "method": "textDocument/completion",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 16}}},
    # References to `b`, with its definition and without; and the document's symbols.
    {"id": 9, "method": "textDocument/references",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 21},
                "context": {"includeDeclaration": True}}},
    {"id": 10, "method": "textDocument/references",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 21},
                "context": {"includeDeclaration": False}}},
    {"id": 11, "method": "textDocument/documentSymbol",
     "params": {"textDocument": {"uri": uri}}},
    # Clean, then two syntax errors.
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": uri, "version": 2},
                "contentChanges": [{"text": "$decl a 1\n"}]}},
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": uri, "version": 3},
                "contentChanges": [{"text": "$decl a $call add (1, \n"}]}},
    {"method": "textDocument/didSave", "params": {"textDocument": {"uri": uri}}},
    {"id": 2, "method": "textDocument/hover", "params": {}},
    {"method": "textDocument/didClose", "params": {"textDocument": {"uri": uri}}},
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": "file:///nonexistent/ws/big.mpl", "version": 1,
                                 "text": big}}},
    # A URI's escapes are UTF-8 bytes, decoded as a code point each: the failing import names
    # the directory decoded. Escapes that are not a code point's encoding stay as written —
    # a lead byte without its continuation, an encoded surrogate.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": "file:///nonexistent/caf%C3%A9%F0%9F%98%80/x.mpl",
                                 "version": 1, "text": "$decl m $import \"nope\"\n"}}},
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": "file:///nonexistent/bad%C3x%ED%A0%80%41/y.mpl",
                                 "version": 1, "text": "$decl m $import \"nope\"\n"}}},
    # Rename, in a document of its own: the workspace has no file on disk, so only the
    # document is asked. `f` and its uses, one in a template's body, which nothing
    # specialises; a name the root block binds; `f` to a name the file binds already (more
    # errors after it), `n` to `add`, which the call would then read (another definition's
    # name); a template whose body names it; a new name that is not one; a template's
    # generic; and a function's recursive call.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": ruri, "version": 1, "text": rtext}}},
    {"id": 12, "method": "textDocument/prepareRename",
     "params": {"textDocument": {"uri": ruri}, "position": at(1, "f (2)")}},
    {"id": 13, "method": "textDocument/prepareRename",
     "params": {"textDocument": {"uri": ruri}, "position": at(0, "add")}},
    {"id": 14, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(1, "f (2)"), "newName": "k"}},
    {"id": 15, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(1, "f (2)"), "newName": "g"}},
    {"id": 16, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(0, "n 0"), "newName": "add"}},
    {"id": 17, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(2, "t $"), "newName": "u"}},
    {"id": 18, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(1, "f (2)"), "newName": "1x"}},
    {"id": 19, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(2, "T $"), "newName": "E"}},
    {"id": 20, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": ruri}, "position": at(3, "h $"), "newName": "down"}},
    # In the template's body, which nothing specialises: `x`'s type is the generic by name,
    # the generic's definition is its binder, and completing `f` offers the file's `f`.
    {"id": 21, "method": "textDocument/hover",
     "params": {"textDocument": {"uri": ruri}, "position": at(2, "x))")}},
    {"id": 22, "method": "textDocument/definition",
     "params": {"textDocument": {"uri": ruri}, "position": at(2, "T) $")}},
    {"id": 23, "method": "textDocument/completion",
     "params": {"textDocument": {"uri": ruri},
                "position": {"line": 2, "character": rtext.split("\n")[2].index("f (x)") + 1}}},
    # Signature help in a document being typed, which does not parse: inside `f`'s arguments,
    # at its second, with its parameters' names; inside `add`'s, typed within them, its two
    # candidates; and before any call, nothing.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": suri, "version": 1, "text": stext}}},
    {"id": 24, "method": "textDocument/signatureHelp",
     "params": {"textDocument": {"uri": suri},
                "position": {"line": 1, "character": stext.split("\n")[1].index("$call add")}}},
    {"id": 25, "method": "textDocument/signatureHelp",
     "params": {"textDocument": {"uri": suri},
                "position": {"line": 1, "character": len(stext.split("\n")[1])}}},
    {"id": 26, "method": "textDocument/signatureHelp",
     "params": {"textDocument": {"uri": suri}, "position": {"line": 0, "character": 0}}},
    # Document highlight: `f` in `r.mpl` where it is used, its definition marked as written,
    # one use inside the template's body; and `add`, which the root block binds, is nowhere.
    {"id": 27, "method": "textDocument/documentHighlight",
     "params": {"textDocument": {"uri": ruri}, "position": at(1, "f (2)")}},
    {"id": 28, "method": "textDocument/documentHighlight",
     "params": {"textDocument": {"uri": ruri}, "position": at(0, "add")}},
    # Workspace symbols: the workspace's root has no files on disk, so the open documents'
    # names, by URI — those with `f` in them; `G` finds `g`, case aside; and a query nothing
    # holds finds nothing. `s.mpl` binds both and does not parse, so it has none.
    {"id": 29, "method": "workspace/symbol", "params": {"query": "f"}},
    {"id": 30, "method": "workspace/symbol", "params": {"query": "G"}},
    {"id": 31, "method": "workspace/symbol", "params": {"query": "qqq"}},
    # Incremental changes: in one message, `2` replaced after text needing two UTF-16 units
    # for a code point, then a line added after the last, each change applied to the text the
    # one before it left; then that line removed by a range ending past the document.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": iuri, "version": 1, "text": itext}}},
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": iuri, "version": 2},
                "contentChanges": [
                    {"range": {"start": u16(itext, 1, "2"), "end": u16(itext, 1, "2", 1)},
                     "text": "zz"},
                    {"range": {"start": {"line": 2, "character": 0},
                               "end": {"line": 2, "character": 0}},
                     "text": "$decl c $call add (1, \"x\")\n"}]}},
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": iuri, "version": 3},
                "contentChanges": [
                    {"range": {"start": {"line": 2, "character": 0},
                               "end": {"line": 99, "character": 0}}, "text": ""}]}},
    # A save checks every open document again, since each may import the saved one from
    # disk: `r.mpl` first, then the rest by URI.
    {"method": "textDocument/didSave", "params": {"textDocument": {"uri": ruri}}},
    # Folding ranges: the comment run, the imports, `f` down to above its `}.ret` (its
    # parameters' and the call's parentheses inside), and `g` without the comment after it.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": furi, "version": 1, "text": ftext}}},
    {"id": 32, "method": "textDocument/foldingRange",
     "params": {"textDocument": {"uri": furi}}},
    # Semantic tokens: a comment, keywords, a string with code points needing two UTF-16
    # units before a name on its line, a library function, a block, a method, a template, its
    # generic and parameter, and a block comment a token per line.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": turi, "version": 1, "text": ttext}}},
    {"id": 33, "method": "textDocument/semanticTokens/full",
     "params": {"textDocument": {"uri": turi}}},
    # A code action for `HM.str_hash` with `HM` unbound: the workspace has no files on disk,
    # so no module offers `str_hash` and there is no fix (build.zig checks `--imports` over
    # real ones); and one for a diagnostic the action does not answer.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": curi, "version": 1, "text": ctext}}},
    {"id": 34, "method": "textDocument/codeAction",
     "params": {"textDocument": {"uri": curi}, "range": cdiag["range"],
                "context": {"diagnostics": [cdiag]}}},
    {"id": 35, "method": "textDocument/codeAction",
     "params": {"textDocument": {"uri": curi}, "range": cdiag["range"],
                "context": {"diagnostics": [dict(cdiag, message="cannot project")]}}},
    # A derived member (DERIVE.md): `eq` is the `$prop` the parser wrote, so hover gives its
    # type and definition the `$derive` that asked for it; a member off a value is found by
    # its identity in the value's type (`prop_site`). The workspace reaches no `std/`, so the `$import`s the members make in place
    # cannot be read, reported at the first field each member compares or writes, and what
    # they read from them is ⊥.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": duri, "version": 1, "text": dtext}}},
    {"id": 36, "method": "textDocument/hover",
     "params": {"textDocument": {"uri": duri}, "position": u16(dtext, 8, "eq")}},
    {"id": 37, "method": "textDocument/definition",
     "params": {"textDocument": {"uri": duri}, "position": u16(dtext, 8, "eq")}},
    # The block's references and highlights are where the source writes `w`: the expansion's
    # own nodes naming it, at columns of the `$derive`, are left out (`spelt_at`).
    {"id": 41, "method": "textDocument/references",
     "params": {"textDocument": {"uri": duri}, "position": u16(dtext, 1, "w"),
                "context": {"includeDeclaration": True}}},
    {"id": 42, "method": "textDocument/documentHighlight",
     "params": {"textDocument": {"uri": duri}, "position": u16(dtext, 1, "w")}},
    # Inside the `$derive`, where the expansion's nodes sit, nothing: a use the document does
    # not spell where it is recorded is not a use (`spelt`).
    {"id": 43, "method": "textDocument/hover",
     "params": {"textDocument": {"uri": duri}, "position": u16(dtext, 3, "$derive")}},
    # ...and a hand-written one, off a top-level block, inside a template's body.
    {"id": 38, "method": "textDocument/definition",
     "params": {"textDocument": {"uri": turi}, "position": u16(ttext, 3, "get")}},
    # Rename of a member used through a value: its `$prop` and each `p.get`, found by the
    # identity `get` has in `p`'s type; and refused where one is called off a call's result,
    # a projection off something other than a name.
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": muri, "version": 1, "text": mtext}}},
    {"id": 39, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": muri}, "position": u16(mtext, 8, "get"),
                "newName": "value"}},
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": nuri, "version": 1, "text": ntext}}},
    {"id": 40, "method": "textDocument/rename",
     "params": {"textDocument": {"uri": nuri}, "position": u16(ntext, 8, "get"),
                "newName": "value"}},
    {"id": 3, "method": "shutdown"},
    {"method": "exit"},
]

out = sys.stdout.buffer
for i, m in enumerate(msgs):
    body = json.dumps(dict({"jsonrpc": "2.0"}, **m), ensure_ascii=False).encode()
    # Header names are case-insensitive; one message says so, and one carries a second
    # header the server must skip.
    head = b"content-length" if i == 1 else b"Content-Length"
    extra = b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n" if i == 2 else b""
    out.write(extra + head + b": %d\r\n\r\n" % len(body) + body)
    if i == 14:
        bad = b"{not json"
        out.write(b"Content-Length: %d\r\n\r\n" % len(bad) + bad)
