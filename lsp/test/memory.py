#!/usr/bin/env python3
# Writes lsp/test/memory.in, which `zig build test-lsp-memory` redirects into morphl-lsp (a
# seekable stdin, so every change is checked as it arrives): rounds of changes, requests of
# every kind, a save, and a second document opened and closed, then `morphl/memory`, the
# server's resident size, after a few warm-up rounds and again at the end. The compiled runtime
# frees only what is freed, so what a message leaves behind is kept for good; the step fails
# when the size grew by more than its bound over the rounds between. Regenerate from the
# repository's root:
#
#   python3 lsp/test/memory.py > lsp/test/memory.in
import json
import sys

uri = "file:///nonexistent/ws/m.mpl"
text = ("$decl f $func ($decl n 0, $decl s \"\") $call add (n, 1)\n"
        "$decl g $func () $call f (2, \"é😀\")\n"
        "$decl h $func () $call f ($call f (3, \"x\"), \"y\")\n"
        "$decl bad $call add (1, \"q\")\n"
        "// x\n")
lines = text.split("\n")
ouri = "file:///nonexistent/ws/other.mpl"
other = "// filler\n" * 1000 + "$decl z $call add (1, \"q\")\n"

out = []
ids = [10]


def send(o):
    b = json.dumps(o).encode()
    out.append(b"Content-Length: %d\r\n\r\n" % len(b) + b)


def at(line, word, k=0):
    return {"line": line, "character": lines[line].index(word) + k}


def req(method, params):
    ids[0] += 1
    send({"id": ids[0], "method": method, "params": params})


def doc(pos):
    return {"textDocument": {"uri": uri}, "position": pos}


def round_(k):
    # A character typed on the comment line and taken out again.
    for ins, a, b in (("z", 4, 4), ("", 4, 5)):
        send({"method": "textDocument/didChange",
              "params": {"textDocument": {"uri": uri, "version": 0},
                         "contentChanges": [{"range": {"start": {"line": 4, "character": a},
                                                       "end": {"line": 4, "character": b}},
                                             "text": ins}]}})
    req("textDocument/hover", doc(at(1, "f (2")))
    req("textDocument/definition", doc(at(1, "f (2")))
    req("textDocument/completion", doc(at(0, "add", 2)))
    req("textDocument/references",
        dict(doc(at(1, "f (2")), context={"includeDeclaration": True}))
    req("textDocument/documentHighlight", doc(at(1, "f (2")))
    req("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
    req("textDocument/foldingRange", {"textDocument": {"uri": uri}})
    req("textDocument/semanticTokens/full", {"textDocument": {"uri": uri}})
    req("textDocument/signatureHelp", doc(at(2, "3")))
    req("textDocument/prepareRename", doc(at(1, "f (2")))
    req("textDocument/rename", dict(doc(at(1, "f (2")), newName="k"))
    req("workspace/symbol", {"query": "f"})
    req("textDocument/codeAction", {})
    if k % 5 == 0:
        send({"method": "textDocument/didSave", "params": {"textDocument": {"uri": uri}}})
        send({"method": "textDocument/didOpen",
              "params": {"textDocument": {"uri": ouri, "version": 1, "text": other}}})
        send({"method": "textDocument/didChange",
              "params": {"textDocument": {"uri": ouri, "version": 2},
                         "contentChanges": [{"text": other + "// y\n"}]}})
        send({"method": "textDocument/didClose", "params": {"textDocument": {"uri": ouri}}})


send({"id": 1, "method": "initialize",
      "params": {"rootUri": "file:///nonexistent/ws", "capabilities": {}}})
send({"method": "initialized", "params": {}})
send({"method": "textDocument/didOpen",
      "params": {"textDocument": {"uri": uri, "version": 1, "text": text}}})
for k in range(10):
    round_(k)
send({"id": 1000, "method": "morphl/memory", "params": {}})
for k in range(40):
    round_(k)
send({"id": 1001, "method": "morphl/memory", "params": {}})
send({"id": 2, "method": "shutdown"})
send({"method": "exit"})
sys.stdout.buffer.write(b"".join(out))
