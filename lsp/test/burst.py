#!/usr/bin/env python3
# Writes lsp/test/burst.in, which `zig build test-lsp` pipes into morphl-lsp in one write (it is
# under PIPE_BUF, 4096 bytes, so the server reads it whole): a document opened, changed twice
# and asked for signature help, with no pause. A change waiting behind another is not checked,
# so the replies must be the help and then one set of diagnostics, the last text's, published
# when the input ends. Regenerate both from the repository root:
#
#   python3 lsp/test/burst.py > lsp/test/burst.in
#   cat lsp/test/burst.in | zig-out/bin/morphl-lsp > lsp/test/burst.out
import json
import sys

uri = "file:///nonexistent/ws/burst.mpl"
v1 = "$decl a $call add (1, \"x\")\n"
v2 = "$decl a $call add (1, 2)\n"
v3 = "$decl a $call add (1, 2)\n$decl b $call add (a, \"y\")\n"
msgs = [
    {"id": 1, "method": "initialize",
     "params": {"rootUri": "file:///nonexistent/ws", "capabilities": {}}},
    {"method": "initialized", "params": {}},
    {"method": "textDocument/didOpen",
     "params": {"textDocument": {"uri": uri, "languageId": "morphl", "version": 1, "text": v1}}},
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": v2}]}},
    {"method": "textDocument/didChange",
     "params": {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": v3}]}},
    {"id": 2, "method": "textDocument/signatureHelp",
     "params": {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 22}}},
]
out = sys.stdout.buffer
data = b""
for m in msgs:
    body = json.dumps(dict({"jsonrpc": "2.0"}, **m)).encode()
    data += b"Content-Length: %d\r\n\r\n" % len(body) + body
assert len(data) < 4096
out.write(data)
