const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const st0 = stage0(b, target, optimize);
    const exe = st0.exe;
    const diag = st0.mods[0];
    const keyword = st0.mods[1];
    const lexer = st0.mods[2];
    const ast = st0.mods[3];
    const parser = st0.mods[4];
    const interp = st0.mods[5];
    const main_mod = st0.mods[6];

    // The interpreter every morphl test step runs on. A Debug build interprets about 9x
    // slower, and the slowest test (`tyio_test` over `emit.mpl`, since compiled) took 724s
    // Debug against 88s ReleaseSafe — which set `zig build test`'s wall time on its own.
    // ReleaseSafe keeps Zig's safety checks, so a bug in stage 0 still traps rather than
    // misbehaving. `-Doptimize=` above Debug is used as given; the installed `morphlc` and
    // the Zig unit tests are unaffected.
    const runner = if (optimize == .Debug) stage0(b, target, .ReleaseSafe).exe else exe;

    b.installArtifact(exe);

    const run = b.addRunArtifact(exe);
    run.step.dependOn(b.getInstallStep());
    if (b.args) |args| run.addArgs(args);
    b.step("run", "Run morphlc").dependOn(&run.step);

    // `zig build test` runs every module's tests. Each module is also testable
    // directly, e.g. `zig test -Mroot=lib/lexer/lexer.zig ...` — but the
    // import wiring makes `zig build test` the path of least friction.
    const test_step = b.step("test", "Run all tests");
    for ([_]*std.Build.Module{ diag, keyword, lexer, ast, parser, interp, main_mod }) |mod| {
        const t = b.addTest(.{ .root_module = mod });
        const mod_run = b.addRunArtifact(t);
        // From the build root, so a test may read a source file by path — the
        // root-block agreement test reads `stage1/infer.mpl`.
        mod_run.setCwd(b.path("."));
        test_step.dependOn(&mod_run.step);
    }

    // STYLE.md's mechanical rules over stage 1's morphl source: no tabs, no trailing
    // whitespace, 100 columns with a string literal's contents exempt. Side effects,
    // because the `.mpl` files are not declared inputs and a cached pass would outlive
    // an edit — the same reason every stage-1 step has them.
    const style_exe = b.addExecutable(.{
        .name = "stylecheck",
        .root_module = b.createModule(.{
            .root_source_file = b.path("tools/stylecheck.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const style_run = b.addRunArtifact(style_exe);
    style_run.setCwd(b.path("."));
    style_run.addArgs(&.{ "stage1", "stage1/fixtures", "std", "tests", "lsp" });
    style_run.has_side_effects = true;
    const style_step = b.step("test-style", "Check stage 1's morphl source against STYLE.md");
    style_step.dependOn(&style_run.step);
    test_step.dependOn(&style_run.step);

    // The round trip stage 2 will need: morphl → C → binary → the right answer.
    // Compiled at -O0 on purpose, so that a tail call surviving as a call would
    // overflow rather than be optimised into a loop behind our backs — the loop
    // has to be ours (§6a).
    // ---------------------------------------------------------------- stage 2
    //
    // `bootstrap/mplc.c` is stage 1 emitted by stage 1 — BOOTSTRAP's stage 2 —
    // and it is committed on purpose. Regenerating it from stage 0 costs ~90
    // minutes; `cc` costs seconds. That is the usual bootstrap trade, and the
    // alternative is worse: the fast compiler would exist only on whichever
    // machine last built it, which is exactly where it was before this step.
    const stage2_step = b.step("stage2", "Build mplc from the committed bootstrap C");
    // `-Wno-unused-but-set-variable` for §7.8's `⊥`: a `panic`'s result gets a
    // temporary that is assigned and never read, because nothing after a `panic`
    // runs. Correct C for the construct, so it is silenced rather than worked
    // around — same judgement as `-Wno-unused-function` for the fixtures.
    const mplc_cc = b.addSystemCommand(&.{
        "cc", "-O2", "-Wall", "-Wno-unused-function", "-Wno-unused-but-set-variable",
    });
    // `-Dgc=true`: the collected build (RECLAIM.md), the same C over Boehm's allocator,
    // which every step below then uses. Zeroed locals keep stale pointers out of the
    // conservative scan: a `nil` node's unused bytes are copied from stack temporaries.
    // With them gcc reports one `-Wmaybe-uninitialized` it does not report without, about
    // a local the flag has zeroed, so that warning is off in this build alone.
    const gc = b.option(bool, "gc", "Build mplc over Boehm's collector (needs libgc)") orelse false;
    if (gc) {
        mplc_cc.addArgs(&.{
            "-ftrivial-auto-var-init=zero", "-Wno-maybe-uninitialized", "-include",
        });
        mplc_cc.addFileArg(b.path("bootstrap/gc_shim.h"));
    }
    mplc_cc.addArg("-o");
    const mplc_bin = mplc_cc.addOutputFileArg("mplc");
    mplc_cc.addFileArg(b.path("bootstrap/mplc.c"));
    if (gc) mplc_cc.addArg("-lgc");
    stage2_step.dependOn(&b.addInstallBinFile(mplc_bin, "mplc").step);

    // Stage 1's drivers, compiled (BOOTSTRAP §0.2). Stage 0 stopped being able to load the
    // compiler's source at the first feature graduated past the bootstrap subset, so every
    // step that ran a driver under it runs one of these: the *current* `stage1/` compiled by
    // the committed `mplc`, which is what stage 0 interpreting it used to mean.
    const drv_emit_c = compiledDriver(b, mplc_bin, "stage1/emit_c.mpl");
    const drv_opt_c = compiledDriver(b, mplc_bin, "stage1/opt_c.mpl");
    const drv_typecheck = compiledDriver(b, mplc_bin, "stage1/typecheck.mpl");
    const drv_lower_dump = compiledDriver(b, mplc_bin, "stage1/lower_dump.mpl");
    const drv_emit_one = compiledDriver(b, mplc_bin, "stage1/emit_one.mpl");
    const drv_iface_dump = compiledDriver(b, mplc_bin, "stage1/iface_dump.mpl");

    const s2_step = b.step("test-stage2", "mplc against the current stage1/, and the committed C against itself");

    const emit_step = b.step("test-emit", "Compile each fixture to C, build it, run it");
    const run0_step = b.step("test-run0", "Run each fixture under stage 0 and check it answers as compiled");
    // §7.6 makes a `$new` a C local, released by C's return, and §5.3a is the whole of
    // what makes that sound. A wrong lifetime is a dangling stack pointer, which an
    // ordinary run may well survive, so every fixture also runs under AddressSanitizer —
    // with use-after-return detection, which is what catches a local outliving its
    // function — and UBSan, and must print nothing but its answer.
    const asan_step = b.step("test-asan", "Run each fixture under AddressSanitizer and UBSan");
    // `host` is an extra C file linked in beside the emitted one: §4.16's fixture
    // needs C functions to bind, and providing them here is the point — a symbol
    // from libc proves nothing about a signature the target supplies itself.
    // `stage0 = false` marks a fixture outside stage 0's subset (BOOTSTRAP.md §1.2) other
    // than through `$extern`.
    for ([_]struct { src: []const u8, want: []const u8, host: ?[]const u8 = null, stage0: bool = true }{
        .{ .src = "stage1/fixtures/fact.mpl", .want = "3628800\n" },
        .{ .src = "stage1/fixtures/blocks.mpl", .want = "16\n" },
        .{ .src = "stage1/fixtures/strings.mpl", .want = "hello, world! 9 a\n" },
        .{ .src = "stage1/fixtures/storage.mpl", .want = "154\n" },
        .{ .src = "stage1/fixtures/match.mpl", .want = "25\n" },
        // §4.7's catch-all on a name bound to storage, which stage 0 alone never matched:
        // it dereferenced the scrutinee and not a name pattern. 2122121.
        .{ .src = "stage1/fixtures/match_storage.mpl", .want = "2122121\n" },
        .{ .src = "stage1/fixtures/closures.mpl", .want = "42\n" },
        .{ .src = "stage1/fixtures/try.mpl", .want = "5\n" },
        .{ .src = "stage1/fixtures/local_try.mpl", .want = "563786\n" },
        .{ .src = "stage1/fixtures/mutual.mpl", .want = "1\n" },
        .{ .src = "stage1/fixtures/mutual_sig.mpl", .want = "9\n" },
        .{ .src = "stage1/fixtures/unions.mpl", .want = "91\n" },
        .{ .src = "stage1/fixtures/props.mpl", .want = "169\n" },
        .{ .src = "stage1/fixtures/template.mpl", .want = "43\n" },
        .{ .src = "stage1/fixtures/import.mpl", .want = "57\n" },
        .{ .src = "stage1/fixtures/list.mpl", .want = "20\n" },
        .{ .src = "stage1/fixtures/group.mpl", .want = "49\n" },
        .{ .src = "stage1/fixtures/coerce.mpl", .want = "321\n" },
        .{ .src = "stage1/fixtures/scope.mpl", .want = "17\n" },
        .{ .src = "stage1/fixtures/alloc.mpl", .want = "41\n" },
        .{ .src = "stage1/fixtures/option.mpl", .want = "33\n" },
        .{ .src = "stage1/fixtures/mutual_import.mpl", .want = "5\n" },
        .{ .src = "stage1/fixtures/mu_group.mpl", .want = "2143\n" },
        .{ .src = "stage1/fixtures/ref_join.mpl", .want = "387101242\n" },
        .{ .src = "stage1/fixtures/match_scrut.mpl", .want = "6\n" },
        .{ .src = "stage1/fixtures/short_circuit.mpl", .want = "123451\n" },
        // An intrinsic's option whose payload nothing reads: its members were never
        // interned, and the union came out as two `int64_t`s that `cc` refused.
        .{ .src = "stage1/fixtures/opt_unread.mpl", .want = "86322\n" },
        // A value template as an inline constructor: its `$new`'s deferral belongs to the
        // `$decl` that binds the instance, as a `$new` written there would.
        .{ .src = "stage1/fixtures/tmpl_own.mpl", .want = "213654987321112 hits=1" },
        // A constructor's deferral reads its template's `$prop` (§4.15a), specialised inside
        // a function: refused before props were marked compile-time (`is_prop`).
        .{ .src = "stage1/fixtures/defer_prop.mpl", .want = "162\n" },
        // BUILD.md's B1: `./` and `../` from the importing file, a logical name from the
        // entry's directory, and the two spellings of one file one module.
        .{ .src = "stage1/fixtures/rel_import.mpl", .want = "47\n" },
        // BUILD.md's B1: two modules with one basename in different directories, two names.
        .{ .src = "stage1/fixtures/same_name.mpl", .want = "521431\n" },
        // BUILD.md's B2: `$array (e, …)`, typed at its first item and evaluated left to right,
        // made of the root's `array` and `at` whatever the scope calls them.
        .{ .src = "stage1/fixtures/array_lit.mpl", .want = "615136353911\n" },
        // SPEC §5.3a, STORAGE.md R3: a function whose body is a `$new` constructs into its
        // caller, so the call is that `$new` and the caller's `$decl` owns it. `tmpl_own`'s
        // cases as functions, and forwarding, an alias, `$mut`, an arm, a call that may hand
        // it back, a local constructor, another module's, and top-level owners.
        .{ .src = "stage1/fixtures/ctor.mpl", .want = "t 213654987032111254332112478 5 hits=1e u " },
        // A constructor with a `$try` can fail: what was registered before it runs in the
        // constructor, and the caller releases the block only if it was built.
        .{ .src = "stage1/fixtures/ctor_try.mpl", .want = "75117143131269116 19u " },
        // A constructed block's deferral is its place's: a copy read out of it (identity,
        // value parameter, record field) runs none, so a counted handle counts once.
        .{ .src = "stage1/fixtures/ctor_copy.mpl", .want = " in:111d0 end:0" },
        // SPEC §5.3a: `$alloc` of a constructing call allocates the built block, and its
        // deferrals are the allocator's — run by `$free`, never by the frame — so one
        // constructor serves both lifetimes; fallible, it answers `<&^T, none>`, and `$try`
        // leaves the reference `$free` takes. Compiled only: stage 0 releases nothing.
        .{ .src = "stage1/fixtures/ctor_alloc.mpl", .want = "3254671710", .stage0 = false },
        .{ .src = "stage1/fixtures/bytes.mpl", .want = "12006629424", .stage0 = false },
        // TEXT.md step 7: the `[T]` over raw memory, sized by `size_of`.
        .{ .src = "stage1/fixtures/array_view.mpl", .want = "213024\n", .stage0 = false },
        // §7.6: the root allocator conforms to a trait of its members, `M.any`'s among them.
        .{ .src = "stage1/fixtures/root_alloc.mpl", .want = "4251\n", .stage0 = false },
        .{ .src = "stage1/fixtures/ctor_recv.mpl", .want = "6652128997744", .stage0 = false },
        // §4.10: an `$overload` member whose candidates name the receiver, the chosen one a
        // closure over it called where it stands; and one of a constructor's block.
        .{ .src = "stage1/fixtures/over_recv.mpl", .want = "93506211\n" },
        .{ .src = "stage1/fixtures/over_recv_ctor.mpl", .want = "2145\n", .stage0 = false },
        // SPEC §5.3a's A0: storage holds no place that may end before it — so a frame `$new`
        // may hold places made before it, `$set` a lent place into a cell made here, and a
        // constructor keep a place its caller lent. Each aliases.
        .{ .src = "stage1/fixtures/a0_age.mpl", .want = "111048" },
        // SPEC §5.3a, composition: a constructor's own storage built in place in its caller's
        // region — direct, nested, forwarded, through a value, local and short — and, compiled
        // only since stage 0 has no `$free`, allocated with the block as one object.
        .{ .src = "stage1/fixtures/compose.mpl", .want = "73584638\n" },
        .{ .src = "stage1/fixtures/compose_alloc.mpl", .want = "901524\n", .stage0 = false },
        // DEFER.md step 5: an ephemeral place is released where it is consumed — before a
        // body's tail call, and mid-item — and a loop holding one stays in constant space.
        .{ .src = "stage1/fixtures/release.mpl", .want = "123456789101323 200000" },
        // SPEC §5.4: an argument to a parameter typed as a union with a storage member is
        // not read through, so a fallible constructor's `<&T, none>` passes as it is.
        .{ .src = "stage1/fixtures/ref_arg.mpl", .want = "1762 9" },
        // Arms that each call one constructor: the function forwards to it.
        .{ .src = "stage1/fixtures/ctor_arms.mpl", .want = "u1u2g3g5g62qpq 12356270" },
        // A constructor as a value: a call through one answers its `drop` beside the block.
        .{ .src = "stage1/fixtures/ctor_value.mpl", .want = "wawbkbuaubwawtptoawdawb 12344567068119" },
        // A top-level item calling a constructor through a value is the program's to own: its
        // deferral runs after `main`, the entry's newest first, then its module's.
        .{ .src = "stage1/fixtures/ctor_top.mpl", .want = "e init main 11\na3 a2 b1 c5\n" },
        // A block's local constructor as a value: its shim is a closure capturing it.
        .{ .src = "stage1/fixtures/ctor_local.mpl", .want = "wawbkcpwpzuptqt 57739470" },
        // Arms that call one constructor through different names forward to it.
        .{ .src = "stage1/fixtures/ctor_alias.mpl", .want = "uauaxafagaga 2 31" },
        // A `$new` with a deferral in a parameter default, a type-only position: its
        // deferral was left on the enclosing frame and named captures it did not have.
        .{ .src = "stage1/fixtures/default_defer.mpl", .want = "421\n" },
        .{ .src = "stage1/fixtures/effect_drop.mpl", .want = "7041\n" },
        .{ .src = "stage1/fixtures/prop_union.mpl", .want = "9\n" },
        // Props' quiet first pass leaves nothing of places behind for the real one (§5.3a).
        .{ .src = "stage1/fixtures/prop_places.mpl", .want = "73\n" },
        .{ .src = "stage1/fixtures/quiet_notes.mpl", .want = "14\n" },
        // §3.3's top-level `$prop`s. All four shapes §1.1 allows, because each takes a
        // different route through `lower_prop_*`: a scalar is read off the type, a
        // prop-only block and a `$func` keep their source, and a `$template` is what
        // `$specialize` consumes. 58, and before the fix this did not lower at all.
        .{ .src = "stage1/fixtures/topprop.mpl", .want = "58\n" },
        // An **empty** module is a valid empty block (§3.3, §2.1), not an error. Both
        // passes flattened §8's `read_file` option to a string, so a file that could not
        // be read and a file that is empty were one case. 9.
        .{ .src = "stage1/fixtures/empty_import.mpl", .want = "9\n" },
        .{ .src = "stage1/fixtures/effect.mpl", .want = "46\n" },
        .{ .src = "stage1/fixtures/init_order.mpl", .want = "106\n" },
        .{ .src = "stage1/fixtures/alias.mpl", .want = "42\n" },
        .{ .src = "stage1/fixtures/tramp.mpl", .want = "21\n" },
        .{ .src = "stage1/fixtures/tramp_shim.mpl", .want = "7864\n" },
        .{ .src = "stage1/fixtures/tramp_up.mpl", .want = "536922\n" },
        .{ .src = "stage1/fixtures/extern.mpl", .want = "185\n",
           .host = "stage1/fixtures/extern_host.c" },
        .{ .src = "stage1/fixtures/arrays.mpl", .want = "12\n" },
        // §8's arrays at any element type — `Int`, a record, `Bool`, an array — each call
        // typed from its own arguments (STDLIB.md, P3). 5012.
        .{ .src = "stage1/fixtures/arrays_any.mpl", .want = "5012\n" },
        .{ .src = "stage1/fixtures/write.mpl", .want = "161\n" },
        // BOOTSTRAP §2's `make_dir` and `$primitives.list_dir`: a tree made, listed sorted with its
        // directory marked, and each way either answers `none` or `err`.
        .{ .src = "stage1/fixtures/dirs.mpl",
           .want = "ok ok alpha.txt|mid/|zeta.txt| x| none none none err err err" },
        // §8's `concat_all`: none, one and several pieces, multi-byte and empty ones, a million,
        // and the intrinsic as a value, aliased and passed (STRINGS.md).
        .{ .src = "stage1/fixtures/concat_all.mpl", .want = "[] [one] [a,b,c] [ü€😀] [xy] 3000000 abc|abc 6 a-b-c" },
        // §8's `$primitives`: a member is the primitive whatever the file binds — its own
        // `concat`, which calls the member — as a call, an alias at top level and in a block,
        // a value and a parameter's default, and the option-returning members (TEXT.md).
        .{ .src = "stage1/fixtures/primitives.mpl", .want = "ba[42]é?missing7" },
        .{ .src = "stage1/fixtures/fwd_init.mpl", .want = "126\n" },
        .{ .src = "stage1/fixtures/fwd_local.mpl", .want = "1048\n" },
        .{ .src = "stage1/fixtures/module_value.mpl", .want = "41\n" },
        .{ .src = "stage1/fixtures/prop_param.mpl", .want = "98\n" },
        .{ .src = "stage1/fixtures/defaults.mpl", .want = "247\n" },
        .{ .src = "stage1/fixtures/init_fwd.mpl", .want = "22\n" },
        // §4.9's instance semantics for a template body with `$decl`s: storage per
        // evaluation, an argument evaluated once, props shared. 140.
        .{ .src = "stage1/fixtures/instance.mpl", .want = "140\n" },
        // The generic in type-only positions inside the `$decl`s, through the real
        // prelude's `list`. 6.
        .{ .src = "stage1/fixtures/instance_list.mpl", .want = "6\n" },
        // §4.9's self-specialisation, in the entry file and in a module member, and a
        // prop whose value is its own specialisation. 21.
        .{ .src = "stage1/fixtures/selfspec.mpl", .want = "21\n" },
        .{ .src = "stage1/fixtures/local_tmpl.mpl", .want = "573578\n" },
        .{ .src = "stage1/fixtures/local_prop.mpl", .want = "217646\n" },
        .{ .src = "stage1/fixtures/short_self.mpl", .want = "43607\n" },
        .{ .src = "stage1/fixtures/prim_value.mpl", .want = "32555871\n" },
        .{ .src = "stage1/fixtures/prop_dflt_local.mpl", .want = "34685\n" },
        .{ .src = "stage1/fixtures/short_alias.mpl", .want = "436\n" },
        .{ .src = "stage1/fixtures/prim_alias.mpl", .want = "44000000\n" },
        .{ .src = "stage1/fixtures/tmpl_frame_fn.mpl", .want = "3442440001222220\n", .stage0 = false },
        .{ .src = "stage1/fixtures/tmpl_value.mpl", .want = "43532\n" },
        .{ .src = "stage1/fixtures/self_shadow.mpl", .want = "32426\n" },
        .{ .src = "stage1/fixtures/main_union.mpl", .want = "5\n" },
        .{ .src = "stage1/fixtures/bool_lit.mpl", .want = "1\n" },
        .{ .src = "stage1/fixtures/spec_self.mpl", .want = "684173\n" },
        .{ .src = "stage1/fixtures/spec_direct.mpl", .want = "351742\n" },
        .{ .src = "stage1/fixtures/spec_tmpl_gen.mpl", .want = "56873\n" },
        .{ .src = "stage1/fixtures/spec_gen_prop.mpl", .want = "12782\n" },
        .{ .src = "stage1/fixtures/spec_frame.mpl", .want = "1169533939\n" },
        .{ .src = "stage1/fixtures/frames.mpl", .want = "1111111111\n" },
        .{ .src = "stage1/fixtures/short_local.mpl", .want = "1111111\n" },
        .{ .src = "stage1/fixtures/shadow_root.mpl", .want = "83291\n" },
        .{ .src = "stage1/fixtures/field_depth.mpl", .want = "916\n" },
        // §4.9's compile-time generics: a value in the type, and tags made by a
        // template. 61.
        .{ .src = "stage1/fixtures/ctgen.mpl", .want = "61\n" },
        // §4.10's receiver: top level, a member taken as a value, a block local to a
        // function, `$mut` storage, and a copy. 48.
        .{ .src = "stage1/fixtures/receiver.mpl", .want = "48\n" },
        // §4.10: a member's parameter default naming its own block is the block's type, not
        // the receiver, directly, through a specialisation and on `$mut` storage. 4111.
        .{ .src = "stage1/fixtures/self_param.mpl", .want = "4111\n" },
        // P11: a non-generic function taking a block whose members read their receiver,
        // reached through the parameter's type before the block is built — in the entry
        // file, a module member and a `$fwd`'d function. 3294.
        .{ .src = "stage1/fixtures/recv_param.mpl", .want = "3294\n" },
        .{ .src = "stage1/fixtures/recv_fwd.mpl", .want = "6\n" },
        // A block built inside its own recursive constructor, with a member taking another
        // of its type: the constructor's result closes twice, and `unroll`'s memo must not
        // keep a mid-knot unrolling. At the top level and in a template. 6205.
        .{ .src = "stage1/fixtures/wrap_self.mpl", .want = "6205\n" },
        // §4.15a's `$defer`: a scope, a plain value, `$try` returning and not, and nested
        // scopes — each step a digit, so the answer is the order. 132456876798.
        .{ .src = "stage1/fixtures/defer.mpl", .want = "132456876798\n" },
        // A `$try` returning a member nothing else interns: emit missed it and injected
        // type 0, returning an uninitialised result. 3.
        .{ .src = "stage1/fixtures/try_member.mpl", .want = "3\n" },
        // DEFER.md step 3: `$decl x $new { … $defer … }` in a scope runs the storage's
        // deferrals at its owner's block's end, in order, and on a `$try`. 2136549.
        .{ .src = "stage1/fixtures/defer_new.mpl", .want = "2136549\n" },
        // DEFER.md step 3: ephemeral storage dies with its item, a record owns its fields'
        // storage, a value block passes it out, a `$try` runs what is alive. 345687132456.
        .{ .src = "stage1/fixtures/defer_own.mpl", .want = "345687132456\n" },
        // DEFER.md example 10: a `$new` block in an `$if` or `$match` arm runs its
        // deferrals only if the arm ran — a flag per site, and a `$try` in the other arm
        // runs nothing of it. 9192384875761.
        .{ .src = "stage1/fixtures/defer_arm.mpl", .want = "9192384875761\n" },
        // DEFER.md example 7: storage passed to a call that may hand it back is owned only
        // if the result reaches it, decided at run time in both stages. 21345768321945.
        .{ .src = "stage1/fixtures/defer_call.mpl", .want = "21345768321945\n" },
        // DEFER.md example 12: a file's top level is the program's scope, so its deferrals
        // run after `main`'s answer is printed, newest first — the entry's, then its module's.
        .{ .src = "stage1/fixtures/top_defer.mpl", .want = "tmp init main 18\nc b a e1 u2 u1\n" },
        // §4.14: a module initialises at its first `$import`, in source order, not before
        // its importer's first item; a nested `$import` likewise, and a second one not at all.
        .{ .src = "stage1/fixtures/import_order.mpl", .want = "e1 m1 i m2 e2 5\nde2 dm di de1 " },
        .{ .src = "stage1/fixtures/import_spell.mpl", .want = "i 5\n" },
        // A deferred prop read is a thunk lifted into the entry file's output, assigned
        // first; read as a value it used to be a zero pair and a crash. 2.
        .{ .src = "stage1/fixtures/init_lifted.mpl", .want = "2\n" },
        // §5.4 through a union of references, and a union of values whose shared prefix is
        // not the C union's: a switch on the discriminator, each member read where it has
        // the field. 134567892312.
        .{ .src = "stage1/fixtures/proj_ref.mpl", .want = "134567892312\n" },
        // §3.3: a block's trailing effects run after its slots. 123.
        .{ .src = "stage1/fixtures/trail.mpl", .want = "123\n" },
        // DEFER.md: a root resource made by `open`, with a deferral the root's `defer_at`
        // holds, freed by `close` — a function freeing its parameter — and through a
        // wrapper. 2431. Compiled only: stage 0 has no allocators.
        .{ .src = "stage1/fixtures/open_close.mpl", .want = "2431\n", .stage0 = false },
        // §4.7: a pattern is any expression — a projection onto a module's member, in a
        // `$match` and a `$try`, which lowering typed ⊥. 321. Stage 0 keeps patterns to
        // BOOTSTRAP §1.3's syntactic three.
        .{ .src = "stage1/fixtures/pattern_proj.mpl", .want = "321\n", .stage0 = false },
        // A block pattern that requires a field, which lowering used to read as `{}`.
        .{ .src = "stage1/fixtures/pattern_fields.mpl", .want = "7145\n", .stage0 = false },
        // §2.3's tops as §4.7 patterns: `$case ()` covers anything, `$case {}` every block
        // member, a parameter defaulted to `()` takes any argument, and `$if c 5 ()` keeps
        // its `Int`. 654321.
        .{ .src = "stage1/fixtures/top.mpl", .want = "654321\n" },
        // §5.1's group rule: a prefix, depth inside it, a group as its first element, a
        // join of two lengths, a group answered at a shorter type. 35729. Compiled only:
        // stage 0 coerces nothing, so a group passed as its first element stays a group.
        .{ .src = "stage1/fixtures/group_prefix.mpl", .want = "35729\n", .stage0 = false },
        // §2.1's float literals with an exponent, through arithmetic. 163. Compiled only:
        // stage 0 has no float arithmetic.
        .{ .src = "stage1/fixtures/float_exp.mpl", .want = "163\n", .stage0 = false },
        // §3.6: a value enters a union as its most specific member, whatever the union's
        // order; first fit by position put it in the shorter one. 121 (221 before).
        .{ .src = "stage1/fixtures/inject.mpl", .want = "121\n" },
        // §7.4 on a function value: a coercion whose C signatures differ goes through a
        // shim, for a `()` or prefix result, a union member, a parameter the other way, a
        // callback's callback, a join, a cell and a tail call. The old backend crashed.
        .{ .src = "stage1/fixtures/fn_coerce.mpl", .want = "1243586789\n" },
        // The same through a trait object: a member answering a subtype of the trait's, or
        // taking a supertype, gets an adapter as its table entry. The old backend crashed.
        .{ .src = "stage1/fixtures/trait_coerce.mpl", .want = "7345869\n" },
        // One trait object used as another whose table is laid out differently: the target's
        // table is built from the source's, by member name. 2334 (4444 before).
        .{ .src = "stage1/fixtures/trait_retable.mpl", .want = "2334\n" },
        // ...and one whose member has another signature: the object is wrapped, its table
        // thunks over the original's entries. 534168 (refused before).
        .{ .src = "stage1/fixtures/trait_wrap.mpl", .want = "534168\n" },
        // The same with the resource in a library: `M.close` frees its parameter and
        // `M.open`'s result is root storage, facts inference hands lowering for a module
        // member (`member_facts`). 52431.
        .{ .src = "stage1/fixtures/open_mod.mpl", .want = "52431\n", .stage0 = false },
        // §4.9's application, and the `$specialize` of a `$func` body: inferred from an
        // argument, from a function argument's parameter and result, from a module's
        // template, and a template applying itself in tail position. Stage 0 refuses
        // application (BOOTSTRAP.md §1.1). 2000251.
        .{ .src = "stage1/fixtures/apply.mpl", .want = "2000251\n", .stage0 = false },
        // An `$overload` of templates (STDLIB.md, P7): `$specialize` by bounds — `Int`, a
        // trait, unbounded, nested with two generics — and `$call` by application, after a
        // function candidate and past one it cannot infer, per instance inside a template
        // body and across a module. Stage 0 has no types to check a bound against.
        // 12341381821107105.
        .{ .src = "stage1/fixtures/overload_tmpl.mpl", .want = "12341381821107105\n", .stage0 = false },
        // ...and a choice inside an instance whose argument inference closes into a `μ` only
        // through a prop's type, which lowering keyed differently until `T.show_key`. 210.
        .{ .src = "stage1/fixtures/overload_tmpl_mu.mpl", .want = "210\n", .stage0 = false },
        // §4.12's `$impl` over a union: methods on a result type that `$match` and `$try` see as
        // the union (STDLIB.md P15).
        .{ .src = "stage1/fixtures/with_union.mpl", .want = "91147\n" },
        // §4.12: a trait naming the `$decl` in progress, F-bounded, checked with the `$impl`'s
        // own type in the placeholder's place.
        .{ .src = "stage1/fixtures/impl_fbound.mpl", .want = "1111\n" },
        // §8's examples are type-only: a template's generic as `size_of`'s example does not
        // run its argument again, nor call this file's function from the template's output.
        .{ .src = "stage1/fixtures/example.mpl", .want = "1016\n", .stage0 = false },
        // §4.12a's `$override`, on a value and on a template (STDLIB.md, P8). Stage 0 leaves
        // it out of the bootstrap subset.
        .{ .src = "stage1/fixtures/override.mpl", .want = "4 33 30 4 4 2 7 1400 1010 101 101\n", .stage0 = false },
        // §4.12a twice: an `$override` of a template an `$override` made, each override's
        // names resolving where it is written. 31410. Compiled only, as `override.mpl` is.
        .{ .src = "stage1/fixtures/override2.mpl", .want = "31410\n", .stage0 = false },
        // §6's trait objects: coercion at a call and at `$set`, `$traitsof` of a name, of
        // `$mut` storage and of an expression, `$impl` over an `Int`, and `$match` on an
        // object. 87.
        .{ .src = "stage1/fixtures/traits.mpl", .want = "87\n" },
        // ...and across a module boundary, the table in the shared header. 49.
        .{ .src = "stage1/fixtures/traits_split.mpl", .want = "49\n" },
        // §6: a scalar trait member (§9's `$prop name ""`), read through the object. 47.
        .{ .src = "stage1/fixtures/tscalar.mpl", .want = "47\n" },
        // §4.10: a read-only receiver is the target's storage, not a copy, so an object
        // made over it in a member outlives the call — through a shim and by projection. 33.
        .{ .src = "stage1/fixtures/recv_ref.mpl", .want = "33\n" },
        // TRAITS.md: a trait is its props as written — a member taking its block's own type
        // is callable through an object, and "any implementation" is `$traitsof`. 221.
        .{ .src = "stage1/fixtures/trait_written.mpl", .want = "221\n" },
        // TRAITS.md, design point 7: a trait naming itself, by its block's name and through
        // a specialisation of its template, tied by §5.5. 116.
        .{ .src = "stage1/fixtures/self_trait.mpl", .want = "116\n" },
        .{ .src = "stage1/fixtures/self_trait_adapt.mpl", .want = "501\n" },
        // §4.9's bounds in TRAITS.md's syntax — an F-bound, a trait bound, and a plain generic
        // beside a bounded one — checked at specialisation. 55.
        .{ .src = "stage1/fixtures/bounds.mpl", .want = "55\n" },
        // P10: a `$func` a block binds may name itself — a loop, a doubly recursive call,
        // and a helper allocating from a local arena it captures. 2000736.
        .{ .src = "stage1/fixtures/local_rec.mpl", .want = "2000736\n", .stage0 = false },
        .{ .src = "stage1/fixtures/local_rec0.mpl", .want = "2000610\n" },
        // §4.8's `$overload`: first fit, a nested overload, an overload argument, and
        // `x.i`. 362.
        .{ .src = "stage1/fixtures/overload.mpl", .want = "362\n" },
        // §3.1's `Float` with §8's overloads on it: printed through `to_str`, which
        // round-trips, and an exact `mod`. Stage 0 leaves `Float` out (BOOTSTRAP §1.2).
        .{ .src = "stage1/fixtures/float.mpl", .stage0 = false,
           .want = "0.30000000000000004 0.25 -1.5 2.0 7.0 6.0 0.75 9.999999999999999e+29 1.0 inf nan 126\n" },
        // §8's wrapping, saturating and bitwise intrinsics at the edges of the range, each
        // also passed as a value. Stage 0 used to remember the builtin a parameter held at
        // its first call, which this is the first fixture to notice.
        // BOOTSTRAP §2's `run`: exit status, signal and `none`, compared with stage 0.
        .{ .src = "stage1/fixtures/run.mpl", .want = "37710\n" },
        // §5.3a's borrowing (STORAGE.md §R): places handed back from a parameter, a
        // capture and the top level, and tail calls passing a borrowed place. 501542.
        .{ .src = "stage1/fixtures/borrow.mpl", .want = "501592\n" },
        // §7.6's frame storage as C locals: a 2,000,000-iteration loop reusing one, a cell
        // made in an `$if` arm and used after it, a group's, and top-level static storage.
        .{ .src = "stage1/fixtures/frame.mpl", .want = "2000001002635\n" },
        // §7.6's allocators: a morphl arena `$alloc` draws from by lexical scope, reset
        // and reused; and A4's advised rewrite, freeing through the root allocator. Both
        // reach §8's raw memory, which stage 0 leaves out of the subset.
        .{ .src = "stage1/fixtures/arena.mpl", .want = "50511058200320\n", .stage0 = false },
        .{ .src = "stage1/fixtures/alloc_free.mpl", .want = "1\n", .stage0 = false },
        // The prelude's `list.rev_free` and `free`, the compiler's first freeing (BOOTSTRAP
        // §0.3): a million cells given back, under the cap below. Stage 0 has no raw memory.
        .{ .src = "stage1/fixtures/list_rev_free.mpl", .want = "2000100\n", .stage0 = false },
        // An alias of a marker-typed intrinsic is the intrinsic, a module's included.
        .{ .src = "stage1/fixtures/ffi_alias.mpl", .want = "185\n", .stage0 = false },
        // §4.16 with a C prototype in the symbol: libc bound directly, an `int` result
        // sign-extended, a pointer result as an address, and one used as a value.
        .{ .src = "stage1/fixtures/libc.mpl", .want = "hello\n205132\n", .stage0 = false },
        // §8's FFI addresses against a C host: bytes, elements, storage C writes
        // through, and memory C owns read and written through `unbox`.
        .{ .src = "stage1/fixtures/ffi.mpl", .want = "11117493\n",
           .host = "stage1/fixtures/ffi_host.c" },
        .{ .src = "stage1/fixtures/bits.mpl", .want = "-9223372036854775808 9223372036854775807 9223372036854775805 9223372036854775807 -9223372036854775808 -9223372036854775808 9223372036854775807 42 8 14 6 -9223372036854775808 -9223372036854775808 -4611686018427387904 -4 -1 1 -9223372036854775807 9223372036854775807 6 10 68\n" },
    }) |fixture| {
        // Every fixture twice: once straight, once with §9.2's pass in the
        // middle. The answer has to be the same both ways — that is the whole
        // claim, from either side. "The compiler never assumes a pass ran", so
        // `emit_c` must be right on unoptimised input; a pass may not change
        // what the program means, so `opt_c` must agree with it.
        for ([_][]const u8{ "stage1/emit_c.mpl", "stage1/opt_c.mpl" }) |driver| {
            const emit_run = std.Build.Step.Run.create(b, b.fmt("{s} {s}", .{ driver, fixture.src }));
            emit_run.addFileArg(if (std.mem.eql(u8, driver, "stage1/emit_c.mpl")) drv_emit_c else drv_opt_c);
            emit_run.addArg(fixture.src);
            emit_run.setCwd(b.path("."));
            // Same reason as above: the compiler is stage-1 source read at run
            // time, so a cached run would compile the previous compiler.
            emit_run.has_side_effects = true;
            const c_file = emit_run.captureStdOut(.{ .basename = "out.c" });

            // A compiler legitimately emits a static function nothing calls;
            // the rest of -Werror is worth keeping.
            const cc = b.addSystemCommand(&.{ "cc", "-O0", "-Wall", "-Wno-unused-function", "-Werror", "-o" });
            const bin = cc.addOutputFileArg("fixture");
            cc.addFileArg(c_file);
            if (fixture.host) |h| cc.addFileArg(b.path(h));

            const run_bin = std.Build.Step.Run.create(b, "run the emitted binary");
            run_bin.addFileArg(bin);
            run_bin.expectStdOutEqual(fixture.want);
            emit_step.dependOn(&run_bin.step);
            test_step.dependOn(&run_bin.step);

            if (std.mem.eql(u8, driver, "stage1/emit_c.mpl")) {
                // The strongest check in the project, and cheap enough to make routine
                // over every fixture: two compilations of stage-1 source — this one the
                // current `stage1/` (`emit_c.mpl`, compiled), and `mplc`, compiled from the
                // committed C — must agree on every byte. A difference is the committed
                // backend lagging `stage1/`: regenerate it. (Stage 0 interpreted this side
                // until BOOTSTRAP §0.2 retired it from the compiler's source.) A fixture
                // emits no diagnostics (`emit_c.mpl` would print them ahead of the C),
                // which is also what lets `cc` compile `c_file` above. (`test-stage2`)
                const by_mplc = std.Build.Step.Run.create(b, "mplc emits the fixture");
                by_mplc.addFileArg(mplc_bin);
                by_mplc.addArg(fixture.src);
                by_mplc.setCwd(b.path("."));
                by_mplc.has_side_effects = true;
                const agree = b.addSystemCommand(&.{"cmp"});
                agree.addFileArg(by_mplc.captureStdOut(.{ .basename = "by_mplc.c" }));
                agree.addFileArg(c_file);
                s2_step.dependOn(&agree.step);
                test_step.dependOn(&agree.step);

                const acc = b.addSystemCommand(&.{
                    "cc", "-O0", "-g", "-Wall", "-Wno-unused-function", "-Werror",
                    "-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-o",
                });
                const abin = acc.addOutputFileArg("fixture_asan");
                acc.addFileArg(c_file);
                if (fixture.host) |h| acc.addFileArg(b.path(h));
                const arun = std.Build.Step.Run.create(b, "run the emitted binary under ASan");
                arun.addFileArg(abin);
                // Leaks are expected: `$alloc` is never released until §7.6's allocators.
                arun.setEnvironmentVariable("ASAN_OPTIONS", "detect_leaks=0:detect_stack_use_after_return=1");
                arun.setEnvironmentVariable("UBSAN_OPTIONS", "halt_on_error=1:print_stacktrace=1");
                arun.expectStdOutEqual(fixture.want);
                arun.expectStdErrEqual("");
                asan_step.dependOn(&arun.step);
                test_step.dependOn(&arun.step);

                // §7.6's point, measured: `frame.mpl`'s 2,000,000 cells fit in one local and
                // `alloc_free.mpl`'s and `list_rev_free.mpl`'s million are each released, so
                // all three run in a cap that the cells they make, unreleased, could not meet.
                if (std.mem.eql(u8, fixture.src, "stage1/fixtures/frame.mpl") or
                    std.mem.eql(u8, fixture.src, "stage1/fixtures/alloc_free.mpl") or
                    std.mem.eql(u8, fixture.src, "stage1/fixtures/list_rev_free.mpl"))
                {
                    const capped = b.addSystemCommand(&.{ "sh", "-c", "ulimit -v 20000; exec \"$0\"" });
                    capped.addFileArg(bin);
                    capped.expectStdOutEqual(fixture.want);
                    emit_step.dependOn(&capped.step);
                    test_step.dependOn(&capped.step);
                }
            }
        }

        // ...and once more under stage 0, which must give the same answer. The two are
        // independent implementations of one language, so agreeing on what a program
        // *means* is the strongest check either has; `--main` makes stage 0 call the
        // file's `main` and print it as the emitted `main` does. A fixture with a C host
        // needs `$extern`, which stage 0 leaves out of the subset (BOOTSTRAP.md §1.2).
        if (fixture.host == null and fixture.stage0) {
            const run0 = b.addRunArtifact(runner);
            run0.addArgs(&.{ "--run", "--main", fixture.src });
            run0.setCwd(b.path("."));
            run0.has_side_effects = true;
            run0.expectStdOutEqual(fixture.want);
            run0_step.dependOn(&run0.step);
            test_step.dependOn(&run0.step);
        }
    }
    // ------------------------------------------------- programs that must panic
    //
    // §3.1 makes `Int` overflow panic and §8 makes division by zero panic, so the
    // compiled program must abort with stage 0's message — and stage 0 must refuse
    // with the same one. Every other fixture checks an answer, which a program that
    // aborts cannot give, and the compiled C used to wrap silently instead.
    // `overflow.mpl` takes the case as its argument, so it is compiled once.
    const panic_step = b.step("test-panic", "Check Int overflow and division by zero panic in both stages");
    {
        const src = "stage1/fixtures/overflow.mpl";
        const emit_run = std.Build.Step.Run.create(b, "emit_c");
        emit_run.addFileArg(drv_emit_c);
        emit_run.addArg(src);
        emit_run.setCwd(b.path("."));
        emit_run.has_side_effects = true;
        const c_file = emit_run.captureStdOut(.{ .basename = "out.c" });
        const cc = b.addSystemCommand(&.{ "cc", "-O0", "-Wall", "-Wno-unused-function", "-Werror", "-o" });
        const bin = cc.addOutputFileArg("overflow");
        cc.addFileArg(c_file);
        for ([_]struct { case: []const u8, msg: []const u8 }{
            .{ .case = "add", .msg = "panic: Int overflow in add" },
            .{ .case = "sub", .msg = "panic: Int overflow in sub" },
            .{ .case = "mul", .msg = "panic: Int overflow in mul" },
            .{ .case = "div0", .msg = "panic: division by zero" },
            .{ .case = "divm", .msg = "panic: Int overflow in div" },
            .{ .case = "mod0", .msg = "panic: division by zero in mod" },
            .{ .case = "neg", .msg = "panic: Int overflow in neg" },
            .{ .case = "alias", .msg = "panic: Int overflow in sub" },
            .{ .case = "value", .msg = "panic: Int overflow in add" },
            .{ .case = "shl", .msg = "panic: shift count 64 out of range in shl" },
            .{ .case = "shr", .msg = "panic: shift count -1 out of range in shr" },
        }) |c| {
            const run_bin = std.Build.Step.Run.create(b, "run the overflow fixture");
            run_bin.addFileArg(bin);
            run_bin.addArg(c.case);
            run_bin.has_side_effects = true;
            run_bin.addCheck(.{ .expect_stderr_match = c.msg });
            run_bin.addCheck(.{ .expect_term = .{ .signal = .ABRT } });
            panic_step.dependOn(&run_bin.step);
            test_step.dependOn(&run_bin.step);

            const run0 = b.addRunArtifact(runner);
            run0.addArgs(&.{ "--run", "--main", src, c.case });
            run0.setCwd(b.path("."));
            run0.has_side_effects = true;
            run0.addCheck(.{ .expect_stderr_match = c.msg });
            run0.expectExitCode(1);
            panic_step.dependOn(&run0.step);
            test_step.dependOn(&run0.step);
        }
        // What was printed before a `panic` survives it (§7.8): stdout here is a pipe,
        // which C buffers and `abort` drops, so the runtime flushes first.
        {
            const psrc = "stage1/fixtures/panic_out.mpl";
            const pemit = std.Build.Step.Run.create(b, "emit_c");
            pemit.addFileArg(drv_emit_c);
            pemit.addArg(psrc);
            pemit.setCwd(b.path("."));
            pemit.has_side_effects = true;
            const pc = pemit.captureStdOut(.{ .basename = "out.c" });
            const pcc = b.addSystemCommand(&.{ "cc", "-O0", "-Wall", "-Wno-unused-function", "-Wno-unused-but-set-variable", "-Werror", "-o" });
            const pbin = pcc.addOutputFileArg("panic_out");
            pcc.addFileArg(pc);
            const prun = std.Build.Step.Run.create(b, "run panic_out");
            prun.addFileArg(pbin);
            prun.has_side_effects = true;
            prun.addCheck(.{ .expect_stdout_exact = "before\n" });
            prun.addCheck(.{ .expect_stderr_match = "boom" });
            prun.addCheck(.{ .expect_term = .{ .signal = .ABRT } });
            panic_step.dependOn(&prun.step);
            test_step.dependOn(&prun.step);
            const prun0 = b.addRunArtifact(runner);
            prun0.addArgs(&.{ "--run", "--main", psrc });
            prun0.setCwd(b.path("."));
            prun0.has_side_effects = true;
            prun0.addCheck(.{ .expect_stdout_exact = "before\n" });
            prun0.addCheck(.{ .expect_stderr_match = "boom" });
            prun0.expectExitCode(1);
            panic_step.dependOn(&prun0.step);
            test_step.dependOn(&prun0.step);
        }
        // BOOTSTRAP §2's `exit`: the status is the code, the output before it is flushed and
        // no deferral runs, compiled and under stage 0; a code outside 0..255 panics in both.
        {
            const xsrc = "stage1/fixtures/exit.mpl";
            const xemit = std.Build.Step.Run.create(b, "emit_c");
            xemit.addFileArg(drv_emit_c);
            xemit.addArg(xsrc);
            xemit.setCwd(b.path("."));
            xemit.has_side_effects = true;
            const xc = xemit.captureStdOut(.{ .basename = "out.c" });
            const xcc = b.addSystemCommand(&.{ "cc", "-O0", "-Wall", "-Wno-unused-function", "-Wno-unused-but-set-variable", "-Werror", "-o" });
            const xbin = xcc.addOutputFileArg("exit");
            xcc.addFileArg(xc);
            for ([_][]const []const u8{ &.{}, &.{"big"} }) |xa| {
                const big = xa.len > 0;
                const xrun = std.Build.Step.Run.create(b, "run exit");
                xrun.addFileArg(xbin);
                xrun.addArgs(xa);
                xrun.has_side_effects = true;
                if (big) {
                    xrun.addCheck(.{ .expect_stderr_match = "panic: exit: 300 is outside 0..255" });
                    xrun.addCheck(.{ .expect_term = .{ .signal = .ABRT } });
                } else {
                    xrun.addCheck(.{ .expect_stdout_exact = "before\n" });
                    xrun.addCheck(.{ .expect_term = .{ .exited = 3 } });
                }
                panic_step.dependOn(&xrun.step);
                test_step.dependOn(&xrun.step);
                const xrun0 = b.addRunArtifact(runner);
                xrun0.addArgs(&.{ "--run", "--main", xsrc });
                xrun0.addArgs(xa);
                xrun0.setCwd(b.path("."));
                xrun0.has_side_effects = true;
                if (big) {
                    xrun0.addCheck(.{ .expect_stderr_match = "panic: exit: 300 is outside 0..255" });
                    xrun0.expectExitCode(1);
                } else {
                    xrun0.addCheck(.{ .expect_stdout_exact = "before\n" });
                    xrun0.expectExitCode(3);
                }
                panic_step.dependOn(&xrun0.step);
                test_step.dependOn(&xrun0.step);
            }
        }
        // §8's `$primitives.to_u8` outside 0..255, compiled only: stage 0 has no byte type.
        {
            const bsrc = "stage1/fixtures/byte_range.mpl";
            const bemit = std.Build.Step.Run.create(b, "emit_c");
            bemit.addFileArg(drv_emit_c);
            bemit.addArg(bsrc);
            bemit.setCwd(b.path("."));
            bemit.has_side_effects = true;
            const bc = bemit.captureStdOut(.{ .basename = "out.c" });
            const bcc = b.addSystemCommand(&.{ "cc", "-O0", "-Wall", "-Wno-unused-function", "-Wno-unused-but-set-variable", "-Werror", "-o" });
            const bbin = bcc.addOutputFileArg("byte_range");
            bcc.addFileArg(bc);
            const brun = std.Build.Step.Run.create(b, "run byte_range");
            brun.addFileArg(bbin);
            brun.has_side_effects = true;
            brun.addCheck(.{ .expect_stderr_match = "panic: to_u8: 256 is outside 0..255" });
            brun.addCheck(.{ .expect_term = .{ .signal = .ABRT } });
            panic_step.dependOn(&brun.step);
            test_step.dependOn(&brun.step);
        }
        // ...and `mod` by -1 at the bottom of the range is 0, not C's undefined `%`.
        const ok = std.Build.Step.Run.create(b, "run the overflow fixture");
        ok.addFileArg(bin);
        ok.addArg("ok");
        ok.has_side_effects = true;
        ok.expectStdOutEqual("0\n");
        panic_step.dependOn(&ok.step);
        test_step.dependOn(&ok.step);
    }

    // ------------------------------------------------- programs that must fail
    //
    // Every other fixture is a program that must *work*; these must be refused,
    // by both implementations. Stage 1 must report each listed diagnostic, line
    // and column included, and exactly that many; stage 0 must refuse to run the
    // program. Both halves matter, for the reason `fwd_uninit.mpl` exists: a
    // program stage 0 refuses and the checker accepts is one the compiled backend
    // gives a meaning stage 0 never would.
    const reject_step = b.step("test-reject", "Check that programs which must fail are refused by both stages");
    // `stage0 = null` is for a rule stage 0 does not check: BOOTSTRAP §1.3 gives it no
    // static checking, so a program only the checker refuses still runs there. That
    // direction is safe — the compiler is stricter, never more permissive.
    // `driver` is what stage 1 runs: `typecheck.mpl` stops after inference, so a refusal
    // only lowering makes needs `lower_dump.mpl`, which counts `check errors:`.
    // `args` follow the file, for a case that reaches `std/` through a root (`-L .`).
    for ([_]struct { src: []const u8, stage1: []const []const u8, count: []const u8, stage0: ?[]const u8, driver: []const u8 = "stage1/typecheck.mpl", args: []const []const u8 = &.{} }{
        // §2.2 and §8: `$primitives` alone, and a name that is not one of its members.
        .{
            .src = "stage1/fixtures/primitives_bad.mpl",
            .stage1 = &.{
                "primitives_bad.mpl:3:9: $primitives is only the target of a projection, as in $primitives.concat (§8)",
                "primitives_bad.mpl:4:9: 'add' is not one of $primitives' members (§8)",
            },
            .count = "errors: 2\n",
            .stage0 = "$primitives is only the target of a projection",
        },
        // TEXT.md step 7: `array` is `$primitives`', and the two new members take an example.
        .{
            .src = "stage1/fixtures/array_root.mpl",
            .stage1 = &.{
                "array_root.mpl:3:15: unknown name 'array'",
                "array_root.mpl:4:9: size_of takes one argument, an example",
                "array_root.mpl:5:9: array_view takes three arguments, an address, a length and an example",
            },
            .count = "errors: 3\n",
            .stage0 = "unknown name 'array'",
        },
        // §8's `$array`: a later item not a subtype of the first is refused as its store is,
        // at the item; an empty one has no first item. Stage 0 checks no types, so only the
        // empty one stops it.
        .{
            .src = "stage1/fixtures/array_bad.mpl",
            .stage1 = &.{
                "array_bad.mpl:3:24: cannot write Str into storage of Int",
                "array_bad.mpl:4:13: $array () has no first item to type its elements with",
            },
            .count = "errors: 2\n",
            .stage0 = "$array () has no first item",
        },
        // §8: `args ()` is read-only (`const [Str]`); stage 0 has no qualifiers to check.
        .{
            .src = "stage1/fixtures/args_const.mpl",
            .stage1 = &.{
                "args_const.mpl:5:28: $set through a read-only reference",
                "args_const.mpl:7:22: argument 1 is []const Str, expected []Str",
            },
            .count = "errors: 2\n",
            .stage0 = null,
        },
        // Two files `Pa.mod_name` names alike would share their symbols and identities, so
        // lowering refuses the second. Stage 0 names nothing and runs it.
        .{
            .src = "stage1/fixtures/name_clash.mpl",
            .stage1 = &.{
                "name_clash.mpl:5:9: 'stage1/fixtures/sn_a_util.mpl' and 'stage1/fixtures/sn_a/util.mpl' are both named 'sn_a_util'",
            },
            .count = "check errors: 1\n",
            .stage0 = null,
            .driver = "stage1/lower_dump.mpl",
        },
        // A specialisation's errors survive its file's retype for §5.3a's hints: the second
        // typing drops the memo entries the first made, so it types the body again.
        .{
            .src = "stage1/fixtures/spec_retype.mpl",
            .stage1 = &.{
                "spec_retype.mpl:8:51: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
        // A typing whose diagnostics are dropped leaves no specialisation in §4.9's memo
        // (`memo_back`), or the typing after it hits the entry and reports nothing: six such
        // typings, each reaching a template with an error first. All six compiled.
        .{
            .src = "stage1/fixtures/quiet_memo.mpl",
            .stage1 = &.{
                "quiet_memo.mpl:6:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
                "quiet_memo.mpl:7:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
                "quiet_memo.mpl:8:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
                "quiet_memo.mpl:9:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
                "quiet_memo.mpl:10:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
                "quiet_memo.mpl:11:34: no candidate of O<[Int,Int]->Int,[Float,Float]->Float> accepts these arguments",
            },
            .count = "errors: 6\n",
            .stage0 = null,
        },
        // A module first reached by a `$prop` member's `$import` is loaded in the quiet pass
        // over the block's props and never again, so it is typed aloud (`load_module`): its
        // type error, and a module that cannot be read, were lost. Stage 0 checks no types
        // and reaches the imports only when the members run.
        .{
            .src = "stage1/fixtures/prop_import.mpl",
            .stage1 = &.{
                "prop_import_util.mpl:3:9: no candidate of O<",
                "prop_import.mpl:7:27: cannot read the file for $import \"./prop_import_none\"",
                "prop_import.mpl:7:27: cannot project '.f' from !",
            },
            .count = "errors: 3\n",
            .stage0 = null,
        },
        // §4.9: a template whose instances share one value cannot read a generic's value,
        // which is one site's argument; a type use and a template argument are fine. Stage 0
        // binds the argument once per `$specialize` and runs it. Inference refuses it
        // (`gen_read`), which is what the language server runs.
        .{
            .src = "stage1/fixtures/gen_value.mpl",
            .stage1 = &.{
                "gen_value.mpl:11:22: 'T' is a generic of a template whose instances share one value",
                "gen_value.mpl:14:42: 'T' is a generic of a template whose instances share one value",
            },
            .count = "errors: 2\n",
            .stage0 = null,
        },
        // A trait member's prototype (`$prop get $func () T`) is lowered only once something
        // reaches it, so inference keeps the read by the prop's identity and reports it where a
        // projection reaches the member (`gp_say`): once, though reached twice.
        .{
            .src = "stage1/fixtures/gen_value_proto.mpl",
            .stage1 = &.{
                "gen_value_proto.mpl:9:22: 'T' is a generic of a template whose instances share one value",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
        // DERIVE.md: a field `equal` has no candidate for, a union and a function, is refused
        // at that field; stage 0 refuses `$derive` itself where it is evaluated.
        .{
            .src = "stage1/fixtures/derive_bad.mpl",
            .stage1 = &.{
                "derive_bad.mpl:7:5: no candidate of O<",
                "derive_bad.mpl:8:5: no candidate of O<",
            },
            .count = "errors: 2\n",
            .stage0 = "$derive is outside the bootstrap subset",
            .args = &.{ "-L", "." },
        },
        // ...and so is a derived `eq` in a block that reads §8's, which it would shadow.
        .{
            .src = "stage1/fixtures/derive_shadow.mpl",
            .stage1 = &.{
                "derive_shadow.mpl:7:5: $derive (eq) would shadow §8's 'eq' in a block that reads it",
            },
            .count = "errors: 1\n",
            .stage0 = "$derive is outside the bootstrap subset",
        },
        // ...and a union `$derive` cannot follow through this file's syntax: one imported,
        // whose members the parser cannot see (DERIVE.md's addendum, U1).
        .{
            .src = "stage1/fixtures/derive_union.mpl",
            .stage1 = &.{
                "derive_union.mpl:6:19: $derive in an $impl needs its base to be a name this file follows to a $union",
            },
            .count = "errors: 1\n",
            .stage0 = "$derive is outside the bootstrap subset",
        },
        // `$and`'s second operand is a condition of its own (§2.2), so it must be `Bool`.
        .{
            .src = "stage1/fixtures/short_circuit_int.mpl",
            .stage1 = &.{
                "short_circuit_int.mpl:3:19: $if condition must be Bool, found Int",
            },
            .count = "errors: 1\n",
            .stage0 = "$if condition must be Bool, found Int",
        },
        // A field read from its own name is `μX.X`, which unrolls to itself: projecting
        // through it looped for ever (`T.unroll_struct`), where it must be reported.
        .{
            .src = "stage1/fixtures/self_field.mpl",
            .stage1 = &.{
                "self_field.mpl:3:31: 'a' is initialised from itself",
            },
            .count = "errors: 2\n",
            .stage0 = "'a' is not initialized yet",
        },
        // A module's errors survive its importer's retype for §5.3a's hints (`cx.kept`).
        .{
            .src = "stage1/fixtures/kept_errs.mpl",
            .stage1 = &.{
                "kept_bad.mpl:3:1: 'f' is already bound in this block",
            },
            .count = "errors: 1\n",
            .stage0 = "'f' is already declared in this block",
        },
        .{
            .src = "stage1/fixtures/fwd_uninit.mpl",
            .stage1 = &.{
                "fwd_uninit.mpl:14:1: 'f' is read before the $decl completing its $fwd has run",
                "fwd_uninit.mpl:20:1: 'v' is read before the $decl completing its $fwd has run",
                "fwd_uninit.mpl:23:1: 'v' is read before the $decl completing its $fwd has run",
            },
            .count = "errors: 3\n",
            .stage0 = "is not initialized yet",
        },
        // An overload of templates none of whose candidates fits (STDLIB.md, P7): reported
        // at the use, never at a candidate's failing bound. Matched in pieces, since the
        // overload renders as its templates' identities.
        .{
            .src = "stage1/fixtures/overload_tmpl_none.mpl",
            .stage1 = &.{
                "overload_tmpl_none.mpl:8:16: no candidate of O<",
                "accepts these arguments: none is a template whose bounds hold (§4.8, §4.9)",
                "overload_tmpl_none.mpl:12:13: no candidate of O<",
            },
            .count = "errors: 2\n",
            .stage0 = "$specialize expects a template, found overload",
        },
        // §4.12a: an `$override` only replaces, at a subtype, with props; a template's is
        // written in place and is not overridden again.
        .{
            .src = "stage1/fixtures/override_bad.mpl",
            .stage1 = &.{
                "override_bad.mpl:5:10: 'size' is not a prop of the $override's base",
                "override_bad.mpl:6:10: 'w' is a field of the $override's base",
                "override_bad.mpl:7:10: member 'area' of this $override is []->Str, which is no subtype of the []->Int it replaces",
                "override_bad.mpl:8:10: an $override's override is a block of props only",
                "override_bad.mpl:10:10: 'take' is not a prop of this template's body",
                "override_bad.mpl:12:10: an $override of a template takes its props as a block written in place",
            },
            .count = "errors: 6\n",
            .stage0 = "$override is outside the bootstrap subset",
        },
        // §5.3a's provenance (STORAGE.md): a place this call made may not be returned,
        // stored inside a value, or passed by a tail call.
        .{
            .src = "stage1/fixtures/places.mpl",
            .stage1 = &.{
                "places.mpl:11:12: this function's result holds frame storage made in this call (&Int)",
                "places.mpl:12:12: this function's result holds frame storage made in this call (&mut Int)",
                "places.mpl:13:12: this function's result holds frame storage made in this call (a reference captured by a closure)",
                "places.mpl:18:13: storage cannot hold a place that may end before it: this storage is not one this call made",
                "places.mpl:24:60: this tail call passes $new storage made in this call",
                "places.mpl:32:55: this tail call makes a trait object referring to storage of this call",
                "places.mpl:34:20: storage cannot hold a place that may end before it: this trait object refers to frame storage",
                "places.mpl:42:15: this function's result holds frame storage made in this call",
                "places.mpl:46:15: this function's result holds frame storage made in this call",
            },
            .count = "errors: 9\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/defer_bad.mpl",
            .stage1 = &.{
                "defer_bad.mpl:3:31: $defer is a block item: it belongs directly in a block's items",
            },
            .count = "errors: 1\n",
            .stage0 = "$defer is a block item: it belongs directly in a block's items",
        },
        .{
            .src = "stage1/fixtures/short_value.mpl",
            .stage1 = &.{
                "short_value.mpl:10:39: an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
                "short_value.mpl:11:63: an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
                "short_value.mpl:13:30: an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
                "short_value.mpl:15:33: an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
                "short_value.mpl:16:31: an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
            },
            .count = "errors: 5\n",
            .stage0 = null,
        },
        // A short call to a `$func` prop whose omitted default reads its frame (§3.4).
        .{
            .src = "stage1/fixtures/short_frame.mpl",
            .stage1 = &.{
                "short_frame.mpl:13:13: an omitted argument's default reads 'p', a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument",
                "short_frame.mpl:15:11: an omitted argument's default reads 'p', a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument",
                "short_frame.mpl:16:11: an omitted argument's default reads 'p', a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument",
                "short_frame.mpl:25:11: an omitted argument's default reads 'p', a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument",
            },
            .count = "errors: 4\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/dead_arm.mpl",
            .stage1 = &.{
                "dead_arm.mpl:10:3: this arm's pattern, {tag=s\"conz\",}, is no member of the scrutinee's type, so the arm can never run",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/free_bad.mpl",
            .stage1 = &.{
                "free_bad.mpl:18:13: $free needs allocated storage it may end, found &Int",
                "free_bad.mpl:23:13: $free needs allocated storage it may end, found &^const Int",
                "free_bad.mpl:29:13: the allocator in scope cannot serve $free: its free is [Int]->(), which must take an address and a size",
                "free_bad.mpl:34:13: this storage came from another allocator than the one in scope here",
                "free_bad.mpl:39:33: an $alloc block's deferral runs at $free, after this frame is gone: it may name only the block's fields and globals",
            },
            .count = "errors: 5\n",
            .stage0 = null,
        },
        // DEFER.md step 4's routing, which only lowering used to check: a `$free` of storage
        // whose allocator is unknown or another, and a freeing callee given storage that is
        // not known to be the root's.
        .{
            .src = "stage1/fixtures/free_route.mpl",
            .stage1 = &.{
                "free_route.mpl:14:22: $free needs a name this function bound from an $alloc",
                "free_route.mpl:17:20: $free needs a name this function bound from an $alloc",
                "free_route.mpl:20:47: this storage came from another allocator than the one in scope here",
                "free_route.mpl:25:26: the callee frees this argument through the root allocator, but it came from another",
                "free_route.mpl:28:70: the callee frees this argument, so where it came from must be known here",
                "free_route.mpl:32:26: the callee frees this argument, so where it came from must be known here",
                "free_route.mpl:37:13: $free needs a name this function bound from an $alloc",
            },
            .count = "errors: 7\n",
            .stage0 = null,
        },
        // A local spelled like a top-level name is no global: §4.16 rule 2's callback, a
        // trait object's frame (§5.3a) and an `$alloc` block's deferral ask the scope.
        .{
            .src = "stage1/fixtures/topname_scope.mpl",
            .stage1 = &.{
                "topname_scope.mpl:12:35: a callback passed to C must be capture-free (§4.16 rule 2): c captures helper",
                "topname_scope.mpl:15:10: this function's result holds frame storage made in this call",
                "topname_scope.mpl:21:33: an $alloc block's deferral runs at $free, after this frame is gone",
            },
            .count = "errors: 3\n",
            .stage0 = null,
        },
        // A root-block name and a callback's literal are asked of the scope too: a local `add`
        // is a capture, and a parameter `cb` is no `$decl` of the top-level literal.
        .{
            .src = "stage1/fixtures/capture_scope.mpl",
            .stage1 = &.{
                "capture_scope.mpl:10:35: a callback passed to C must be capture-free (§4.16 rule 2): c captures add",
                "capture_scope.mpl:13:81: a callback passed to C must be capture-free (§4.16 rule 2): cb is not a $decl of a $func literal",
                "capture_scope.mpl:15:15: a $prop's $func may not capture 'add': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
            },
            .count = "errors: 3\n",
            .stage0 = null,
        },
        // Lowering's diagnostics name their own file: a base template's line spliced by an
        // `$override` is mapped back from `Pa.ov_shift` (§4.12a), and a module member's
        // used to be reported against the entry file.
        .{
            .src = "stage1/fixtures/override_diag.mpl",
            .stage1 = &.{
                "override_diag_util.mpl:9:39: $free needs a name this function bound from an $alloc",
                "override_diag_util.mpl:11:38: this template's value specialises itself where it is evaluated",
            },
            .count = "check errors: 2\n",
            .stage0 = "$override is outside the bootstrap subset",
            .driver = "stage1/lower_dump.mpl",
        },
        // Two `$override`s deep: one shift down is the template overridden, two is the base.
        .{
            .src = "stage1/fixtures/override2_diag.mpl",
            .stage1 = &.{
                "override_diag_util.mpl:9:39: $free needs a name this function bound from an $alloc",
                "override2_dmid.mpl:5:39: $free needs a name this function bound from an $alloc",
            },
            .count = "check errors: 3\n",
            .stage0 = "$override is outside the bootstrap subset",
            .driver = "stage1/lower_dump.mpl",
        },
        // §4.10: a `$func` prop may not capture, directly, through a template it names, or as
        // a candidate or member the value evaluates.
        // Which names are runtime is a question stage 0 cannot ask, and it runs the file.
        .{
            .src = "stage1/fixtures/prop_cap.mpl",
            .stage1 = &.{
                "prop_cap.mpl:10:25: a $prop's $func may not capture 'base': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
                "prop_cap.mpl:13:25: a $prop's $func may not capture 'base', read by template 'w': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
                "prop_cap.mpl:26:13: a $prop's $func may not capture 'base': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
                "prop_cap.mpl:27:13: a $prop's $func may not capture 'base': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
            },
            .count = "errors: 4\n",
            .stage0 = null,
        },
        // A top-level name is a global only where it is in scope: another module's, an
        // `$override`'s hidden one, and a top-level block's `$decl` are not.
        // §4.10: an `$overload` member naming its receiver is reached through it, and no
        // candidate's default names it. Stage 0 resolves the name lexically and runs both.
        .{
            .src = "stage1/fixtures/over_recv_bare.mpl",
            .stage1 = &.{
                "over_recv_bare.mpl:6:30: 'scale' names its receiver, so it is reached through it (§4.10)",
            },
            .count = "check errors: 1\n",
            .stage0 = null,
            .driver = "stage1/lower_dump.mpl",
        },
        .{
            .src = "stage1/fixtures/over_recv_default.mpl",
            .stage1 = &.{
                "over_recv_default.mpl:4:23: a parameter default of an $overload's candidate may not name the receiver 'sq' (§4.10)",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/prop_cap_scope.mpl",
            .stage1 = &.{
                "prop_cap_scope.mpl:12:15: a $prop's $func may not capture 'helper': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
                "prop_cap_scope.mpl:13:32: a $prop's $func may not capture 'helper': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
                "prop_cap_scope.mpl:19:13: a $prop's $func may not capture 'y': a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value",
            },
            .count = "errors: 3\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/tmpl_escape.mpl",
            .stage1 = &.{
                "tmpl_escape.mpl:5:13: this function's result holds frame storage made in this call (&block)",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/ctor_bad.mpl",
            .stage1 = &.{
                "ctor_bad.mpl:16:48: this constructor's deferral reads 'k', which ends when the constructor returns",
                "ctor_bad.mpl:18:12: this function chooses between constructions",
                "ctor_bad.mpl:19:12: this function's result holds frame storage made in this call (&block)",
                "ctor_bad.mpl:20:12: this function's result holds frame storage made in this call (&block)",
                "ctor_bad.mpl:21:33: this tail call passes $new storage made in this call",
                "ctor_bad.mpl:27:13: this constructor is called before its type is known",
                "ctor_bad.mpl:28:12: this function's result holds frame storage made in this call (&block)",
                "ctor_bad.mpl:30:12: this function chooses between constructions",
                "ctor_bad.mpl:34:31: argument 1 is [Int]->&^{v:Int,}, expected ctor[Int]->&{v:Int,}",
                "ctor_bad.mpl:35:31: argument 1 is ctor[Int]->&{v:Int,}, expected [Int]->&^{v:Int,}",
                "ctor_bad.mpl:36:12: this function chooses between constructions",
            },
            .count = "errors: 11\n",
            .stage0 = null,
        },
        .{
            .src = "stage1/fixtures/owner_bad.mpl",
            .stage1 = &.{
                "owner_bad.mpl:4:13: 'ret2' holds a place owned by this block, which ends here: an alias may not outlive its owner",
            },
            .count = "errors: 1\n",
            .stage0 = null,
        },
    }) |bad| {
        const s1 = std.Build.Step.Run.create(b, b.fmt("{s} {s}", .{ bad.driver, bad.src }));
        s1.addFileArg(if (std.mem.eql(u8, bad.driver, "stage1/lower_dump.mpl")) drv_lower_dump else drv_typecheck);
        s1.addArg(bad.src);
        s1.addArgs(bad.args);
        s1.setCwd(b.path("."));
        s1.has_side_effects = true;
        for (bad.stage1) |m| s1.expectStdOutMatch(m);
        s1.expectStdOutMatch(bad.count);
        reject_step.dependOn(&s1.step);
        test_step.dependOn(&s1.step);

        if (bad.stage0) |msg| {
            const s0 = b.addRunArtifact(runner);
            s0.addArgs(&.{ "--run", bad.src });
            s0.setCwd(b.path("."));
            s0.has_side_effects = true;
            s0.expectStdErrMatch(msg);
            s0.expectExitCode(1);
            reject_step.dependOn(&s0.step);
            test_step.dependOn(&s0.step);
        }
    }


    // ------------------------------------------------- §9.1's list of outputs
    //
    // `emit` answers one output per module (§9.1), and the point of that is a file
    // per source module that compiles on its own — so this builds a program the way
    // a real build would: write the outputs, compile each *separately*, link them.
    //
    // It is the only step that can find a linkage mistake. `test-emit` concatenates
    // everything into one translation unit, where a symbol that should have been
    // external is indistinguishable from one that is `static`; `verify` cannot see
    // linkage at all. Three bugs were found exactly here, all of them references
    // `mpl_init` makes that no walk over function bodies can see.
    //
    // No `#include` is emitted — §9 makes the build a program, so how a target
    // invokes its C compiler is the build's business — hence `-include mpl.h` below.
    //
    // The expected file list is declared rather than globbed, which also pins the
    // partition: if `emit` stopped giving a module its own output, this fails.
    const split_step = b.step("test-split", "Build a program from one C file per module");
    {
        // The writing driver, compiled: §8's `write_file` is emitted, so a compiled
        // driver can put each output where its `path` says. Under stage 0 it could
        // not — `--run` never calls `main`, which is where a compiled driver's work
        // has to live, or the link fails for want of `main`.
        const ef_emit = std.Build.Step.Run.create(b, "mplc emits the writing driver");
        ef_emit.addFileArg(mplc_bin);
        ef_emit.addArg("stage1/emit_files.mpl");
        ef_emit.setCwd(b.path("."));
        ef_emit.has_side_effects = true;
        const ef_c = ef_emit.captureStdOut(.{ .basename = "emit_files.c" });
        const ef_cc = b.addSystemCommand(&.{ "cc", "-O2", "-w", "-o" });
        const ef_bin = ef_cc.addOutputFileArg("emit_files");
        ef_cc.addFileArg(ef_c);

        for ([_]struct { src: []const u8, want: []const u8, mods: []const []const u8 }{
            // Two modules and a global read across the boundary.
            // `mpl_req.c` is a program's code one module asked of another — a template
            // instance, a block member lowered on projection, a wrapper (INCREMENTAL.md).
            .{ .src = "stage1/fixtures/import.mpl", .want = "57\n", .mods = &.{ "import_util", "mpl_req" } },
            // The prelude's `list.rev_free`, its instance at `Int` asked for by the entry (`mpl_req.c`).
            .{ .src = "stage1/fixtures/list_rev_free.mpl", .want = "2000100\n", .mods = &.{ "prelude", "mpl_req" } },
            // §3.3's effects, which is what per-module initialisers are for: each
            // module runs its own, in §4.10's order, and the answer pins the order.
            // Three outputs, not two: `effect_util` imports the prelude, so that is a
            // module of this program too. Declaring the list rather than globbing is what
            // caught the omission — `prelude.c` was written and never compiled, and the
            // link failed on `mpl_fprelude_4`.
            .{ .src = "stage1/fixtures/effect.mpl", .want = "46\n", .mods = &.{ "prelude", "effect_util" } },
            // A cycle between two module members (§5.5), so each is named from the
            // other's output.
            .{ .src = "stage1/fixtures/mutual_import.mpl", .want = "5\n", .mods = &.{"mutual_util"} },
            // The same cycle, through each other's function in the result: one `μ`, named
            // from both outputs.
            .{ .src = "stage1/fixtures/mu_group.mpl", .want = "2143\n", .mods = &.{"mu_group_util"} },
            // Modules from two directories, imported by `./` and `../` and by a logical name.
            // Named from their paths under the entry's directory (`Pa.mod_name`).
            .{ .src = "stage1/fixtures/rel_import.mpl", .want = "47\n",
               .mods = &.{ "rel_dir_rel_a", "rel_dir_rel_b", "rel_up" } },
            // Two modules with the basename `util`, two names and two outputs.
            .{ .src = "stage1/fixtures/same_name.mpl", .want = "521431\n",
               .mods = &.{ "sn_a_util", "sn_b_util" } },
            // A module's resource registered with the root's `defer_at` in its output and
            // freed from the entry's, through the side table only `main.c` defines.
            .{ .src = "stage1/fixtures/open_mod.mpl", .want = "52431\n", .mods = &.{"open_util"} },
            // A module's record is a static in the importer's output initialised from
            // globals in the module's, so this is the fixture where that has to link.
            .{ .src = "stage1/fixtures/module_value.mpl", .want = "41\n", .mods = &.{ "modval_inner", "modval_util" } },
            // A prop read off a parameter is lowered where it is written and called from
            // the reader's output, so this is where that has to link.
            .{ .src = "stage1/fixtures/prop_param.mpl", .want = "98\n", .mods = &.{ "prelude", "prop_param_util", "mpl_req" } },
            // A wrapper the entry asks for lives in `mpl_req.c` and calls its callee in another.
            .{ .src = "stage1/fixtures/defaults.mpl", .want = "247\n", .mods = &.{ "prelude", "defaults_util", "mpl_req" } },
            // A module's initialiser is its own output's, so source order has to hold there.
            .{ .src = "stage1/fixtures/init_fwd.mpl", .want = "22\n", .mods = &.{"init_fwd_util"} },
            // §6's tables are static in the shared header, and their shims call members
            // defined in the module's own output — so they must be external there.
            .{ .src = "stage1/fixtures/traits_split.mpl", .want = "49\n", .mods = &.{"traits_util"} },
            // DEFER.md example 12: the exit stack is shared state, defined beside `main`, and
            // a module registers on it from its own output.
            .{ .src = "stage1/fixtures/top_defer.mpl", .want = "tmp init main 18\nc b a e1 u2 u1\n",
               .mods = &.{"top_defer_util"} },
            // A constructor's `drop` lives in its module's output and is called from the
            // caller's, so it is exported.
            .{ .src = "stage1/fixtures/ctor.mpl", .want = "t 213654987032111254332112478 5 hits=1e u ",
               .mods = &.{"ctor_util"} },
            .{ .src = "stage1/fixtures/ctor_try.mpl", .want = "75117143131269116 19u ",
               .mods = &.{"ctor_util"} },
            // A member constructor's shim lives in its module's output and is named from the
            // entry's, so it is exported, as the `drop` it answers is.
            .{ .src = "stage1/fixtures/ctor_value.mpl", .want = "wawbkbuaubwawtptoawdawb 12344567068119",
               .mods = &.{"ctor_value_util"} },
            // A module constructor's members are reached from the entry's output through
            // the receiver, as any member is.
            .{ .src = "stage1/fixtures/ctor_recv.mpl", .want = "6652128997744",
               .mods = &.{"ctor_recv_util"} },
            // A module's `$overload` member: its candidates are lifted in the module's output
            // and closed over in the entry's.
            .{ .src = "stage1/fixtures/over_recv_ctor.mpl", .want = "2145\n",
               .mods = &.{"over_recv_util"} },
            .{ .src = "stage1/fixtures/ctor_top.mpl", .want = "e init main 11\na3 a2 b1 c5\n",
               .mods = &.{"ctor_top_util"} },
            .{ .src = "stage1/fixtures/ctor_alias.mpl", .want = "uauaxafagaga 2 31",
               .mods = &.{"ctor_alias_util"} },
            // An `$import` calls its module's initialiser, which another output defines.
            .{ .src = "stage1/fixtures/import_order.mpl", .want = "e1 m1 i m2 e2 5\nde2 dm di de1 ",
               .mods = &.{ "import_order_inner", "import_order_util" } },
            .{ .src = "stage1/fixtures/tscalar.mpl", .want = "47\n", .mods = &.{"tscalar_util"} },
            // A function adapter is `static` in the output that coerces, named after its
            // module, so each output carries its own and the program links either way.
            .{ .src = "stage1/fixtures/fn_coerce.mpl", .want = "1243586789\n", .mods = &.{"fn_coerce_util"} },
            // A trait adapter is static in the shared header and calls a member's shim there,
            // whose member is defined in the module's output.
            .{ .src = "stage1/fixtures/trait_coerce.mpl", .want = "7345869\n", .mods = &.{"trait_coerce_util"} },
            // §4.12a: a template made by `$override` is specialised from the entry, so its
            // instances are in `mpl_req.c` and name the base's module members across outputs.
            .{ .src = "stage1/fixtures/override.mpl", .want = "4 33 30 4 4 2 7 1400 1010 101 101\n",
               .mods = &.{ "override_util", "mpl_req" } },
            // Three levels across two files: the spliced bodies are emitted where each
            // `$override` is, and name the module's members across outputs.
            .{ .src = "stage1/fixtures/override2.mpl", .want = "31410\n", .mods = &.{ "override2_util", "mpl_req" } },
            // A wrapper table is static in the output that coerces, named after its module.
            .{ .src = "stage1/fixtures/trait_wrap.mpl", .want = "534168\n", .mods = &.{"trait_wrap_util"} },
            // An intrinsic named as a value in two outputs, each with its generated wrapper,
            // and a pair made in the module called from the entry's file.
            .{ .src = "stage1/fixtures/prim_value.mpl", .want = "32555871\n", .mods = &.{"prim_value_util"} },
            // One module under two spellings is one output, not two defining its functions.
            .{ .src = "stage1/fixtures/import_spell.mpl", .want = "i 5\n", .mods = &.{ "import_spell_inner", "import_spell_util" } },
        }) |fx| {
            const write = std.Build.Step.Run.create(b, "emit one output per module");
            write.addFileArg(ef_bin);
            write.addArg(fx.src);
            const dir = write.addOutputDirectoryArg("split");
            write.setCwd(b.path("."));
            write.has_side_effects = true;

            const link = b.addSystemCommand(&.{ "cc", "-o" });
            const prog = link.addOutputFileArg("prog");

            // Every module's output, plus the entry file's, each its own translation
            // unit. `-w` because a compiler emits statics nothing calls, and here
            // every file sees the whole header.
            var names = std.ArrayList([]const u8).initCapacity(b.allocator, fx.mods.len + 1) catch @panic("OOM");
            for (fx.mods) |m| names.appendAssumeCapacity(b.fmt("{s}.c", .{m}));
            names.appendAssumeCapacity("main.c");
            for (names.items) |name| {
                const cc = b.addSystemCommand(&.{ "cc", "-O0", "-w", "-include" });
                cc.addFileArg(dir.path(b, "mpl.h"));
                cc.addArgs(&.{ "-c", "-o" });
                const obj = cc.addOutputFileArg(b.fmt("{s}.o", .{name}));
                cc.addFileArg(dir.path(b, name));
                link.addFileArg(obj);
            }

            const run_split = std.Build.Step.Run.create(b, "run the separately built program");
            run_split.addFileArg(prog);
            run_split.expectStdOutEqual(fx.want);
            split_step.dependOn(&run_split.step);
            test_step.dependOn(&run_split.step);
        }
    }

    // ------------------------------------------- a module's output is its own
    //
    // §4.14 makes a projection onto a module the only way to name a function across
    // that edge, so a function's C linkage is decidable from the function alone —
    // which is what makes a module's emitted text a function of its own source, and
    // therefore cacheable per module. This is the check on that claim: two programs
    // importing one module, differing only in which of its members the *entry file*
    // calls, must produce a byte-identical output for it.
    //
    // It replaces a rule that asked whether some other module named a function. That
    // was finer — fewer exports — and being finer was the defect: `stable_b` calling
    // one extra prelude member flipped it from `static` to external and rewrote
    // `prelude.c` from outside prelude. `test-split` cannot see this (it only asks
    // whether the program links) and neither can `test-emit` (it concatenates).
    //
    // Through `emit_one.mpl` compiled from the current `stage1/`, not through `mplc`,
    // because it is `stage1/` that is being checked and a committed binary predates the
    // change by construction.
    const stable_step = b.step("test-stable", "One module, three programs, identical output");
    {
        var outs: [3]std.Build.LazyPath = undefined;
        for ([_][]const u8{ "stable_a", "stable_b", "stable_c" }, 0..) |name, i| {
            const one = std.Build.Step.Run.create(b, b.fmt("emit prelude.c for {s}", .{name}));
            one.addFileArg(drv_emit_one);
            one.addArgs(&.{ b.fmt("stage1/fixtures/{s}.mpl", .{name}), "prelude.c" });
            one.setCwd(b.path("."));
            one.has_side_effects = true;
            outs[i] = one.captureStdOut(.{ .basename = b.fmt("{s}.prelude.c", .{name}) });
        }
        // `stable_b` differs from `stable_a` only in which prelude member the entry
        // file calls, which is the **linkage** property. `stable_c` reaches the prelude
        // *through another module* instead of directly, which is the **naming**
        // property: every counter in lowering is at a different value by the time the
        // prelude is lowered, so this fails for any identity still drawn from one.
        for ([_]usize{ 1, 2 }) |i| {
            const same = b.addSystemCommand(&.{"cmp"});
            same.addFileArg(outs[0]);
            same.addFileArg(outs[i]);
            stable_step.dependOn(&same.step);
            test_step.dependOn(&same.step);
        }
        // The second pair: a module with an `$extern` and a §6a chain, in two programs
        // that differ by an `$extern` and a chain signature of the entry file's own. The
        // module's output used to carry both — every output took every `$extern`, and the
        // pending block was a union over every signature.
        var fouts: [2]std.Build.LazyPath = undefined;
        for ([_][]const u8{ "stable_fa", "stable_fb" }, 0..) |name, i| {
            const one = std.Build.Step.Run.create(b, b.fmt("emit stable_ffi.c for {s}", .{name}));
            one.addFileArg(drv_emit_one);
            one.addArgs(&.{ b.fmt("stage1/fixtures/{s}.mpl", .{name}), "stable_ffi.c" });
            one.setCwd(b.path("."));
            one.has_side_effects = true;
            fouts[i] = one.captureStdOut(.{ .basename = b.fmt("{s}.stable_ffi.c", .{name}) });
        }
        const fsame = b.addSystemCommand(&.{"cmp"});
        fsame.addFileArg(fouts[0]);
        fsame.addFileArg(fouts[1]);
        stable_step.dependOn(&fsame.step);
        test_step.dependOn(&fsame.step);
        // The third pair: a module building a trait object through a table with an
        // adapter, in two programs one of which has a table of its own. The header's
        // tables, adapters and shims used to be one declaration, taken whole.
        var touts: [2]std.Build.LazyPath = undefined;
        for ([_][]const u8{ "stable_ta", "stable_tb" }, 0..) |name, i| {
            const one = std.Build.Step.Run.create(b, b.fmt("emit stable_trait.c for {s}", .{name}));
            one.addFileArg(drv_emit_one);
            one.addArgs(&.{ b.fmt("stage1/fixtures/{s}.mpl", .{name}), "stable_trait.c" });
            one.setCwd(b.path("."));
            one.has_side_effects = true;
            touts[i] = one.captureStdOut(.{ .basename = b.fmt("{s}.stable_trait.c", .{name}) });
        }
        const tsame = b.addSystemCommand(&.{"cmp"});
        tsame.addFileArg(touts[0]);
        tsame.addFileArg(touts[1]);
        stable_step.dependOn(&tsame.step);
        test_step.dependOn(&tsame.step);
        // The fourth pair: a module whose `$import` builds a record of a module with a
        // constructor member, as the program's first record of it and as a later one. A
        // later record held the constructor's own function where the first held its shim.
        var couts: [2]std.Build.LazyPath = undefined;
        for ([_][]const u8{ "stable_ca", "stable_cb" }, 0..) |name, i| {
            const one = std.Build.Step.Run.create(b, b.fmt("emit stable_ctor.c for {s}", .{name}));
            one.addFileArg(drv_emit_one);
            one.addArgs(&.{ b.fmt("stage1/fixtures/{s}.mpl", .{name}), "stable_ctor.c" });
            one.setCwd(b.path("."));
            one.has_side_effects = true;
            couts[i] = one.captureStdOut(.{ .basename = b.fmt("{s}.stable_ctor.c", .{name}) });
        }
        const csame = b.addSystemCommand(&.{"cmp"});
        csame.addFileArg(couts[0]);
        csame.addFileArg(couts[1]);
        stable_step.dependOn(&csame.step);
        test_step.dependOn(&csame.step);
    }

    // ------------------------------------ a compile-time identity is its source
    //
    // §4.10's prop values and §4.9's template ids end up in a module's *interface*,
    // so a per-module cache can only hit if they are a function of the source rather
    // than of what the checker happened to reach first. `ct_id` makes them so; this
    // is the check.
    //
    // **One module, two importing programs.** `ifm.mpl` carries both identities
    // inference mints — a `$func`-valued prop's `cv_opaque` and a `$template`'s id —
    // and both entry files import it; `iface_d.mpl` first imports `ifx.mpl`, which
    // mints some of each. Its serialised interface must come out byte-identical.
    //
    // An earlier version compared a prop declared in *each* of the two fixtures, which
    // cannot work: an identity derives from the file's short name, so two files differ
    // by design. It passed only because `check_source`'s arguments were swapped, which
    // made `cx.file` the shared directory — the guard was an artifact of the same bug
    // it was meant to catch. Against the pre-fix compiler this one reads `listM16 o28`
    // against `listM11 o33`; with the fix the two interfaces are equal.
    //
    // Reading it is possible at all because an `$import`'s field type *is* the
    // module's interface — `iface_dump.mpl` prints that field and nothing else, since
    // the output is compared byte for byte.
    const iface_step = b.step("test-iface", "A compile-time identity is independent of load order");
    {
        var ids: [2]std.Build.LazyPath = undefined;
        for ([_][]const u8{ "iface_c", "iface_d" }, 0..) |name, i| {
            const dump = std.Build.Step.Run.create(b, b.fmt("iface_dump {s}", .{name}));
            dump.addFileArg(drv_iface_dump);
            dump.addArgs(&.{ b.fmt("stage1/fixtures/{s}.mpl", .{name}), "M" });
            dump.setCwd(b.path("."));
            dump.has_side_effects = true;
            ids[i] = dump.captureStdOut(.{ .basename = b.fmt("{s}.id", .{name}) });
        }
        const same = b.addSystemCommand(&.{"cmp"});
        same.addFileArg(ids[0]);
        same.addFileArg(ids[1]);
        iface_step.dependOn(&same.step);
        test_step.dependOn(&same.step);
    }


    // **The guard against `bootstrap/mplc.c` rotting.** The committed C has to be
    // what the compiler it builds emits for its own source. Change `stage1/` and
    // forget to regenerate, and this is what says so — otherwise the committed C
    // silently drifts behind the tree it claims to be.
    {
        const emit = std.Build.Step.Run.create(b, "mplc emits its own source");
        emit.addFileArg(mplc_bin);
        emit.addArg("stage1/mplc.mpl");
        emit.setCwd(b.path("."));
        // stage-1 sources are read at *run* time, so a cached run would compile
        // the previous compiler — the same reason the suites above say this.
        emit.has_side_effects = true;
        const fresh = emit.captureStdOut(.{ .basename = "mplc.c" });
        const same = b.addSystemCommand(&.{"cmp"});
        same.addFileArg(fresh);
        same.addFileArg(b.path("bootstrap/mplc.c"));
        s2_step.dependOn(&same.step);
        test_step.dependOn(&same.step);
    }

    // §9.1's `link`: `mplc <file> -o <exe>` writes the C beside the executable and
    // runs `cc` on it through BOOTSTRAP §2's `run`, so the executable is built by the
    // compiler and not by this file. Four fixtures — one imports a module, one needs
    // its C host, passed as `mplc`'s trailing `cc` arguments, one finds its modules
    // through §4.14's search roots (`-L`, `pre`) — and a program that does not link
    // must make `mplc` fail.
    // The standard library's tests and the language server are the repository's own
    // `build.mpl` (BUILD.md's step 7), run by `mplc build` and `mplc test` from here:
    // `morphl-lsp` from `lsp/morphl_lsp.mpl` with `stage1/` as a root, and a test per
    // `std/*_test.mpl`, compiled-only since the library is outside stage 0's subset (STDLIB.md,
    // P5). The three runs share `.morphl/` — its `project.json`, the build program, `bin/` —
    // so they run in order: the server, then the tests plain, then under ASan with UBSan
    // (`-Dasan`). A test's `main` answers how many checks passed, printed on stdout in the
    // tests' order, and a failing one exits with 1, so a run that stopped early cannot match.
    const std_step = b.step("test-std", "Build and run the standard library's tests");
    const lsp_step = b.step("lsp", "Build the language server, zig-out/bin/morphl-lsp");
    const lsp_test_step = b.step("test-lsp", "Play a recorded LSP session through morphl-lsp");
    const lsp_build = std.Build.Step.Run.create(b, "mplc build morphl-lsp");
    lsp_build.addFileArg(mplc_bin);
    lsp_build.addArgs(&.{ "build", "morphl-lsp" });
    lsp_build.setCwd(b.path("."));
    lsp_build.has_side_effects = true;
    lsp_build.addCheck(.{ .expect_stderr_match = "mplc build: morphl-lsp -> .morphl/bin/morphl-lsp (" });
    lsp_build.addCheck(.{ .expect_term = .{ .exited = 0 } });
    const lsp_bin = b.path(".morphl/bin/morphl-lsp");
    {
        var prev: *std.Build.Step = &lsp_build.step;
        for ([_]bool{ false, true }) |asan| {
            const r = std.Build.Step.Run.create(b, if (asan) "mplc test -Dasan" else "mplc test");
            r.addFileArg(mplc_bin);
            r.addArg("test");
            if (asan) r.addArg("-Dasan");
            r.setCwd(b.path("."));
            // The runtime never frees (BOOTSTRAP §3), so leak reports are noise.
            if (asan) r.setEnvironmentVariable("ASAN_OPTIONS", "detect_leaks=0:detect_stack_use_after_return=1");
            r.has_side_effects = true;
            // build, core, derive, fmt, fs, hashmap, io, json, list, map, mem, os, proc, rand,
            // result, seq, str, vec.
            r.addCheck(.{ .expect_stdout_exact = "7\n17\n18\n37\n18\n17\n31\n20\n29\n22\n13\n22\n21\n15\n10\n40\n49\n32\n" });
            r.addCheck(.{ .expect_stderr_match = "mplc test: 18 passed, 0 failed\n" });
            r.addCheck(.{ .expect_term = .{ .exited = 0 } });
            r.step.dependOn(prev);
            prev = &r.step;
            std_step.dependOn(&r.step);
            test_step.dependOn(&r.step);
        }
        // `mplc test -Dg` (BUILD.md's B9): one test built with `#line` and `-g`, which must
        // still pass, and whose C must name its module's own lines.
        const g = std.Build.Step.Run.create(b, "mplc test -Dg tests/std/rand_test");
        g.addFileArg(mplc_bin);
        g.addArgs(&.{ "test", "-Dg", "tests/std/rand_test" });
        g.setCwd(b.path("."));
        g.has_side_effects = true;
        g.addCheck(.{ .expect_stdout_exact = "15\n" });
        g.addCheck(.{ .expect_stderr_match = "mplc test: 1 passed, 0 failed\n" });
        g.addCheck(.{ .expect_term = .{ .exited = 0 } });
        g.step.dependOn(prev);
        const gl = b.addSystemCommand(&.{ "sh", "-c", "grep -l '^#line [0-9]* \"std/rand.mpl\"' .morphl/obj/*.c > /dev/null" });
        gl.setCwd(b.path("."));
        gl.has_side_effects = true;
        gl.expectExitCode(0);
        gl.step.dependOn(&g.step);
        std_step.dependOn(&gl.step);
        test_step.dependOn(&gl.step);
    }
    {
        // The runner's failure path: a failing test is named on stderr, a failed comparison
        // with what it got and wanted, and the run exits with 1, so a test file cannot pass
        // by accident.
        const build_exe = std.Build.Step.Run.create(b, "mplc tests/std/test_fails.mpl");
        build_exe.addFileArg(mplc_bin);
        build_exe.addArgs(&.{ "tests/std/test_fails.mpl", "-L", ".", "-o" });
        const exe_out = build_exe.addOutputFileArg("prog");
        build_exe.setCwd(b.path("."));
        build_exe.has_side_effects = true;
        build_exe.expectExitCode(0);
        const run_exe = std.Build.Step.Run.create(b, "a failing std test exits with 1");
        run_exe.addFileArg(exe_out);
        run_exe.has_side_effects = true;
        run_exe.addCheck(.{ .expect_stderr_match = "FAIL broken" });
        run_exe.addCheck(.{ .expect_stderr_match = "FAIL ints: got 1, want 2\n" });
        run_exe.addCheck(.{ .expect_stderr_match = "FAIL strs: got \"a\", want \"b\"\n" });
        run_exe.addCheck(.{ .expect_stderr_match = "FAIL several: items 2, 4 of 4\n" });
        run_exe.addCheck(.{ .expect_stderr_match = "FAIL one: item 2 of 2\n" });
        run_exe.addCheck(.{ .expect_stderr_match = "5 of 8 checks failed" });
        run_exe.addCheck(.{ .expect_term = .{ .exited = 1 } });
        std_step.dependOn(&run_exe.step);
        test_step.dependOn(&run_exe.step);
    }
    {
        // std/str's panics (TEXT.md, T6): a view read after its text was cleared or
        // truncated, and a text cut inside a code point. Each aborts, so one run per case.
        const build_exe = std.Build.Step.Run.create(b, "mplc tests/std/str_panics.mpl");
        build_exe.addFileArg(mplc_bin);
        build_exe.addArgs(&.{ "tests/std/str_panics.mpl", "-L", ".", "-o" });
        const exe_out = build_exe.addOutputFileArg("prog");
        build_exe.setCwd(b.path("."));
        build_exe.has_side_effects = true;
        build_exe.expectExitCode(0);
        for ([_]struct { case: []const u8, msg: []const u8 }{
            .{ .case = "clear", .msg = "str: a view read after its text was cleared or truncated" },
            .{ .case = "truncate", .msg = "str: a view read after its text was cleared or truncated" },
            .{ .case = "split", .msg = "str: truncate inside a code point" },
        }) |c| {
            const run_exe = std.Build.Step.Run.create(b, b.fmt("std/str panics: {s}", .{c.case}));
            run_exe.addFileArg(exe_out);
            run_exe.addArg(c.case);
            run_exe.has_side_effects = true;
            run_exe.addCheck(.{ .expect_stderr_match = c.msg });
            run_exe.addCheck(.{ .expect_term = .{ .signal = .ABRT } });
            std_step.dependOn(&run_exe.step);
            test_step.dependOn(&run_exe.step);
        }
    }

    // The language server: `zig build lsp` installs what `mplc build` made above. `test-lsp`
    // plays a recorded session (`lsp/test/session.py` writes it) and the replies must equal
    // `lsp/test/session.out` byte for byte. Each check runs the binary again as a child
    // (`/proc/self/exe --check …`), so this tests the child too.
    {
        const install = b.addInstallBinFile(lsp_bin, "morphl-lsp");
        install.step.dependOn(&lsp_build.step);
        lsp_step.dependOn(&install.step);
        // Redirected, not `setStdIn`, which pipes the file: a recording on a seekable stdin is
        // checked as each change arrives, so its replies depend on the messages alone. The
        // burst is piped in one write, as an editor's input is, and pins the deferral: a change
        // waiting behind another is not checked (`lsp/test/burst.py`).
        for ([_][3][]const u8{
            .{ "an LSP session", "exec \"$0\" < \"$1\"", "session" },
            .{ "an LSP burst of changes", "cat \"$1\" | \"$0\"", "burst" },
        }) |c| {
            const session = b.addSystemCommand(&.{ "sh", "-c", c[1] });
            session.setName(c[0]);
            session.addFileArg(lsp_bin);
            session.addFileArg(b.path(b.fmt("lsp/test/{s}.in", .{c[2]})));
            session.step.dependOn(&lsp_build.step);
            session.has_side_effects = true;
            session.expectExitCode(0);
            const replies = session.captureStdOut(.{ .basename = b.fmt("{s}.out", .{c[2]}) });
            const same = b.addSystemCommand(&.{"cmp"});
            same.addFileArg(replies);
            same.addFileArg(b.path(b.fmt("lsp/test/{s}.out", .{c[2]})));
            lsp_test_step.dependOn(&same.step);
            test_step.dependOn(&same.step);
        }

        // The `--imports` child a missing `$import`'s quick fix runs, over real modules and with
        // relative paths, which the recorded session cannot have (its workspace is
        // /nonexistent): the module defining the field, named through the deepest root; a test,
        // which binds `main`, and the buffer itself left out; two answers, shortest first.
        for ([_][2][]const u8{
            .{ "str_hash ./std/hashmap.mpl ./std/map.mpl ./tests/std/hashmap_test.mpl ./lsp/test/imports.mpl",
               "{\"line\":3,\"names\":[\"std/hashmap\"]}" },
            .{ "less ./std/str.mpl ./std/core.mpl ./tests/std/map_test.mpl ./stage1/types.mpl",
               "{\"line\":3,\"names\":[\"std/str\",\"std/core\"]}" },
        }) |c| {
            const imp = b.addSystemCommand(&.{ "sh", "-c",
                \\set -- "$0" $1
                \\f=$2; shift 2
                \\exec "$0" --imports lsp/test/imports.mpl ./lsp/test/imports.mpl /dev/stdout "$f" "$#" "$@" . ./stage1
            });
            imp.setName(b.fmt("lsp --imports {s}", .{c[0][0..std.mem.indexOfScalar(u8, c[0], ' ').?]}));
            imp.addFileArg(lsp_bin);
            imp.addArg(c[0]);
            imp.setCwd(b.path("."));
            imp.step.dependOn(&lsp_build.step);
            imp.has_side_effects = true;
            imp.expectStdOutEqual(c[1]);
            lsp_test_step.dependOn(&imp.step);
            test_step.dependOn(&imp.step);
        }

        // What a message leaves behind is kept for good (the compiled runtime frees only what is
        // freed), so a leak per keystroke is a server that grows all day. `lsp/test/memory.py`'s
        // recording asks `morphl/memory`, the server's resident size, after ten warm-up rounds of
        // changes, every kind of request, a save and a document opened and closed, and again after
        // forty more; the step fails when it grew by 128 KiB or more between. 16 KiB since rename
        // and `std/io` gave their lists and paths back, 168 KiB before, and 8,040 KiB from the
        // server before it gave its messages back (6449951).
        const mem_step = b.step("test-lsp-memory", "A recorded LSP session must not grow the server");
        const mem = b.addSystemCommand(&.{ "sh", "-c",
            \\out=$("$0" < "$1") || exit 1
            \\a=$(printf '%s' "$out" | grep -o '"id":1000,"result":{"rss":[0-9]*' | grep -o '[0-9]*$')
            \\b=$(printf '%s' "$out" | grep -o '"id":1001,"result":{"rss":[0-9]*' | grep -o '[0-9]*$')
            \\[ -n "$a" ] && [ -n "$b" ] || { echo "morphl/memory was not answered" >&2; exit 1; }
            \\g=$((b - a))
            \\[ "$g" -lt "$2" ] || { echo "the server grew $g KiB over the rounds, $2 or more" >&2; exit 1; }
        });
        mem.setName("an LSP session's memory");
        mem.addFileArg(lsp_bin);
        mem.addFileArg(b.path("lsp/test/memory.in"));
        mem.addArg("128");
        mem.step.dependOn(&lsp_build.step);
        mem.has_side_effects = true;
        mem.expectExitCode(0);
        mem_step.dependOn(&mem.step);
        lsp_test_step.dependOn(&mem.step);
        test_step.dependOn(&mem.step);
    }

    const link_step = b.step("test-link", "mplc -o builds a working executable");
    for ([_]struct { src: []const u8, want: []const u8, extra: []const []const u8 = &.{},
                     pre: []const []const u8 = &.{} }{
        .{ .src = "stage1/fixtures/fact.mpl", .want = "3628800\n" },
        .{ .src = "stage1/fixtures/import.mpl", .want = "57\n" },
        .{ .src = "stage1/fixtures/ffi.mpl", .want = "11117493\n",
           .extra = &.{"stage1/fixtures/ffi_host.c"} },
        .{ .src = "stage1/fixtures/libroot.mpl", .want = "23\n",
           .pre = &.{ "-L", "stage1/fixtures/lib" } },
        // `-I name=path`, the resolver's map, asked before the entry's directory. Under
        // `lib/`, which the sweep does not glob: stage 0 has no map.
        .{ .src = "stage1/fixtures/lib/lr_mapped.mpl", .want = "11\n",
           .pre = &.{ "-I", "lr_pick=stage1/fixtures/lr_pick",
                      "-I", "twice=stage1/fixtures/lib/std/lr_twice" } },
    }) |fx| {
        const build_exe = std.Build.Step.Run.create(b, "mplc -o");
        build_exe.addFileArg(mplc_bin);
        build_exe.addArg(fx.src);
        build_exe.addArgs(fx.pre);
        build_exe.addArg("-o");
        const exe_out = build_exe.addOutputFileArg("prog");
        build_exe.addArgs(fx.extra);
        build_exe.setCwd(b.path("."));
        build_exe.has_side_effects = true;
        build_exe.expectExitCode(0);
        const run_exe = std.Build.Step.Run.create(b, "run what mplc linked");
        run_exe.addFileArg(exe_out);
        run_exe.has_side_effects = true;
        run_exe.expectStdOutEqual(fx.want);
        link_step.dependOn(&run_exe.step);
        test_step.dependOn(&run_exe.step);
    }
    {
        // An extern C does not define: `cc` fails, so `link` reports and `mplc` aborts.
        const bad = std.Build.Step.Run.create(b, "mplc -o on a program that does not link");
        bad.addFileArg(mplc_bin);
        bad.addArgs(&.{ "stage1/fixtures/unlinked.mpl", "-o" });
        _ = bad.addOutputFileArg("prog");
        bad.setCwd(b.path("."));
        bad.has_side_effects = true;
        bad.addCheck(.{ .expect_stderr_match = "link: cc exited with status 1" });
        bad.addCheck(.{ .expect_term = .{ .exited = 1 } });
        link_step.dependOn(&bad.step);
        test_step.dependOn(&bad.step);
    }
    {
        // Without its search root the same program does not resolve, and says so where it
        // always did: a root is a fallback after the entry's directory, never a substitute.
        const noroot = std.Build.Step.Run.create(b, "mplc without -L");
        noroot.addFileArg(mplc_bin);
        noroot.addArg("stage1/fixtures/libroot.mpl");
        noroot.setCwd(b.path("."));
        noroot.has_side_effects = true;
        noroot.addCheck(.{ .expect_stderr_match = "cannot read the file for $import \"std/lr_twice\"" });
        noroot.addCheck(.{ .expect_term = .{ .exited = 1 } });
        link_step.dependOn(&noroot.step);
        test_step.dependOn(&noroot.step);
    }

    // `mplc` reports a non-fatal diagnostic on stderr and keeps stdout the C. It could
    // not before — §8 gave a program stdout and `panic`, and a warning on stdout would
    // corrupt the artifact — so emit's diagnostics were computed and dropped. A library
    // is the case every build hits: "no top-level `$decl` named `main`" is not an error
    // for one, and must arrive as a warning with exit 0.
    {
        const warn = std.Build.Step.Run.create(b, "mplc warns on stderr");
        warn.addFileArg(mplc_bin);
        warn.addArg("stage1/fixtures/import_util.mpl");
        warn.setCwd(b.path("."));
        warn.has_side_effects = true;
        warn.expectStdErrMatch("stage1/fixtures/import_util.mpl: warning: no top-level $decl named 'main' [-W no-main]\n");
        warn.expectExitCode(0);
        s2_step.dependOn(&warn.step);
        test_step.dependOn(&warn.step);
    }

    // BUILD.md's B6: `-W <code>=<level>` sets a warning off, or makes it an error, which is
    // fatal as an emit error is — nothing on stdout — and a code or level that names
    // nothing is refused before anything is compiled.
    {
        const off = std.Build.Step.Run.create(b, "mplc -W turns a warning off");
        off.addFileArg(mplc_bin);
        off.addArgs(&.{ "stage1/fixtures/import_util.mpl", "-W", "no-main=warn", "-W", "no-main=off" });
        off.setCwd(b.path("."));
        off.has_side_effects = true;
        off.expectStdErrEqual("");
        off.expectExitCode(0);
        s2_step.dependOn(&off.step);
        test_step.dependOn(&off.step);

        const werr = std.Build.Step.Run.create(b, "mplc -W makes a warning an error");
        werr.addFileArg(mplc_bin);
        werr.addArgs(&.{ "stage1/fixtures/import_util.mpl", "-W", "no-main=error" });
        werr.setCwd(b.path("."));
        werr.has_side_effects = true;
        werr.addCheck(.{ .expect_stderr_match = "emit: 1 error(s), first at stage1/fixtures/import_util.mpl: no top-level $decl named 'main' [-W no-main=error]" });
        werr.addCheck(.{ .expect_stdout_exact = "" });
        werr.addCheck(.{ .expect_term = .{ .exited = 1 } });
        s2_step.dependOn(&werr.step);
        test_step.dependOn(&werr.step);

        const unk = std.Build.Step.Run.create(b, "mplc -W refuses an unknown code");
        unk.addFileArg(mplc_bin);
        unk.addArgs(&.{ "stage1/fixtures/import_util.mpl", "-W", "no-mian=off" });
        unk.setCwd(b.path("."));
        unk.has_side_effects = true;
        unk.addCheck(.{ .expect_stderr_match = "mplc: unknown warning code 'no-mian'; the codes are group-first-item, no-main" });
        unk.addCheck(.{ .expect_term = .{ .exited = 1 } });
        s2_step.dependOn(&unk.step);
        test_step.dependOn(&unk.step);
    }

    // BUILD.md's B5: `mplc build` and `mplc test` over `stage1/fixtures/proj`, whose
    // `build.mpl` finds `std/build` through `-L`. In order, since they share its `.morphl/`:
    // a build, the programs it made, a second build that compiles nothing — of the build
    // program, and of every target's objects (B7), the second reading every interface
    // from §9's cache, `open`'s with the keys its typing gave lowering; it is made to build by
    // removing the executables, since a third, with nothing changed, does nothing at all —
    // a target only `-D` adds,
    // a target's passes (B8) run by a driver compiled once, `verify` stopping a wrong pass,
    // a test passing and the whole run failing on the other,
    // a name no target has, and a command target.
    const build_step = b.step("test-build", "mplc build and mplc test over a project");
    {
        const Case = struct {
            args: []const []const u8,
            err_has: []const []const u8 = &.{},
            err_is: ?[]const u8 = null,
            out_is: ?[]const u8 = null,
            fails: bool = false,
            exe: bool = false,
        };
        const lib = "../../..";
        var prev: ?*std.Build.Step = null;
        for ([_]Case{
            .{ .args = &.{ "build", "-L", lib }, .err_has = &.{"mplc build: hello -> .morphl/bin/hello ("} },
            .{ .args = &.{".morphl/bin/hello"}, .out_is = "hello, build", .exe = true },
            .{ .args = &.{".morphl/bin/open"}, .out_is = "52431\n", .exe = true },
            .{ .args = &.{ "rm", "-f", ".morphl/bin/hello", ".morphl/bin/open" }, .exe = true },
            .{ .args = &.{ "build", "-L", lib }, .err_is = "mplc build: hello -> .morphl/bin/hello (0 of 3 objects compiled)\nmplc build: open -> .morphl/bin/open (0 of 2 objects compiled)\n" },
            .{ .args = &.{".morphl/bin/open"}, .out_is = "52431\n", .exe = true },
            .{ .args = &.{ "build", "-L", lib }, .err_is = "mplc build: hello -> .morphl/bin/hello (up to date)\nmplc build: open -> .morphl/bin/open (up to date)\n" },
            .{ .args = &.{ "build", "extra", "-Dextra", "-L", lib }, .err_has = &.{"mplc build: extra -> .morphl/bin/extra ("} },
            // B8: a target's passes, through a generated driver compiled once and then found;
            // the executable removed first, or a build from an earlier run is up to date.
            .{ .args = &.{ "rm", "-f", ".morphl/bin/folded" }, .exe = true },
            .{ .args = &.{ "build", "folded", "-Dpasses", "-L", lib }, .err_has = &.{
                "passes/mark: ran\n", "mplc build: folded -> .morphl/bin/folded (",
            } },
            .{ .args = &.{".morphl/bin/folded"}, .out_is = "142\n", .exe = true },
            .{ .args = &.{ "build", "folded", "-Dpasses", "-L", lib }, .err_is = "mplc build: folded -> .morphl/bin/folded (up to date)\n" },
            .{ .args = &.{ "build", "twice", "-Dpasses", "-L", lib }, .fails = true, .err_has = &.{
                "mplc build: twice: verify after the passes: 1 error(s), first at src/arith.mpl: program node ",
                "mplc build: twice: its passes' driver exited with status 1\n",
            } },
            .{ .args = &.{ "test", "tests/pass_test", "-L", lib }, .err_has = &.{
                "mplc test: PASS tests/pass_test\n", "mplc test: 1 passed, 0 failed\n",
            } },
            .{ .args = &.{ "test", "-L", lib }, .fails = true, .err_has = &.{
                "mplc test: FAIL tests/fail_test (exit 134)\n", "mplc test: 1 passed, 1 failed\n",
            } },
            .{ .args = &.{ "build", "nosuch", "-L", lib }, .fails = true, .err_has = &.{"mplc build: no target named nosuch"} },
            .{ .args = &.{ "build", "ok", "-L", lib }, .err_is = "" },
        }) |c| {
            const r = std.Build.Step.Run.create(b, b.fmt("mplc {s}", .{c.args[0]}));
            if (!c.exe) r.addFileArg(mplc_bin);
            r.addArgs(c.args);
            r.setCwd(b.path("stage1/fixtures/proj"));
            r.has_side_effects = true;
            for (c.err_has) |m| r.addCheck(.{ .expect_stderr_match = m });
            if (c.err_is) |m| r.addCheck(.{ .expect_stderr_exact = m });
            if (c.out_is) |m| r.addCheck(.{ .expect_stdout_exact = m });
            r.addCheck(.{ .expect_term = if (c.fails) .{ .exited = 1 } else .{ .exited = 0 } });
            if (prev) |pv| r.step.dependOn(pv);
            prev = &r.step;
            build_step.dependOn(&r.step);
            test_step.dependOn(&r.step);
        }
    }

    // ...and an emit *error* is fatal, as a check error is: it means the C is wrong, and
    // it used to be a warning too, so `mplc` wrote that C and exited 0. The note still
    // comes out first.
    {
        const fail = std.Build.Step.Run.create(b, "mplc fails on an emit error");
        fail.addFileArg(mplc_bin);
        fail.addArg("stage1/fixtures/emit_err.mpl");
        fail.setCwd(b.path("."));
        fail.has_side_effects = true;
        fail.addCheck(.{ .expect_stderr_match = "stage1/fixtures/emit_err.mpl: warning: no top-level $decl named 'main' [-W no-main]\n" });
        fail.addCheck(.{ .expect_stderr_match = "emit: 1 error(s), first at stage1/fixtures/emit_err.mpl: $extern \"long labs(long, long)\": the C prototype and the signature take different numbers of parameters (§4.16)" });
        fail.addCheck(.{ .expect_term = .{ .exited = 1 } });
        s2_step.dependOn(&fail.step);
        test_step.dependOn(&fail.step);

        // `mplc -g` (BUILD.md's B9): `#line` directives naming each function's, each item's
        // and each node's `.mpl` line, and a program built that way that still runs.
        const gl = std.Build.Step.Run.create(b, "mplc -g writes #line");
        gl.addFileArg(mplc_bin);
        gl.addArgs(&.{ "stage1/fixtures/alias.mpl", "-g" });
        gl.setCwd(b.path("."));
        gl.has_side_effects = true;
        gl.addCheck(.{ .expect_stdout_match = "\n#line 34 \"stage1/fixtures/alias.mpl\"\n" });
        // Its functions named with their morphl names too, `countdown` here.
        gl.addCheck(.{ .expect_stdout_match = "_countdown(void *env" });
        // `countdown`'s call, on `main`'s third line: a node's own line, not its item's.
        gl.addCheck(.{ .expect_stdout_match = "\n#line 39 \"stage1/fixtures/alias.mpl\"\n" });
        gl.addCheck(.{ .expect_term = .{ .exited = 0 } });
        s2_step.dependOn(&gl.step);
        test_step.dependOn(&gl.step);
        const gb = std.Build.Step.Run.create(b, "mplc -g -o builds");
        gb.addFileArg(mplc_bin);
        gb.addArgs(&.{ "stage1/fixtures/alias.mpl", "-g", "-o" });
        const gexe = gb.addOutputFileArg("alias_g");
        gb.setCwd(b.path("."));
        gb.has_side_effects = true;
        gb.expectExitCode(0);
        const gr = std.Build.Step.Run.create(b, "a program built with -g runs");
        gr.addFileArg(gexe);
        gr.has_side_effects = true;
        gr.expectStdOutEqual("42\n");
        s2_step.dependOn(&gr.step);
        test_step.dependOn(&gr.step);

        // Two `$extern`s declaring one C symbol two ways, from two modules: an emit error.
        // One was kept and the other dropped, so a module's C followed the program.
        const twice = std.Build.Step.Run.create(b, "mplc refuses one symbol declared two ways");
        twice.addFileArg(mplc_bin);
        twice.addArg("stage1/fixtures/extern_twice.mpl");
        twice.setCwd(b.path("."));
        twice.has_side_effects = true;
        twice.addCheck(.{ .expect_stderr_match = "declare the C symbol 'labs' differently; a program declares a symbol one way (§4.16)" });
        twice.addCheck(.{ .expect_term = .{ .exited = 1 } });
        s2_step.dependOn(&twice.step);
        test_step.dependOn(&twice.step);

        // A `main` with parameters has nothing to be called with: an emit error, not C
        // that `cc` refuses for calling it with too few arguments.
        const mparams = std.Build.Step.Run.create(b, "mplc refuses a main with parameters");
        mparams.addFileArg(mplc_bin);
        mparams.addArg("stage1/fixtures/main_params.mpl");
        mparams.setCwd(b.path("."));
        mparams.has_side_effects = true;
        mparams.addCheck(.{ .expect_stderr_match = "emit: 1 error(s), first at stage1/fixtures/main_params.mpl: 'main' takes parameters; the entry point is called with none" });
        mparams.addCheck(.{ .expect_term = .{ .exited = 1 } });
        s2_step.dependOn(&mparams.step);
        test_step.dependOn(&mparams.step);

        // A module's `main` is a member, not the entry point: the entry file has none.
        const mmod = std.Build.Step.Run.create(b, "mplc takes main from the entry file alone");
        mmod.addFileArg(mplc_bin);
        mmod.addArg("stage1/fixtures/main_module.mpl");
        mmod.setCwd(b.path("."));
        mmod.has_side_effects = true;
        mmod.addCheck(.{ .expect_stderr_exact = "stage1/fixtures/main_module.mpl: warning: no top-level $decl named 'main' [-W no-main]\n" });
        mmod.addCheck(.{ .expect_term = .{ .exited = 0 } });
        s2_step.dependOn(&mmod.step);
        test_step.dependOn(&mmod.step);
    }

    // Every library module, emitted on its own as the entry file, is C that `cc` accepts.
    // A program uses only part of a module, so a type it lays out but never reads through
    // is the case no fixture reaches: `ir.mpl` alone has list cells whose `tail` type
    // nothing interned, which emit spelled `int64_t` silently and, once that was an error,
    // refused. `-fsyntax-only` is enough: the question is whether the C is well-typed.
    const libs_step = b.step("test-libs", "Emit each library module alone and check the C compiles");
    for ([_][]const u8{
        "stage1/prelude.mpl", "stage1/lexer.mpl", "stage1/parser.mpl", "stage1/types.mpl",
        "stage1/tyio.mpl",    "stage1/ir.mpl",    "stage1/infer.mpl",  "stage1/verify.mpl",
        "stage1/lower.mpl",   "stage1/emit.mpl",  "stage1/compiler.mpl", "stage1/drive.mpl",
        "std/build.mpl",
        "std/core.mpl",       "std/fmt.mpl",      "std/fs.mpl",        "std/hashmap.mpl",
        "std/io.mpl",
        "std/json.mpl",
        "std/list.mpl",       "std/map.mpl",      "std/mem.mpl",       "std/os.mpl",
        "std/proc.mpl",       "std/rand.mpl",     "std/result.mpl",    "std/seq.mpl",
        "std/str.mpl",        "std/test.mpl",     "std/vec.mpl",
    }) |src| {
        const emit = std.Build.Step.Run.create(b, b.fmt("mplc {s} alone", .{src}));
        emit.addFileArg(mplc_bin);
        emit.addArgs(&.{ src, "-L", "." });
        emit.setCwd(b.path("."));
        emit.has_side_effects = true;
        const c_file = emit.captureStdOut(.{ .basename = "lib.c" });
        _ = emit.captureStdErr(.{});
        emit.expectExitCode(0);
        const cc = b.addSystemCommand(&.{ "cc", "-fsyntax-only", "-Wall", "-Wno-unused-function",
            "-Wno-unused-but-set-variable", "-Werror" });
        cc.addFileArg(c_file);
        cc.has_side_effects = true;
        cc.expectExitCode(0);
        libs_step.dependOn(&cc.step);
        test_step.dependOn(&cc.step);
    }

    // ---------------------------------------------------------------- paranoid
    //
    // `T.same` answers by interned class (INTERNING.md), and a class is only right while
    // each constructor's key mirrors `same_deep` exactly. Nothing else notices if one
    // stops: the answers are wrong only for the pairs a gap merges, and the emitted C stays
    // plausible. So the whole compiler is compiled with every comparison checked against
    // the structural reference, and any **merge** — two types `same_deep` calls different
    // in one class — fails the step, as does any **tie**, two union members of different
    // classes rendering alike, which both answers miss (`same_deep` trusts the union sort).
    // It was shown to bite: with field names dropped from the block key it reported 46,903
    // merges and exited 134, and with the sort key cut to one byte it stopped on ties. About a minute, most of it
    // the reference walks that class comparison exists to avoid.
    const paranoid_step = b.step("test-paranoid", "Check every class comparison against same_deep over the whole compiler");
    {
        const emit = std.Build.Step.Run.create(b, "mplc emits the paranoid driver");
        emit.addFileArg(mplc_bin);
        emit.addArg("stage1/paranoid.mpl");
        emit.setCwd(b.path("."));
        emit.has_side_effects = true;
        const c_file = emit.captureStdOut(.{ .basename = "paranoid.c" });

        const cc = b.addSystemCommand(&.{ "cc", "-O2", "-w", "-o" });
        const bin = cc.addOutputFileArg("paranoid");
        cc.addFileArg(c_file);

        const pz_run = std.Build.Step.Run.create(b, "paranoid over the compiler");
        pz_run.addFileArg(bin);
        pz_run.addArg("stage1/mplc.mpl");
        pz_run.setCwd(b.path("."));
        pz_run.has_side_effects = true;
        pz_run.expectStdOutMatch(" 0 merges, ");
        pz_run.expectExitCode(0);
        paranoid_step.dependOn(&pz_run.step);
        test_step.dependOn(&pz_run.step);
    }

    // ---------------------------------------------- the emitted-text cache (INCREMENTAL.md 3c)
    //
    // `mplc build` takes an unchanged module's outputs from `.morphl/obj/<key>.e`, which is
    // sound only while a module's output is one text in every program that has it: checked
    // over every std test, the server and the importing fixtures. Then a server built through
    // cached outputs — some cached by another program, some missed after an edit — must link
    // from the same objects as one built with nothing cached (`tools/ecache_check.sh`). About
    // two minutes, two cold builds.
    const ecache_step = b.step("test-ecache", "Check builds through the emitted-text cache against uncached ones");
    {
        const ec_run = b.addSystemCommand(&.{ "bash", "tools/ecache_check.sh" });
        ec_run.addFileArg(mplc_bin);
        _ = ec_run.addOutputDirectoryArg("ecache");
        ec_run.setCwd(b.path("."));
        ec_run.has_side_effects = true;
        ec_run.expectStdOutMatch("ecache_check: same ");
        ec_run.expectExitCode(0);
        ecache_step.dependOn(&ec_run.step);
        test_step.dependOn(&ec_run.step);
    }

    // ---------------------------------------------- the checking build (INCREMENTAL.md step 3)
    //
    // Each module's record — what lowering and emit read of it from outside — is written down
    // when the module is loaded and rendered again from the finished program (`lcheck.mpl`,
    // `L.lc_leave`). A difference is a fact that changes after the module's own lowering,
    // which a record loaded instead of lowering would get wrong. `drop_records` emptying a
    // record nothing reads is counted apart, and must not happen to a module member's record:
    // whether another output reads it is the program's business. Step 3b's read log (`L.lc_hit`) lists every
    // table entry one load wrote and another read; a rank another load drew from a module's
    // counter must name nothing outside `mpl_req`. Every record is then read back
    // (`L.lc_load`) into a module of its own and rendered again, and must say the same, naming
    // nothing no record holds. Then the program is lowered a second time with every load read
    // from its record (`L.lc_replay`: its requests asked again, its modules read back), and
    // must emit the same `main.c` and `mpl_req.c` (a module's own outputs come from the first
    // emit, as the emitted-text cache's). Over the language server, about 9s.
    const lcheck_step = b.step("test-lcheck", "Check each module's record against the finished program");
    {
        const emit = std.Build.Step.Run.create(b, "mplc emits the checking build's driver");
        emit.addFileArg(mplc_bin);
        emit.addArg("stage1/lcheck.mpl");
        emit.setCwd(b.path("."));
        emit.has_side_effects = true;
        const c_file = emit.captureStdOut(.{ .basename = "lcheck.c" });

        const cc = b.addSystemCommand(&.{ "cc", "-O2", "-w", "-o" });
        const bin = cc.addOutputFileArg("lcheck");
        cc.addFileArg(c_file);

        for ([_][]const u8{ "lsp/morphl_lsp.mpl", "stage1/fixtures/module_value.mpl",
            "stage1/fixtures/override2.mpl", "stage1/fixtures/ctor_value.mpl",
            "stage1/fixtures/override.mpl", "stage1/fixtures/overload_tmpl.mpl",
            "stage1/fixtures/recv_param.mpl", "stage1/fixtures/ctor.mpl",
            "stage1/fixtures/ctor_alias.mpl", "stage1/fixtures/traits_split.mpl" }) |src| {
            const lc_run = std.Build.Step.Run.create(b, b.fmt("lcheck {s}", .{src}));
            lc_run.addFileArg(bin);
            lc_run.addArgs(&.{ src, "stage1", "." });
            lc_run.setCwd(b.path("."));
            lc_run.has_side_effects = true;
            lc_run.expectStdOutMatch(", differences: 0,");
            lc_run.expectStdOutMatch(", read back differently: 0,");
            lc_run.expectStdOutMatch(", lowered again from records with 0 errors,");
            lc_run.expectStdOutMatch(", emptied by drop_records: 0,");
            lc_run.expectStdOutMatch(", ranks drawn across loads outside mpl_req: 0\n");
            lc_run.expectExitCode(0);
            lcheck_step.dependOn(&lc_run.step);
            test_step.dependOn(&lc_run.step);
        }
    }

    // ---------------------------------------------- the suites, compiled
    //
    // `test-stage1` runs the morphl suites under the interpreter. This runs the same
    // suites *compiled*: `mplc` emits each one, `cc` builds it, and it runs. That
    // exercises what the interpreter cannot — the compiled front end, which is what
    // `mplc` actually is — on 400-odd checks written for something else, the way
    // `cc` on the whole compiler has repeatedly found what the morphl suites missed.
    // Five of the eight could not even be emitted until §3.4's defaults were supplied
    // at a short call; they were rejected by `verify`.
    //
    // A suite has no `main`: its checks are top-level effects (§3.3), which run from
    // `mpl_init`. So the driver includes the emitted C and supplies a `main` that runs
    // the initialiser — `mpl_init` is `static`, which is why it is an `#include`
    // rather than a second translation unit — and defines `mpl_argc`/`mpl_argv` (and the
    // root's `defer_at` table, DEFER.md), which
    // the runtime declares `extern` and the backend defines only beside a real `main`.
    //
    // A failing check panics, so the exit status is the verdict. The last line is
    // matched too, because a suite that stopped early would also exit 0 and nothing
    // else would say so. It is the suite's final section's line, so a new section at
    // the end of a suite means updating it here.
    const compiled_step = b.step("test-compiled-suites", "Compile each stage-1 suite with mplc and run it");
    // They ran under stage 0 as `test-stage1` until the first feature past the bootstrap
    // subset (BOOTSTRAP §0.2), which stage 0 cannot load; the name is kept for these.
    b.step("test-stage1", "Run stage 1's morphl suites (compiled, as test-compiled-suites)").dependOn(compiled_step);
    for ([_]struct { src: []const u8, last: []const u8 }{
        .{ .src = "stage1/lexer_test.mpl", .last = "all lexer tests passed\n" },
        .{ .src = "stage1/parser_test.mpl", .last = "all parser tests passed\n" },
        .{ .src = "stage1/types_test.mpl", .last = "all class-key tests passed\n" },
        .{ .src = "stage1/infer_test.mpl", .last = "all borrowing tests passed\n" },
        .{ .src = "stage1/ir_test.mpl", .last = "all typed-tree tests passed\n" },
        .{ .src = "stage1/lower_test.mpl", .last = "all lowering tests passed\n" },
        .{ .src = "stage1/emit_test.mpl", .last = "all C backend tests passed\n" },
        .{ .src = "stage1/compiler_test.mpl", .last = "all pipeline tests passed\n" },
    }) |suite| {
        const emit = std.Build.Step.Run.create(b, "mplc emits the suite");
        emit.addFileArg(mplc_bin);
        emit.addArg(suite.src);
        emit.addArgs(&.{ "-W", "no-main=off" });
        emit.setCwd(b.path("."));
        emit.has_side_effects = true;
        const c_file = emit.captureStdOut(.{ .basename = "suite.c" });

        const wf = b.addWriteFiles();
        _ = wf.addCopyFile(c_file, "suite.c");
        const driver = wf.add("main.c",
            \\#include "suite.c"
            \\int mpl_argc = 0;
            \\char **mpl_argv = 0;
            \\mpl_fin *mpl_fins = 0;
            \\int64_t mpl_nfins = 0;
            \\int64_t mpl_capfins = 0;
            \\mpl_fun *mpl_exits = 0;
            \\int64_t mpl_nexits = 0;
            \\int64_t mpl_capexits = 0;
            \\int main(int argc, char **argv) {
            \\  mpl_argc = argc;
            \\  mpl_argv = argv;
            \\  mpl_init();
            \\  return 0;
            \\}
            \\
        );

        // -O0: these are big translation units (a suite imports the module it tests
        // and that module's whole closure), and the run is seconds either way.
        const cc = b.addSystemCommand(&.{ "cc", "-O0", "-w", "-o" });
        const bin = cc.addOutputFileArg("suite");
        cc.addFileArg(driver);

        const run_suite = std.Build.Step.Run.create(b, "run the compiled suite");
        run_suite.addFileArg(bin);
        run_suite.setCwd(b.path("."));
        run_suite.has_side_effects = true;
        run_suite.expectExitCode(0);
        run_suite.expectStdOutMatch(suite.last);
        compiled_step.dependOn(&run_suite.step);
        test_step.dependOn(&run_suite.step);
    }

    // `tyio` writes a type down and reads it back, which is what a per-module
    // interface cache rests on. The property is checked against *real* type tables
    // rather than hand-written cases: a lowered module interns the μ types, the big
    // unions, the de Bruijn binders and the prop-bearing blocks that only arise from
    // real source, and `T.same` is the right equality because `intern` keys on it.
    //
    // Compiled, like the suites above, and built once: under stage 0 `emit.mpl` alone
    // took 88s and was the slowest step in `zig build test`, where compiled the three
    // modules below take ~16s together, `lower.mpl`'s 1,233 types included. Chosen for
    // coverage: `types.mpl` has the recursive type language, `emit.mpl` and `lower.mpl`
    // the widest tables. A failed round trip panics, so the exit status is the verdict;
    // it used to print FAIL and exit 0, which hid the `$overload` sorting bug in `tyio`.
    {
        const emit = std.Build.Step.Run.create(b, "mplc emits tyio_test");
        emit.addFileArg(mplc_bin);
        emit.addArg("stage1/tyio_test.mpl");
        emit.addArgs(&.{ "-W", "no-main=off" });
        emit.setCwd(b.path("."));
        emit.has_side_effects = true;
        const c_file = emit.captureStdOut(.{ .basename = "tyio_test.c" });

        const wf = b.addWriteFiles();
        _ = wf.addCopyFile(c_file, "tyio_test.c");
        const driver = wf.add("main.c",
            \\#include "tyio_test.c"
            \\int mpl_argc = 0;
            \\char **mpl_argv = 0;
            \\mpl_fin *mpl_fins = 0;
            \\int64_t mpl_nfins = 0;
            \\int64_t mpl_capfins = 0;
            \\mpl_fun *mpl_exits = 0;
            \\int64_t mpl_nexits = 0;
            \\int64_t mpl_capexits = 0;
            \\int main(int argc, char **argv) {
            \\  mpl_argc = argc;
            \\  mpl_argv = argv;
            \\  mpl_init();
            \\  return 0;
            \\}
            \\
        );
        const cc = b.addSystemCommand(&.{ "cc", "-O0", "-w", "-o" });
        const bin = cc.addOutputFileArg("tyio_test");
        cc.addFileArg(driver);

        for ([_][]const u8{ "stage1/types.mpl", "stage1/emit.mpl", "stage1/lower.mpl" }) |tyio_target| {
            const rt = std.Build.Step.Run.create(b, "run the compiled tyio_test");
            rt.addFileArg(bin);
            rt.addArg(tyio_target);
            rt.setCwd(b.path("."));
            rt.has_side_effects = true;
            rt.expectExitCode(0);
            rt.expectStdOutMatch("ok   every interned type survives a round trip\n");
            compiled_step.dependOn(&rt.step);
            test_step.dependOn(&rt.step);
        }
    }

}

const Stage0 = struct { exe: *std.Build.Step.Compile, mods: [7]*std.Build.Module };

// Stage 0's module graph and executable at one optimisation level. Built twice when the
// build is Debug: once as asked, for the installed binary and the Zig unit tests, and once
// ReleaseSafe, for the steps that run morphl (`runner`).
// A stage-1 driver compiled by `mplc` (BOOTSTRAP §0.2). A driver does its work at the top
// level, which a compiled program runs from `mpl_init`, and has no `main` — so, as the
// compiled suites do, a `main.c` includes the emitted C and runs `mpl_init`. At -O1: -O0
// overflows the default stack, since only an optimising `cc` makes a C sibling call a jump.
fn compiledDriver(b: *std.Build, mplc_bin: std.Build.LazyPath, src: []const u8) std.Build.LazyPath {
    const emit = std.Build.Step.Run.create(b, b.fmt("mplc emits {s}", .{src}));
    emit.addFileArg(mplc_bin);
    emit.addArg(src);
    // Having no `main` is the point, so mplc's warning about it is off.
    emit.addArgs(&.{ "-W", "no-main=off" });
    emit.setCwd(b.path("."));
    // The driver is stage-1 source read at run time, so the graph cannot see it change.
    emit.has_side_effects = true;
    const c_file = emit.captureStdOut(.{ .basename = "driver.c" });
    const wf = b.addWriteFiles();
    _ = wf.addCopyFile(c_file, "driver.c");
    const main_c = wf.add("main.c", "#include \"driver.c\"\n" ++ compiled_main);
    const cc = b.addSystemCommand(&.{ "cc", "-O1", "-w", "-o" });
    const bin = cc.addOutputFileArg(std.fs.path.stem(src));
    cc.addFileArg(main_c);
    return bin;
}

// The `main` and the runtime's shared state for a program `mplc` emitted without one: the
// definitions the backend writes only beside a real `main` (`runtime_state`).
const compiled_main =
    \\int mpl_argc = 0;
    \\char **mpl_argv = 0;
    \\mpl_fin *mpl_fins = 0;
    \\int64_t mpl_nfins = 0;
    \\int64_t mpl_capfins = 0;
    \\mpl_fun *mpl_exits = 0;
    \\int64_t mpl_nexits = 0;
    \\int64_t mpl_capexits = 0;
    \\int main(int argc, char **argv) {
    \\  mpl_argc = argc;
    \\  mpl_argv = argv;
    \\  mpl_init();
    \\  return 0;
    \\}
    \\
;

fn stage0(b: *std.Build, target: std.Build.ResolvedTarget,
          optimize: std.builtin.OptimizeMode) Stage0 {
    // Stage 0 front end. Dependencies run one way:
    //   diag ← keyword ← lexer ← ast ← parser ← main
    const diag = b.createModule(.{
        .root_source_file = b.path("lib/diag/diag.zig"),
        .target = target,
        .optimize = optimize,
    });

    const keyword = b.createModule(.{
        .root_source_file = b.path("lib/syntax/keyword.zig"),
        .target = target,
        .optimize = optimize,
    });

    const lexer = b.createModule(.{
        .root_source_file = b.path("lib/lexer/lexer.zig"),
        .target = target,
        .optimize = optimize,
    });
    lexer.addImport("diag", diag);
    lexer.addImport("keyword", keyword);

    const ast = b.createModule(.{
        .root_source_file = b.path("lib/ast/ast.zig"),
        .target = target,
        .optimize = optimize,
    });
    ast.addImport("diag", diag);
    ast.addImport("keyword", keyword);

    const parser = b.createModule(.{
        .root_source_file = b.path("lib/parser/parser.zig"),
        .target = target,
        .optimize = optimize,
    });
    parser.addImport("diag", diag);
    parser.addImport("keyword", keyword);
    parser.addImport("lexer", lexer);
    parser.addImport("ast", ast);

    const interp = b.createModule(.{
        .root_source_file = b.path("lib/interp/interp.zig"),
        .target = target,
        .optimize = optimize,
    });
    interp.addImport("diag", diag);
    interp.addImport("ast", ast);
    interp.addImport("lexer", lexer);
    interp.addImport("parser", parser);

    const main_mod = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    main_mod.addImport("diag", diag);
    main_mod.addImport("keyword", keyword);
    main_mod.addImport("lexer", lexer);
    main_mod.addImport("ast", ast);
    main_mod.addImport("parser", parser);
    main_mod.addImport("interp", interp);

    const exe = b.addExecutable(.{
        .name = "morphlc",
        .root_module = main_mod,
    });
    return .{ .exe = exe, .mods = .{ diag, keyword, lexer, ast, parser, interp, main_mod } };
}
