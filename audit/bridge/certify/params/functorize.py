#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""CompCert 3.18's files with its Parameters turned into a functor argument
(../README.md, "The compilation equation: the method", option (i)).

  functorize.py gen TREE CHUNK OUT.v        the functor of CHUNK's files, read from TREE
  functorize.py stock CHUNK                 (stdout) the Stock link lemmas of CHUNK
  functorize.py row 1 PARAMS EXPORT         (stdout) chunk 1's pass at one row
  functorize.py row 2 PARAMS EXPORT REC     (stdout) chunk 2's passes at one row (REC: its record)
  functorize.py row 3 PARAMS EXPORT         (stdout) chunk 3's pass at one row (Oracles_PARAMS.v)
  functorize.py remaining TREE PARAMS EXPORT  (stdout) the obligation left at the row after chunk 2
  functorize.py transparent TREE OUTDIR    TKildall.v, TUnionFind.v: CompCert's sealed modules, transparent
  functorize.py --chunks                    the chunks, their files and their pins

TREE is a compcert-3.18 checkout; every file of the chunk must have its pinned sha256. Chunk 1
reads a pristine tree. Chunk 2 needs a built one (the certified tree, CERT_TREE): its
x86/SelectOp.v and backend/SelectDiv.v are written by CompCert's ndfun from the .vp files at
build time, and the pins are those of the generated .v files.
The LICENSE rule: no line of CompCert's sources is in this repository. This script reads them
from TREE and writes the generated file OUT into a build directory.

What `gen` writes: `Module Make (PARAMS : Params<CHUNK>)`, where `Params<CHUNK>` declares the
Parameters that the chunk's files read, each at its type in CompilerParams.v's
`CompilerParameters`. Inside it there is one nested module per file of the chunk, with the
file's own name. Each nested module:
  - imports what the file imports. The installed compcert modules are imported by their full
    paths; an earlier file of the chunk is imported as its nested module. A `Require Import`
    that comes after the file's first definition is imported at its place among the repeated
    blocks, as in CompCert (backend/RTLgenproof.v:346's `Require Import
    Errors`; imported at the head, Errors.OK hid RTLgen.OK in the repeated
    match_set_params_init_regs). `gen` refuses one whose module defines a name the file defines:
    the installed module's `Import`, at the head, would then hide the file's own name after it.
  - imports the installed module of the same file (`Import compcert.<dir>.<File>`). So every
    definition of the file that reads no Parameter stays CompCert's own constant.
  - repeats, verbatim, each top-level block of the file that names a Parameter or a name
    repeated before it (a nested Module counts as one block; a statement or a `Function ...
    {measure ...}` goes with its proof). It also repeats each block that defines no constant
    (Hint, Opaque, Notation, Ltac, Set, Arguments, Open Scope, ...). In the repeated text each
    Parameter reference (`Compopts.debug`, or `debug` in its own file or in a file that
    `Require Import`s its file, as SelectDiv.v reads `optim_for_size` under `Require Import
    Compopts`) becomes `PARAMS.debug`.
  - splits such a Section: its Variables, Contexts, Hypotheses and Lets are
    repeated, and each inner block is repeated by the rule above, except that a type, or a
    constant given by a term (`:=` in its first sentence), that names no Parameter, no repeated
    name and no section-local name stays the installed module's constant (Selection.v's
    call_kind and stmt_class). A nested Section is kept whole when it names none of these, and
    split the same way otherwise. A kept declaration is repeated after all when the file names
    a hypothesis that Rocq generated from one of its names (`me_vars0`; generated_from). A
    repeated type is a new type of the functor; `gen` lists them.
  - repeats a top-level Record or Structure that would stay CompCert's when the file names a
    hypothesis that Rocq generated from one of its fields (Deadcodeproof.v's
    `ma_memval0`, a field of the Record magree; generated_from on the fields only, and not on a
    name the text binds itself by `eqn:`, `fix` or `as`).
  - declares `Local Notation N := N (only parsing).`, after the imports, for each field N of a
    Record repeated in another file of the chunk that the file names
    (backend/Allocproof.v's `rewrite wt_params`). Rocq names a new hypothesis N0 instead of
    N when N is a visible constant that is not a top-level constant of another file
    (engine/namegen.ml, is_global and is_imported_modpath); a repeated field is a constant of a
    nested module of the functor, so `inv` would name CompCert's hypothesis wt_params0 and the
    proof's `wt_params` would read the field. An abbreviation is not a constant for that test,
    and `.(N)`, `{| N := ... |}` and `unfold N` read it as the field (interp/constrintern.ml).
  - proves a Stock link whose two sides the unifier cannot compare quickly (a link_uses entry of
    CHUNKS: x86/Conventions1.v's destroyed_at_call filters a closed list with the stuck win64
    test) by unfolding both sides and rewriting with the earlier links it names, then
    reflexivity. A link_kernel entry (backend/Debugvar.v's transf_program, which reads
    destroyed_at_call) is proved by `change_no_check` to `b = b` and `reflexivity`: the kernel,
    not the unifier, compares the two sides at `Qed`.
  - writes no link for a function that computes with a type the functor makes anew (CHUNKS'
    unlinked, with the reason as a comment in the Stock file): Rocq makes new inductive types
    at each functor application, and chunk 5 applies Lattice.v's and Kildall.v's functors to its
    repeated lattices, so `Make(Stock)`'s Constprop, CSE and Deadcode, and chunk 7's
    `transf_rtl_program`, `transf_cminor_program` and `transf_clight_program` that run them, are
    not CompCert's by conversion (Diag5.v).
Every repeated definition and proof is CompCert's text, checked by Rocq once for all PARAMS.
Nothing here depends on the dependency analysis being complete. A block that should have been
repeated and was not still refers to CompCert's Parameter. That shows up in `Print
Assumptions` of the row's closed computation (the `row` file prints it), and the kernel
rejects any proof that mixes the two.

`stock` writes the lemmas `Make(Stock).<f> = <f>` (by `reflexivity`) for the chunk's link
functions. Each, once Rocq has compiled it, says that at CompCert's own Parameters the
functor's <f> is CompCert's, by conversion; it says nothing of the other repeated constants.
`row` writes the chunk's passes at the row: for chunk 1, SimplLocals at the row's Clight program
(by vm_compute) and its forward simulation, from SimplLocalsproof inside the functor. It
also checks that Cshmgen and Cminorgen, which read no Parameter, compute to OK on its output.
For chunk 2: Cshmgen and Cminorgen (CompCert's own constants) and Selection (the functor) at
the row, and the forward simulation from the row's Clight program to its CminorSel program.
`remaining` writes the one obligation left of the equation at the row, the passes from RTLgen
on (TREE's driver/Compiler.v, pinned, gives the pipeline's text), as a named statement (a Definition of a Prop: not an axiom, not a Parameter, assumed by
nothing), and proves that with it the equation of the whole compiler holds at the row.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

# The 24 Parameters that transf_clight_program reads: (file, name) -> the field of
# CompilerParams.v's CompilerParameters (the same name).
PARAMETERS = {("driver/Compopts.v", n): n for n in (
    "optim_for_size", "propagate_float_constants", "generate_float_constants", "va_strict",
    "optim_tailcalls", "optim_constprop", "optim_CSE", "optim_redundancy", "debug")}
PARAMETERS[("x86_64/Archi.v", "win64")] = "win64"
PARAMETERS.update({("driver/Compiler.v", n): n for n in (
    "print_Clight", "print_Cminor", "print_RTL", "print_LTL", "print_Mach")})
PARAMETERS[("x86/SelectOp.v", "symbol_is_relocatable")] = "symbol_is_relocatable"
PARAMETERS.update({("backend/Inlining.v", n): n for n in ("inlining_info", "inlining_analysis", "should_inline")})
PARAMETERS.update({("backend/Selection.v", n): n for n in ("compile_switch", "if_conversion_heuristic")})
PARAMETERS[("backend/RTLgen.v", "more_likely")] = "more_likely"
PARAMETERS[("backend/Linearize.v", "enumerate_aux")] = "enumerate_aux"
PARAMETERS[("backend/Allocation.v", "regalloc")] = "regalloc"
# A Parameter of these files that transf_clight_program does not read on x86_64. A chunk that
# names one is refused.
NOT_READ = {("driver/Compopts.v", "thumb")}

# The chunks in order: the files, each with the sha256 of its 3.18 text; the link functions
# (Make(Stock).f = f); the row file's kind.
CHUNKS = {
    "1": {"files": [("cfrontend/SimplLocals.v", "bde576932e7e9cdf1c6f01894a015d142314965da5b6ebae01afdcc04c148bee"),
                    ("cfrontend/SimplLocalsproof.v", "0bfbe378807963b53c1dee1cd79af50c62ce912a5144b89bd4a27366b2ab5079")],
          "links": ["SimplLocals.transf_program", "SimplLocals.transf_function"],
          "row": "simpl_locals"},
    "2": {"files": [("x86/SelectOp.v", "b48d31e2ed562d4f9cdbf91db776c683fcb562d161ff18cb0a773f9e88572b04"),
                    ("backend/SelectDiv.v", "88e367db0a154b2a7de2e889d55f1ed9b452b211add4e1b501bf97b7a7880efb"),
                    ("backend/Selection.v", "17b7f3380955ac8e6508c0c952bd781d53e726759925b86c746ceafa0f7c0e17"),
                    ("x86/SelectOpproof.v", "f960c306c37f7de7a5b7d81010b346e512652cf2d118bed83a7afed59d344f64"),
                    ("backend/SplitLongproof.v", "d3562a628dad4cb2bc46f931305d61cb6263e3f1bacf12a1c791e4793d18fc07"),
                    ("x86/SelectLongproof.v", "f3cc2c6b9e111f060798820c5d63a2efea1a236ca4a6103e5853596c58193fbc"),
                    ("backend/SelectDivproof.v", "211c45a5d91455586551d0af7f3f6ea9d9af6aedcce736f61410a2311f439cf7"),
                    ("backend/Selectionproof.v", "2b942e95f8eede384d600de2374c73df2ef3eb0f61727773f4b2aa708091d4b5")],
          "links": ["Selection.sel_program", "Selection.sel_function", "SelectOp.addrsymbol"],
          "row": "selection"},
    "3": {"files": [("backend/RTLgen.v", "a18f70dc16bd395fed19aee19ab4ed310c081ea1958970b8939cb2881046bd00"),
                    ("backend/RTLgenspec.v", "ad56a9c12c9b08e84ac292d7dcc88af02c669e0e3da7c9dd637ef2e94f1a7773"),
                    ("backend/RTLgenproof.v", "aba48bfc450c24ecea1fe18bef955fa83783eaacb01123fb700109e8464b137e")],
          "links": ["RTLgen.transl_program", "RTLgen.transl_function"],
          "row": "rtlgen"},
    # chunk 4: the LTL to Asm semantics and the calling conventions (win64)
    "4": {"files": [("x86/Conventions1.v", "b5035fe65891ea2dfcddf9225c49dca0ed03fdda8360be91fe840e70e0b6ed6d"),
                    ("backend/Conventions.v", "dab89980bc1005b6e358343c2a8660b87d1bf3c9913737f5a9f4c97995801f2e"),
                    ("backend/LTL.v", "a40bff70372f0adcc82017a275bc7a54b16b9b76451621eb17581fcd835f45ad"),
                    ("backend/Linear.v", "9ab166d6c4eb3afd264e0193420a7698d38a7202768fd4a465d0c869e67c54c8"),
                    ("backend/Bounds.v", "dee68d14fc48b060535503b1f34123bead416e2a186d4e707fe05759a88fb335"),
                    ("x86/Stacklayout.v", "9a40f7a4c54f879d079e3c108b2faa2b7f69d4d6ee7a0dc122d6d492471d9b40"),
                    ("backend/Mach.v", "6490ee941a7892a90c5c241d7799d3a046d9e829fae63182e9c773d9c4fb45db"),
                    ("x86/Asm.v", "1fcda5fb6cca8767457477ba59ecf83c99b0259ccbd28cdccc8bc7d57ed0be05")],
          "links": ["Conventions1.loc_arguments", "Conventions1.is_callee_save", "Conventions1.destroyed_at_call", "Conventions.tailcall_is_possible", "Conventions.size_arguments"],
          # x86/Conventions1.v:52 destroyed_at_call is List.filter over the closed list all_mregs: by
          # plain reflexivity the unifier evaluates that filter at the stuck `Archi.win64` tests
          # (over 300 s); unfolded, with is_callee_save's link rewritten, the sides are equal
          "link_uses": {"Conventions1.destroyed_at_call": ["Conventions1.is_callee_save"]},
          "row": None},
    # chunk 5: the RTL optimizations
    "5": {"files": [("backend/Tailcall.v", "46dd0d35d5f8c82fe7ae5f58e24e9e6a29e875566ea2017165d44cf9fab50cb2"),
                    ("backend/Inlining.v", "b464c7b55b286c913bf2b624625c2911028090109a3fbd9609617bbdae3d82f9"),
                    ("backend/ValueDomain.v", "7497f88093873175bad7b733a2976b2e8fd6697adaffc6ae233d57bce31b0f0e"),
                    ("x86/ValueAOp.v", "3a9b179f455796178f6e6dcba075176e851804679edcbb96e28d76a3e24ef13f"),
                    # Liveness.v, for its DS from TKildall.v (TRANSPARENT_USES):
                    # ValueAnalysis.v:193's analyze reads Liveness.last_uses
                    ("backend/Liveness.v", "54c96c28d62eb4661e6e1f32da1feccbe9bb0e24a3d80887d67864ad248cc727"),
                    ("backend/ValueAnalysis.v", "f2540d8dc0e87f434d459fd8014da72ff8c6aa1769cb189f8115447b1218bbd6"),
                    ("x86/ConstpropOp.v", "c98c22bf462d4f73506a3ff695af5cd9ebaeb640aef0dd09ae204c501505519a"),
                    ("backend/Constprop.v", "5bea921f480528d3430351962524ce6476e8d974cb5a523430eb2012e1fb21b4"),
                    ("backend/CSEdomain.v", "fe3c415ccbd0ac55d717a76a331617959db023bbc57efeb5c4bc0ef35b359696"),
                    ("backend/CSE.v", "5b7790f96f85af40f055900d5291029728c10e9dc8cf5df7478ed5a7ca997477"),
                    ("backend/NeedDomain.v", "0e3547185b71ef045b0abb7ec4af77f876554747ac8cb28ddf1b4dd99d03553b"),
                    ("x86/NeedOp.v", "0232d46aab8d8c5cb22a6ff7e690509b8f1c4b9672bd1ca764fb21bb85872816"),
                    ("backend/Deadcode.v", "85343bff22ca5f71a43e5f52aa960d43ac53021096d2b63c53f97f1bdd453f8d"),
                    ("backend/Tailcallproof.v", "a83a2e3c47278384dd68607b142dd83e0f176acd2b3aa6cf91d130c257cd6a27"),
                    ("backend/Inliningspec.v", "ec77b8ed4ef76ac2a809e4d19ff0dcdf1386b15ebbeed0b2c145e6447004803f"),
                    ("backend/Inliningproof.v", "a2fd88d3ee1339b5de6774e6325d5a951cf09076005989b7f15c65f2c07d7dc2"),
                    ("x86/ConstpropOpproof.v", "7a4c50a3cd7c755d2b40d6e204bc03cef47be01e536421905b56007047ce9609"),
                    ("backend/Constpropproof.v", "fe65e349e0b13c47f0ed4710072da2cce4aa97819aa5040d9bdab11373a6a3b7"),
                    ("x86/CombineOpproof.v", "3bced5a7d7d80f2dc5bedf6c030811411ac719f636d73c6f3914a71c2144859d"),
                    ("backend/CSEproof.v", "f27de1314a75d0797db5aab19e6b1dc8ec4f6b40697c4619fd8d4557bfc79677"),
                    ("backend/Deadcodeproof.v", "5df6d952f6ddd95f0918f27c3c11b6c3145e764fa61d6fbc07f73bf926bf9ed4")],
          "links": ["Tailcall.transf_program", "Inlining.transf_program"],
          # Rocq makes new inductive types at each functor application (Module X := F(Y)), and the
          # chunk applies Lattice.v's LPMap and LPMap1, Kildall.v's Dataflow_Solver,
          # Backward_Dataflow_Solver and BBlock_solver to its repeated lattices (ValueDomain.v's
          # AVal, VA; CSE.v's Numbering; NeedDomain.v's NVal, NA), and repeats ValueDomain.v's VA.t'
          # (aenv), CSEdomain.v's numbering and NeedDomain.v's nmem. Make(Stock)'s passes compute
          # with these copies, so no conversion makes them CompCert's (Diag5.v: both
          # attempts at each of the three fail, in 1.51 s for all five links)
          "unlinked": {"Constprop.transf_program": "it computes with the functor's own ValueDomain.AE, VA and DS",
                       "CSE.transf_program": "it computes with the functor's own CSEdomain.numbering and CSE.Solver",
                       "Deadcode.transf_program": "it computes with the functor's own NeedDomain.NE, NA and Deadcode.DS"},
          "deps": ["4"],
          "row": None},
    # chunk 6: Allocation to Stacking and the proofs to Asm
    "6": {"files": [("backend/RTLtyping.v", "3c763d26052b5abfb84de5d1c338470162bad8d0c2a6b0e5401fe7395ec10ca8"),
                    ("backend/Allocation.v", "0b1b9aca55b9058c44dcb1624b88781daa090c86d163b1f4a0eb4feaac718cc6"),
                    ("backend/Linearize.v", "f6084f338eddfb76b780f0cf5967b709b5957c313ae911a8d88fe81ce7d1eea0"),
                    ("backend/Debugvar.v", "e4f40eb1a46cddad3e958bf1a3bf4fb4e2b2accc8ad14067b7e4fa95537d66b1"),
                    ("backend/Lineartyping.v", "59a32e3957385f21cdbb2aef0ebc7a59b783a828154899e7370a7f2ba86248f5"),
                    ("backend/Stacking.v", "9a20c2d04c4e5287510b9c13b49e8c936761468d5ff69fdee46ae3db188ce666"),
                    ("backend/Allocproof.v", "55d5f19db281c57369fb0e89f5a8b3ce35daf909b393fb1014b78aad58ec8009"),
                    # Tunneling.v, for its U from TUnionFind.v (TRANSPARENT_USES)
                    ("backend/Tunneling.v", "3ad45ae45acf6d04a8847e018b0f0b2a39bc023cda9c9bfde786d5b7e307ac20"),
                    ("backend/Tunnelingproof.v", "5e0c33826ae5d57c9183b7c6bd4fc4ed8a133ff36edbf94c8ad5def693fb7f07"),
                    ("backend/Linearizeproof.v", "be9ea311fb5dfde47c949816e55d0dde9e0b4a7dbff30a5bf56f33080175d63d"),
                    ("backend/CleanupLabelsproof.v", "d2ee8efdad1505544b8fa8832267e17b9c88004ed718bb28b18d4adeb58906e1"),
                    ("backend/Debugvarproof.v", "2e7398bed3de6d88a81f94139d4b8a8b703df51595638cde638b7532462ca002"),
                    ("backend/Stackingproof.v", "a3ee6567789d99306356f381f087496c7bc660a23d48cb7e3ed45a1d09d3f817"),
                    ("backend/Asmgenproof0.v", "144eaa3aea2ad23af984c8b51c56f3d78ab662f662a67e4cfdc562070d4f4558"),
                    ("x86/Asmgenproof1.v", "b05f4abbb4ec2f07ce85d88c5a08efcf5f8f79f23243b9a578e9ee1ae6e147eb"),
                    ("x86/Asmgenproof.v", "02e5d0d11d5cf157f061e2b3c9f3ea63f8f473e85ffdf1cdfd0411b2c661aed0")],
          "links": ["Linearize.transf_program", "Debugvar.transf_program", "Stacking.transf_program"],
          # Allocation's DS and Tunneling's U are the transparent copies
          "unlinked": {"Allocation.transf_program": "it reads DS, which is TKildall.Backward_Dataflow_Solver, the transparent copy of backend/Kildall.v:938",
                       "Tunneling.tunnel_program": "it reads U, which is TUnionFind.UF, the transparent copy of lib/UnionFind.v:137"},
          # backend/Debugvar.v:57 arg_preserved tests membership in x86/Conventions1.v's
          # destroyed_at_call, chunk 4's filter of a closed list at the stuck win64 test: neither
          # reflexivity nor unfold-then-reflexivity ends within 120 s (Diag6.v; the
          # Stock file timed out at 600 s). The kernel compares the two closed terms at Qed instead
          # (link_kernel), without the unifier
          "link_kernel": ["Debugvar.transf_program"],
          "deps": ["4"],
          "row": None},
    # chunk 7: Compiler.v
    "7": {"files": [("driver/Compiler.v", "1782a975c8df642a54d28c891405714145997c1cfe4d227f07a4c4d71ff525fb")],
          # each of the three runs chunk 5's Constprop, CSE and Deadcode (chunk 5's unlinked)
          "links": [],
          "unlinked": {"Compiler.transf_rtl_program": "it runs chunk 5's Constprop, CSE and Deadcode, which have no link",
                       "Compiler.transf_cminor_program": "it runs Compiler.transf_rtl_program, which has no link",
                       "Compiler.transf_clight_program": "it runs Compiler.transf_cminor_program, which has no link"},
          "deps": ["1", "2", "3", "4", "5", "6"],
          "row": None},
}

# The instances of CompCert's sealed modules that a
# chunk takes from their transparent copies (`transparent`, below): file -> {its module: (the copy's
# file, the functor)}. The file's one sentence `Module <M> := <functor>(...).` is repeated with the
# functor read from the copy, `<copy>.<functor>`, and every block that reads <M> is repeated with it.
# The anchor is the sentence's shape and the two names only; no CompCert text is stored.
# Every instance of a sealed module that transf_clight_program
# computes with, for every row: also Liveness.v:111's DS (chunk 5 now holds backend/Liveness.v:
# ValueAnalysis.v:193's analyze reads Liveness.last_uses, and CompCert's own last_uses reads the
# sealed DS, so Constprop's analysis was stuck at every row; UGH4 and UGH4c),
# Deadcode.v:177's DS and CSE.v:487's Solver (read when a row's optim_redundancy or optim_CSE is
# true)
TRANSPARENT_USES = {"backend/Liveness.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                    "backend/CSE.v": {"Solver": ("TKildall", "BBlock_solver")},
                    "backend/Deadcode.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                    "backend/Allocation.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                    "backend/Tunneling.v": {"U": ("TUnionFind", "UF")}}
TRANSPARENT_SENTENCE = r"\s*Module\s+{m}\s*:=\s*(?:\w+\.)?{fn}\s*\("

# compcert's load path (run-row.sh's -R options): directory -> logical prefix
LOADPATH = {d: f"compcert.{d}" for d in ("lib", "common", "x86_64", "x86", "backend", "cfrontend", "driver",
                                          "cparser", "export")}
LOADPATH.update({"flocq": "Flocq", "MenhirLib": "MenhirLib"})

OPENERS = {"Section", "Module"}
STATEMENTS = {"Lemma", "Theorem", "Remark", "Corollary", "Fact", "Proposition", "Example", "Property", "Goal",
              "Next"}
PROOF_DEFS = {"Definition", "Fixpoint", "CoFixpoint", "Function", "Instance", "Let"}
END_PROOF = {"Qed", "Defined", "Admitted", "Abort", "Save"}
DEFINING = {"Definition", "Fixpoint", "CoFixpoint", "Function", "Instance", "Let", "Inductive", "CoInductive",
            "Variant", "Record", "Structure", "Class", "Scheme", "Canonical", "Coercion", "Parameter", "Axiom",
            "Variable", "Variables", "Hypothesis", "Hypotheses", "Context", "Conjecture", "Module"} | STATEMENTS
PREFIXES = {"Local", "Global", "Program", "Polymorphic", "Monomorphic", "Private", "Cumulative", "NonCumulative",
            "Export"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


class Refused(Exception):
    pass


def code_of(text):
    """`text` with every comment replaced by spaces (strings kept): the same length."""
    out, i, depth, instr = [], 0, 0, False
    while i < len(text):
        c, two = text[i], text[i:i + 2]
        if instr:
            out.append(c)
            if c == '"':
                if text[i + 1:i + 2] == '"':  # "" inside a string
                    out.append('"')
                    i += 2
                    continue
                instr = False
            i += 1
        elif depth:
            if two == "(*":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "*)":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "(*":
            depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(c)
            instr = c == '"'
            i += 1
    return "".join(out)


def strip_strings(code):
    return re.sub(r'"(?:[^"]|"")*"', lambda m: " " * len(m.group(0)), code)


def sentences(text):
    """The sentences of a Rocq file: (start, end) spans, each ending after its terminating `.`
    (a `.` in code, followed by whitespace or the end, not the second dot of `..`). The text
    between two sentences belongs to the next one."""
    code = strip_strings(code_of(text))
    spans, start = [], 0
    for i, c in enumerate(code):
        if c == "." and (i + 1 == len(code) or code[i + 1].isspace()) and (i == 0 or code[i - 1] != "."):
            spans.append((start, i + 1))
            start = i + 1
    return spans


def head(code):
    """The command word of a sentence's code and the words after it."""
    s = code.strip()
    while True:
        s2 = re.sub(r"^(?:[-+*{}]+|#\[[^\]]*\])\s*", "", s)
        if s2 == s:
            break
        s = s2
    words = s.split()
    while words and words[0] in PREFIXES and len(words) > 1 and words[1][:1].isupper():
        words = words[1:]
    return (words[0].rstrip(".") if words else ""), words[1:]


# a Function defined by well-founded recursion: its termination proof follows the definition
WF_FUNCTION = re.compile(r"\{\s*(?:measure|wf)\b")


def group(spans, codes):
    """The blocks of a list of sentence spans: lists of spans (a Section or a nested Module to
    its End, a statement to the end of its proof, a `Function ... {measure ...}` to the end of
    its termination proof, any other sentence alone). `codes` maps a span to its code."""
    out, i = [], 0
    while i < len(spans):
        code = codes[spans[i]]
        kw, words = head(code)
        j = i + 1
        if kw in OPENERS and ":=" not in code:
            depth = 1
            while depth and j < len(spans):
                k, w = head(codes[spans[j]])
                if k in OPENERS and ":=" not in codes[spans[j]]:
                    depth += 1
                elif k == "End":
                    depth -= 1
                j += 1
            if depth:
                raise Refused(f"no End for the {kw} at sentence {i}")
        elif kw in STATEMENTS or (kw in PROOF_DEFS and ":=" not in code) or \
                (kw == "Function" and WF_FUNCTION.search(code)):
            while j < len(spans) and head(codes[spans[j]])[0] not in END_PROOF:
                j += 1
            if j == len(spans):
                raise Refused(f"no end of the proof of sentence {i} ({kw})")
            j += 1
        out.append(spans[i:j])
        i = j
    return out


def blocks(text):
    """The top-level blocks of a file (see `group`) and the code of each sentence span."""
    spans = sentences(text)
    codes = {sp: strip_strings(code_of(text[sp[0]:sp[1]])) for sp in spans}
    return group(spans, codes), codes


# the declarations of a repeated Section that stay CompCert's own constants when they read no
# Parameter, no repeated name and no section-local name: a type, or a constant
# given by a term (`:=` in its first sentence; a proof script could use a section hypothesis
# without naming it)
KEEPABLE = {"Inductive", "CoInductive", "Variant", "Record", "Structure", "Definition", "Fixpoint",
            "CoFixpoint", "Function"}
TYPE_DEFS = {"Inductive", "CoInductive", "Variant", "Record", "Structure", "Class"}
LOCAL_DECL = re.compile(r"\s*(?:#\[[^\]]*\]\s*)*(?:Local\b|#\[\s*local\s*\])")


def generated_from(names, text):
    """The names N of `names` that the file's text uses as N0, N1, ...: the name that Rocq gives a
    new hypothesis whose base name is N (intros, destruct, inversion) when a global N of the
    current file is visible (Rocq's engine/namegen.ml, `is_global`: a global name of another
    file is not avoided). Kept as CompCert's, N is a global of another file, so Rocq would name
    the hypothesis N and the repeated proof's N0 would not exist (SimplLocalsproof.v's
    `me_vars0`, a field of the Record match_envs). A use that is itself a global name of the file
    (ValueDomain.v's `ntop1` beside `ntop`) is not such a hypothesis."""
    own = FILE_GLOBALS.get(id(text), set())
    bound = {m.group(1) for m in re.finditer(r"(?:eqn:|\bfix\s+|\bas\s+)\s*([A-Za-z_][\w']*)", text)}
    return {n for n in names
            if any(m.group(0) not in own and m.group(0) not in bound
                   for m in re.finditer(rf"(?<![\w.']){re.escape(n)}\d+(?![\w'])", text))}


FILE_GLOBALS = {}  # id(file text) -> the global names its sentences define (set by gen_chunk)


def record_fields(code):
    """The field names of a Record or Structure block (`{ f1 : ...; f2 : ... }`)."""
    m = re.search(r":=\s*(?:\w+\s*)?\{(.*)\}", code, re.S)
    if not m:
        return set()
    body, depth, parts, cur = m.group(1), 0, [], ""
    for ch in body:
        depth += ch in "([{"
        depth -= ch in ")]}"
        if ch == ";" and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return {mm.group(1) for x in parts for mm in [re.match(r"\s*([A-Za-z_][\w']*)\s*(?::>?|:=)", x)] if mm}


GENERATED = []  # (file, name): a declaration repeated (in a Section, or a top-level Record) because of generated_from


def local_binders(code):
    """The names that one Variable(s)/Hypothesis(es)/Context/Let sentence binds."""
    m = re.search(r"\b(Variables?|Hypothes[ie]s|Context|Let)\b", code)
    if not m:
        return set()
    rest = code[m.end():].strip()
    if m.group(1) == "Let":
        n = IDENT.match(rest)
        return {n.group(0)} if n else set()
    if rest[:1] in "({[`!":
        names = set()
        for g in re.finditer(r"[({\[]\s*([A-Za-z_][A-Za-z0-9_']*(?:\s+[A-Za-z_][A-Za-z0-9_']*)*)\s*:(?!=)", rest):
            names.update(g.group(1).split())
        return names
    return set(rest.split(":")[0].split())


def defined_names(codes):
    """The names that the sentences (codes) of a block define (an over-approximation: the name
    after each defining command, the mutual `with` names, constructors and record fields)."""
    names = set()
    for code in codes:
        kw, words = head(code)
        if kw not in DEFINING and kw not in ("Notation", "Ltac"):
            continue
        rest = [w for w in words if w not in ("Type", "Import", "Export", "Obligation")]
        if rest:
            m = IDENT.match(rest[0])
            if m:
                names.add(m.group(0).split(".")[0])
        if kw in ("Fixpoint", "CoFixpoint", "Inductive", "CoInductive", "Variant", "Record", "Structure", "Class"):
            depth = 0
            toks = re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\||:=|:|\{|\}|;", code)
            for t, nxt in zip(toks, toks[1:] + [""]):
                if t == "match":
                    depth += 1
                elif t == "end":
                    depth -= 1
                elif depth == 0 and t in ("with", "|", ":=", "{", ";") and re.match(r"[A-Za-z_]", nxt):
                    names.add(nxt)
        if kw in ("Inductive", "CoInductive", "Record", "Structure", "Class", "Variant"):
            names.update(re.findall(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*:(?!=)", code))
    return names - {"match", "end", "fun", "forall", "let", "in", "if", "then", "else", "Type", "Prop", "Set"}


def refs(text):
    """Every identifier (qualified or not) of a block's code, and every suffix of a qualified one."""
    out = set()
    for m in IDENT.finditer(text):
        parts = m.group(0).split(".")
        for k in range(len(parts)):
            out.add(".".join(parts[k:]))
            out.add(".".join(parts[:k + 1]))
    return out


def module_of(tree, short):
    """The logical name of a compcert module given by its short name, from TREE's load path."""
    found = [f"{LOADPATH[d]}.{short}" for d in LOADPATH if os.path.exists(os.path.join(tree, d, short + ".v"))]
    if len(found) != 1:
        raise Refused(f"the module {short} is {len(found)} files of the load path")
    return found[0]


def param_types():
    """The `Parameter f : T.` sentences of CompilerParams.v's CompilerParameters, by field."""
    text = open(os.path.join(HERE, "CompilerParams.v"), encoding="utf-8").read()
    body = text[text.index("Module Type CompilerParameters."):text.index("End CompilerParameters.")]
    out = {}
    for a, b in sentences(body):
        s = body[a:b].strip()
        m = re.match(r"Parameter\s+(\w+)\s*:", s)
        if m:
            out[m.group(1)] = " ".join(s.split())
    return out, re.findall(r"^From \w+ Require .*$", text, re.M)


CHUNK_BASES = {}  # the base name of each file of the chunk and of its deps -> its module path in Make
# an identifier that is not part of a qualified name (a sentence's final `.` may follow it)
UNQUALIFIED = re.compile(r"(?<![\w.'])[A-Za-z_][A-Za-z0-9_']*(?![\w'])(?!\.[A-Za-z_])")
SECTION_LOCAL = {"Variable", "Variables", "Hypothesis", "Hypotheses", "Context", "Let"}


def global_names(code):
    """The global names one sentence defines, without binders: the name after the command, the
    constructors of an Inductive or Variant (after `:=`, `|` or a mutual `with` at depth 0), and
    the constructor and fields of a Record (after `:=`, `{` and `;`)."""
    kw, words = head(code)
    if kw not in DEFINING or kw in SECTION_LOCAL or kw in ("Module", "Scheme", "Canonical", "Coercion"):
        return set()
    rest = [w for w in words if w not in ("Type", "Obligation")]
    names = set()
    m = IDENT.match(rest[0]) if rest else None
    if m:
        names.add(m.group(0).split(".")[0])
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_']*|:=|\(|\)|\{|\}|\||;|:", code)
    if kw in ("Inductive", "CoInductive", "Variant", "Fixpoint", "CoFixpoint"):
        depth, inbody = 0, False
        for k, t in enumerate(toks):
            nxt = toks[k + 1] if k + 1 < len(toks) else ""
            if t in ("(", "{"):
                depth += 1
            elif t in (")", "}"):
                depth -= 1
            elif t == "match":
                depth += 1
            elif t == "end":
                depth -= 1
            elif depth == 0 and t == "with" and IDENT.fullmatch(nxt or "-"):
                names.add(nxt)
                inbody = False
            elif depth == 0 and t == ":=":
                inbody = True
                if kw in ("Inductive", "CoInductive", "Variant") and IDENT.fullmatch(nxt or "-"):
                    names.add(nxt)
            elif depth == 0 and t == "|" and inbody and kw in ("Inductive", "CoInductive", "Variant") \
                    and IDENT.fullmatch(nxt or "-"):
                names.add(nxt)
    elif kw in ("Record", "Structure", "Class"):
        depth = 0
        for k, t in enumerate(toks):
            nxt = toks[k + 1] if k + 1 < len(toks) else ""
            nn = toks[k + 2] if k + 2 < len(toks) else ""
            if t == ":=" and IDENT.fullmatch(nxt or "-") and nn == "{":
                names.add(nxt)
            if t == "{":
                depth += 1
            elif t == "}":
                depth -= 1
            if t in ("{", ";") and depth == 1 and IDENT.fullmatch(nxt or "-") and nn == ":":
                names.add(nxt)
    return names - {"match", "end", "fun", "forall", "let", "in", "if", "then", "else", "Type", "Prop", "Set"}


def in_nested_module(seq):
    """For each sentence code of seq (a file's sentences in order), whether it is inside a
    Module or Module Type that the file opens (ValueDomain.v's `Module AVal ... End AVal.`): the
    names it defines are the module's (`AVal.ge`), not visible unqualified under `Import <file>`
    (backend/ValueDomain.v:1246's binder `ge` was written `compcert.lib.Lattice.ge`, as
    Lattice.v's and ValueDomain.v's `ge` inside their modules were taken as file names)."""
    stack, out = [], []
    for code in seq:
        kw, words = head(code)
        out.append(any(k == "Module" for k, _ in stack))
        if kw in ("Module", "Section") and words and ":=" not in code:
            w = words[1] if kw == "Module" and words[0] == "Type" and len(words) > 1 else words[0]
            m = IDENT.match(w)
            stack.append((kw, m.group(0) if m else w.rstrip(".")))
        elif kw == "End" and words:
            n = words[0].rstrip(".")
            for k in range(len(stack) - 1, -1, -1):
                if stack[k][1] == n:
                    del stack[k:]
                    break
    return out


def file_names(tree, logical, seen=None):
    """The global names that `Import <logical>` makes visible, each with the module that
    defines it: the names its file defines (in a Section too), after those of the modules it
    `Require Export`s, in file order (a later one hides an earlier one)."""
    seen = set() if seen is None else seen
    if logical in seen or not logical.startswith("compcert."):
        return {}
    seen.add(logical)
    path = os.path.join(tree, logical.split(".", 1)[1].replace(".", "/") + ".v")
    if not os.path.exists(path):
        return {}
    text = open(path, encoding="utf-8").read()
    names = {}
    seq = [strip_strings(code_of(text[a:e])) for a, e in sentences(text)]
    for code, nested in zip(seq, in_nested_module(seq)):
        m = re.match(r"\s*(?:From\s+(\w+)\s+)?Require\s+Export\s+(.*?)\.\s*$", code, re.S)
        if m and not m.group(1):
            for mod in m.group(2).split():
                names.update(file_names(tree, module_of(tree, mod), seen))
        if not nested:
            names.update({n: logical for n in global_names(code)})
    return names


# the commands whose defined names are in scope in their own sentence: an inductive type's
# constructors name the type, a Fixpoint calls itself (and the mutual `with` names)
SELF_SCOPED = {"Inductive", "CoInductive", "Variant", "Record", "Structure", "Class", "Fixpoint", "CoFixpoint"}


def self_names(code):
    """The names that one sentence defines and that mean its own definition inside it."""
    kw, words = head(code)
    return global_names(code) if kw in SELF_SCOPED else set()


def exported(tree, logical, seen=None):
    """The files whose names `Import <logical>` makes visible unqualified: its own and those of
    the modules it `Require Export`s, transitively."""
    seen = set() if seen is None else seen
    if logical in seen or not logical.startswith("compcert."):
        return seen
    seen.add(logical)
    path = os.path.join(tree, logical.split(".", 1)[1].replace(".", "/") + ".v")
    if os.path.exists(path):
        text = open(path, encoding="utf-8").read()
        for a, e in sentences(text):
            code = strip_strings(code_of(text[a:e]))
            m = re.match(r"\s*(?:From\s+(\w+)\s+)?Require\s+Export\s+(.*?)\.\s*$", code, re.S)
            if m and not m.group(1):
                for mod in m.group(2).split():
                    exported(tree, module_of(tree, mod), seen)
    return seen


def export_closure(tree, logical, seen=None):
    """The modules that `Import <logical>` imports with itself, in import order: those it
    `Require Export`s, transitively, each after the ones it exports; logical itself not listed."""
    seen = set() if seen is None else seen
    out = []
    if logical in seen or not logical.startswith("compcert."):
        return out
    seen.add(logical)
    path = os.path.join(tree, logical.split(".", 1)[1].replace(".", "/") + ".v")
    if os.path.exists(path):
        text = open(path, encoding="utf-8").read()
        for a, e in sentences(text):
            code = strip_strings(code_of(text[a:e]))
            m = re.match(r"\s*(?:From\s+(\w+)\s+)?Require\s+Export\s+(.*?)\.\s*$", code, re.S)
            if m and not m.group(1):
                for mod in m.group(2).split():
                    full = module_of(tree, mod)
                    out += export_closure(tree, full, seen)
                    if full not in out:
                        out.append(full)
    return out


def scope_of(tree, f, text):
    """The files (paths relative to TREE) whose names file f sees unqualified: its own, and those
    that its `Require Import`s and `Require Export`s make visible."""
    out = {f}
    for a, e in sentences(text):
        code = strip_strings(code_of(text[a:e]))
        m = re.match(r"\s*(?:From\s+(\w+)\s+)?Require\s+(Import|Export)\s+(.*?)\.\s*$", code, re.S)
        if m and not m.group(1):
            for mod in m.group(3).split():
                for lg in exported(tree, module_of(tree, mod)):
                    out.add(lg.split(".", 1)[1].replace(".", "/") + ".v")
    return out


SCOPE = set()  # the files whose names the file being read sees unqualified (scope_of)


def hits(r, affected):
    """The names of r that mean a repeated declaration: a qualified one (`LTL.step`) wherever it
    is, a short one only if a file in SCOPE repeated it (Asm.v repeats `function`,
    and SelectOp.v, which does not import Asm, names RTL's and CminorSel's)."""
    return {n for n in r if n in affected and ("." in n or affected[n] & SCOPE)}


def affect_names(codes):
    """The names that the sentences (codes) of a repeated block make repeated: for a defining
    command its global names (global_names: not the binders of an Inductive's constructors),
    for any other the over-approximation defined_names."""
    out = set()
    for c in codes:
        kw = head(c)[0]
        if kw in DEFINING and kw not in SECTION_LOCAL and kw not in ("Module", "Scheme", "Canonical", "Coercion"):
            out |= global_names(c)
        else:
            out |= defined_names([c])
    return out


def note_repeated(affected, names, f, base):
    for n in names:
        affected.setdefault(n, set()).add(f)
        affected.setdefault(f"{base}.{n}", set()).add(f)


def note_fields(affected, codes, f):
    """The fields of each repeated Record, Structure or Class, under the key "field <name>" (a
    space: never a Rocq name, so never a hit): the names destruct and inversion give its
    hypotheses in the other files (shadowed_fields)."""
    for c in codes:
        if head(c)[0] in ("Record", "Structure", "Class"):
            for n in record_fields(c):
                affected.setdefault(f"field {n}", set()).add(f)


def shadowed_fields(affected, f, text):
    """The fields of a Record repeated in another file of the functor (or of a dep's) that file f
    sees (SCOPE) and names unqualified, and does not define itself.  Rocq names a new hypothesis
    with such a base name N (inversion or destruct of the Record) N0 inside the functor and N in
    CompCert: engine/namegen.ml's is_global avoids a visible global unless it is a top-level
    constant of another file (is_imported_modpath: an MPfile other than the current one), and a
    repeated field is a constant of a nested module (backend/Allocproof.v:2441,
    `inv H1. rewrite wt_params`, after which the functor's text read RTLtyping's projection
    wt_params where CompCert's read the hypothesis).  Each one gets `Local Notation N := N (only
    parsing).` after the file's imports: is_global skips an abbreviation (namegen.ml's locate
    raises Not_found at an Abbrev), and the abbreviation means the same constant."""
    code = code_of(text)
    own = FILE_GLOBALS.get(id(text), set())
    out = set()
    for k, fs in affected.items():
        if not k.startswith("field "):
            continue
        n = k[6:]
        if n in own or not ((fs - {f}) & SCOPE):
            continue
        if re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", code):
            out.add(n)
    return out


def forward_refs(tree, f, bl, codes, rep_spans, kept_spans, imported, affected):
    """The names that a repeated sentence of file f uses (unqualified) before f defines them and
    that an imported compcert module defines: under `Import <f's module>` they would mean f's
    later definition, in CompCert they mean the imported one. Refuses when a repeated sentence
    uses such a name after f defines it in a block kept as CompCert's."""
    order = [sp for b in bl for sp in b]
    nested = in_nested_module([codes[sp] for sp in order])
    avail, pending = {}, []
    for i, sp in enumerate(order):
        kw, words = head(codes[sp])
        if kw in SECTION_LOCAL or kw in ("Ltac", "Module", "Section", "End", "Require", "From") or nested[i]:
            pass
        else:
            new = {n for n in global_names(codes[sp]) if n not in avail}
            if kw in STATEMENTS or (kw in PROOF_DEFS and ":=" not in codes[sp]):
                pending.append((new, sp))
            else:
                avail.update({n: (i, sp) for n in new})
        if kw in END_PROOF and pending:
            new, sp0 = pending.pop()
            avail.update({n: (i, sp0) for n in new if n not in avail})
    index = {sp: i for i, sp in enumerate(order)}
    rep = set(rep_spans)
    kept = set(kept_spans)
    known = {}
    for logical in imported:  # in import order: a later Import hides an earlier one
        known.update(file_names(tree, logical))
    early = {}
    for sp in order:
        if sp not in rep:
            continue
        i = index[sp]
        own_def = set(global_names(codes[sp]))
        selfref = self_names(codes[sp])
        for m in re.finditer(UNQUALIFIED, codes[sp]):
            t = m.group(0)
            if t in selfref:
                continue  # an inductive type or a recursive function names itself (Linear.v's instruction)
            if t in own_def:
                own_def.discard(t)  # the defining occurrence; a later one is a use
                continue
            if t not in avail:
                continue
            j, dsp = avail[t]
            if i <= j and t in known:
                kb = known[t].rsplit(".", 1)[1]
                if os.path.basename(f)[:-2] != kb and kb in CHUNK_BASES and f"{kb}.{t}" in affected:
                    # the chunk repeated it: the functor's own (x86/ValueAOp.v:195 proves its
                    # symbol_address_sound by ValueDomain.v's, which reads va_strict)
                    early[t] = (j, CHUNK_BASES[kb])
                else:
                    early[t] = (j, known[t])
            elif i > j and t in early and dsp in kept:
                raise Refused(f"{f}: {t} is used both before and after the file defines it in a kept block")
    return early, index


def qualify_early(blocks_txt, early, index, codes):
    """Each use of a name of `early` in a repeated sentence up to the end of the file's own
    definition of it (its statement and proof included), outside comments and strings, written
    as the imported module's name (`compcert.x86.Op.eval_addressing`); the defining occurrence
    itself (the name after `Theorem`) stays."""
    out = []
    for parts in blocks_txt:
        txt = []
        for sp, t in parts:
            for n, (j, logical) in sorted(early.items()):
                if index[sp] > j:
                    continue
                code = strip_strings(code_of(t))
                pos = [m.start() for m in re.finditer(UNQUALIFIED, code) if m.group(0) == n]
                if n in self_names(codes[sp]):
                    pos = []
                elif n in global_names(codes[sp]):
                    pos = pos[1:]
                for k in reversed(pos):
                    t = t[:k] + f"{logical}.{n}" + t[k + len(n):]
            txt.append(t)
        out.append("".join(txt))
    return out


def repeat(b, own, quals, codes, text, f):
    """The sentences of block b as repeated text: each Parameter reference becomes its PARAMS
    field; a table Parameter declared inside a Section (Selection.v's compile_switch) is dropped,
    being a field of PARAMS."""
    parts = []
    for a, e in b:
        k2 = head(codes[(a, e)])[0]
        if k2 in ("Parameter", "Axiom", "Conjecture") and len(b) > 1:
            if defined_names([codes[(a, e)]]) <= set(own):
                continue
            raise Refused(f"{f}: an {k2} outside the table: {codes[(a, e)].strip()[:80]}")
        txt = text[a:e]
        for n, p in own.items():
            txt = re.sub(rf"(?<![\w.']){re.escape(n)}(?![\w'])", f"PARAMS.{p}", txt)
        for q, p in quals.items():
            txt = re.sub(rf"(?<![\w.']){re.escape(q)}(?![\w'])", f"PARAMS.{p}", txt)
        parts.append(((a, e), txt))
    return parts


def type_names(b, codes, f):
    """The inductive types (not their constructors) that the repeated block b defines."""
    out = {}
    for sp in b:
        kw, words = head(codes[sp])
        if kw in TYPE_DEFS and words:
            m = IDENT.match(words[0])
            if m:
                out[m.group(0)] = f
            for w in re.findall(r"(?<![\w'])with\s+([A-Za-z_][A-Za-z0-9_']*)\s*[:(]", codes[sp]):
                if kw != "Record":
                    out[w] = f
    return out


def section(b, outer, own, quals, affected, f, base, codes, text, used, rep_spans, kept_spans,
            kept_inner, rep_types):
    """A repeated Section (b: its sentences, Section to End), inner block by inner block. Kept
    as CompCert's: a type, or a constant given by a term, that names no Parameter, no repeated
    name and no section-local name of this Section or an enclosing one (a Variable, Context or
    Hypothesis binder, a Let); a nested Section that names none of these is kept whole, and one
    that does is split the same way. Everything else is repeated, and every name a repeated
    declaration defines counts as repeated. Returns the repeated parts and the number of kept
    declarations."""
    locals_ = set(outer)
    parts = repeat([b[0]], own, quals, codes, text, f)
    rep_spans.append(b[0])
    n_rep = n_kept = 0
    for ib in group(b[1:-1], codes):
        icode = "".join(codes[s] for s in ib)
        ikw = head(codes[ib[0]])[0]
        ir = refs(icode)
        inames = defined_names([codes[s] for s in ib])
        if ikw in ("Parameter", "Axiom", "Conjecture") and len(ib) == 1:
            if inames and inames <= set(own):
                continue  # a Parameter of the table declared inside a Section: a field of PARAMS
            raise Refused(f"{f}: an {ikw} outside the table: {icode.strip()[:80]}")
        if ikw in SECTION_LOCAL:
            locals_ |= local_binders(codes[ib[0]])
        hit = (ir & set(own)) | (ir & set(quals)) | hits(ir, affected)
        uses_local = bool(ir & locals_) and ikw not in SECTION_LOCAL
        if ikw == "Section" and ":=" not in codes[ib[0]]:
            if hit or uses_local:
                sub, r2, k2 = section(ib, locals_, own, quals, affected, f, base, codes, text, used,
                                      rep_spans, kept_spans, kept_inner, rep_types)
                parts += sub
                n_rep += 1
                n_kept += k2
            else:
                kept_spans += ib
                kept_inner.append(f"Section:{head(codes[ib[0]])[1][0].rstrip('.')}")
                n_kept += 1
            continue
        gen_names = generated_from(global_names(codes[ib[0]]), text)
        keep = (ikw in KEEPABLE and ":=" in codes[ib[0]] and not hit and not uses_local
                and not LOCAL_DECL.match(icode) and not gen_names)
        if gen_names and ikw in KEEPABLE and ":=" in codes[ib[0]] and not hit and not uses_local:
            GENERATED.extend((f, n) for n in sorted(gen_names))
        if keep:
            kept_spans += ib
            kept_inner += sorted(global_names(codes[ib[0]]) & inames) or sorted(inames)[:1]
            n_kept += 1
            continue
        parts += repeat(ib, own, quals, codes, text, f)
        used.update(p for n, p in own.items() if n in ir)
        used.update(p for q, p in quals.items() if q in ir)
        rep_spans += ib
        if ikw in DEFINING and ikw not in SECTION_LOCAL:
            note_repeated(affected, affect_names([codes[s] for s in ib]), f, base)
            note_fields(affected, [codes[s] for s in ib], f)
            rep_types.update(type_names(ib, codes, f))
            n_rep += 1
    parts += repeat([b[-1]], own, quals, codes, text, f)
    rep_spans.append(b[-1])
    return parts, n_rep, n_kept


def dep_lines(deps):
    """The `Module C<d>` lines of a chunk's deps. A dep d that a later dep e (in `deps`) has among
    its own deps is `Module C<d> := C<e>.C<d>.` (the last such e), after the others; every other
    dep is `CompCertP<d>.Make PARAMS`. Each is imported where it is written."""
    out, aliased = [], []
    for d in deps:
        owners = [e for e in deps if d in CHUNKS[e].get("deps", [])]
        if owners:
            aliased.append((d, owners[-1]))
            continue
        # a qualified name of a dep's file (`LTL.step`) means the dep's repeated one, where it has one
        out += [f"Module C{d} := CompCertP{d}.Make PARAMS.", f"Import C{d}."]
    for d, e in aliased:
        out += [f"Module C{d} := C{e}.C{d}.", f"Import C{d}."]
    return out


def gen(tree, chunk):
    text, report, used, _ = gen_chunk(tree, chunk)
    return text, report, used


def gen_chunk(tree, chunk):
    """`gen`, and the names that the chunk repeated (name -> files). A chunk with `deps`
    (chunks 5 and 6 read chunk 4's Conventions1, LTL, ..., Asm; chunk 7, Compiler.v, reads all)
    instantiates each dep's functor inside its own, `Module C<d> := CompCertP<d>.Make PARAMS`,
    imports `C<d>.<File>` where a file imports a dep's file, and counts the names the dep
    repeated as repeated. Its Params lists the dep's Parameters too, so PARAMS fits the dep's."""
    spec = CHUNKS[chunk]
    deps = spec.get("deps", [])
    affected = {}          # name (short or qualified) -> the files that repeated it
    dep_files, dep_used = {}, set()   # base -> C<d>.<base>
    for d in deps:
        _, _, u, aff = gen_chunk(tree, d)
        dep_used.update(u)
        for n, fs in aff.items():
            affected.setdefault(n, set()).update(fs)
        dep_files.update({os.path.basename(f)[:-2]: f"C{d}.{os.path.basename(f)[:-2]}" for f, _ in CHUNKS[d]["files"]})
    CHUNK_BASES.clear()
    CHUNK_BASES.update(dep_files)
    CHUNK_BASES.update({os.path.basename(f)[:-2]: os.path.basename(f)[:-2] for f, _ in spec["files"]})
    for f, pin in spec["files"]:
        got = hashlib.sha256(open(os.path.join(tree, f), "rb").read()).hexdigest()
        if got != pin:
            raise Refused(f"{f} in {tree} is not the 3.18 file (sha256 {got[:16]}, pinned {pin[:16]})")
    chunk_files = {os.path.basename(f)[:-2]: f for f, _ in spec["files"]}
    rep_types = {}         # a repeated type (a new inductive type of the functor) -> its file
    GENERATED.clear()
    used, requires, out, report = set(dep_used), [], [], []
    t_used = []            # the transparent copies the chunk reads (TRANSPARENT_USES)
    for f, _ in spec["files"]:
        base = os.path.basename(f)[:-2]
        text = open(os.path.join(tree, f), encoding="utf-8").read()
        own = {n: p for (pf, n), p in PARAMETERS.items() if pf == f}
        quals = {f"{os.path.basename(pf)[:-2]}.{n}": p for (pf, n), p in PARAMETERS.items() if pf != f}
        bad = [f"{os.path.basename(pf)[:-2]}.{n}" for pf, n in NOT_READ]
        bl, codes = blocks(text)
        FILE_GLOBALS.clear()
        FILE_GLOBALS[id(text)] = set().union(*(global_names(c) for c in codes.values()))
        SCOPE.clear()
        SCOPE.update(scope_of(tree, f, text))
        imports, body, repeated, kept, settings = [], [], 0, 0, 0
        started = False  # a defining block came before: a Require Import is imported in place
        kept_inner = []
        rep_spans, kept_spans, imported = [], [], []
        for b in bl:
            code = "".join(codes[s] for s in b)
            kw, words = head(codes[b[0]])
            r = refs(code)
            if [x for x in bad if x in r]:
                raise Refused(f"{f} names a Parameter that transf_clight_program does not read: {bad}")
            if kw in ("Require", "From"):
                m = re.match(r"\s*(?:From\s+(\w+)\s+)?Require\s+(?:(Import|Export)\s+)?(.*?)\.\s*$", code, re.S)
                if not m:
                    raise Refused(f"{f}: an unparsed Require: {code.strip()}")
                lib, how, mods = m.group(1), m.group(2), m.group(3).split()
                here = []  # the Import lines of a Require after the first definition, in place
                for mod in mods:
                    full = f"{lib}.{mod}" if lib else module_of(tree, mod)
                    requires.append((lib, mod))
                    if how and not lib:
                        # an imported file's Parameters are named unqualified too
                        # (SelectDiv.v reads `optim_for_size` under `Require Import Compopts`)
                        pf = full.split(".", 1)[1].replace(".", "/") + ".v"
                        own.update({n: q for (g, n), q in PARAMETERS.items() if g == pf})
                        bad += [n for g, n in NOT_READ if g == pf]
                    if how:
                        dest = here if started else imports
                        dest.append(f"{how} {mod if lib else full}.")
                        if not lib:
                            imported.append(full)
                        if not lib and mod in chunk_files and chunk_files[mod] != f:
                            dest.append(f"{how} {mod}.")
                        elif not lib and mod in dep_files:
                            dest.append(f"{how} {dep_files[mod]}.")
                        if started and not lib:
                            clash = sorted(set(file_names(tree, full)) & FILE_GLOBALS[id(text)])
                            if clash:
                                raise Refused(f"{f}: its Require Import {mod} after its first definition "
                                              f"defines {clash}, which the file defines too")
                if here:
                    body.append([(b[0], "\n" + "\n".join(here) + "\n")])
                    report.append(f"{f}: imported in place, after the first definition: " + " ".join(here))
                continue
            if kw not in ("Set", "Unset", "Local", "Global", "Open", "Close", "Import", "Export"):
                started = True
            names = defined_names([codes[s] for s in b])
            if kw in ("Parameter", "Axiom", "Conjecture") and len(b) == 1:
                if names & set(own):
                    continue  # a Parameter of the table, now a field of PARAMS
                raise Refused(f"{f}: an {kw} outside the table: {code.strip()[:80]}")
            tu = TRANSPARENT_USES.get(f, {})
            forced = {m for m in names & set(tu) if kw == "Module" and len(b) == 1
                      and re.match(TRANSPARENT_SENTENCE.format(m=re.escape(m), fn=re.escape(tu[m][1])), code)}
            hit = (r & set(own)) | (r & set(quals)) | hits(r, affected) | forced
            local = LOCAL_DECL.match(code) is not None
            defines = kw in DEFINING or kw in OPENERS
            if hit and kw == "Section" and ":=" not in codes[b[0]]:
                # A repeated Section, declaration by declaration. A type or a term-defined
                # constant of it that reads no Parameter, no repeated name and no section-local
                # name stays CompCert's own (Selection.v's call_kind, stmt_class): a repeated
                # Inductive would be a new type, and no function over it would be CompCert's
                # by conversion
                parts, n_rep, n_kept = section(b, set(), own, quals, affected, f, base, codes, text, used,
                                               rep_spans, kept_spans, kept_inner, rep_types)
                body.append(parts)
                repeated += 1
                kept += n_kept
                continue
            # generated_from at the top level too (backend/Deadcodeproof.v:85 and :111
            # `apply ma_memval0`, after `destruct H` of the kept Record magree at :40)
            # Only a Record's fields (the names destruct and inversion give its hypotheses), and
            # not a name the text binds itself (ValueDomain.v's `eqn:BC1`, Debugvar.v's `fix join2`)
            gen_top = (generated_from(record_fields(code), text)
                       if kw in ("Record", "Structure") and not hit and not local else set())
            if gen_top:
                GENERATED.extend((f, n) for n in sorted(gen_top))
            if hit or not defines or local or gen_top:
                body.append(repeat(b, own, quals, codes, text, f))
                for m in sorted(forced):
                    tf, fn = tu[m]
                    (sp, txt), = body[-1]
                    new, k = re.subn(rf":=(\s*)(?:\w+\.)?{re.escape(fn)}\b", rf":=\g<1>{tf}.{fn}", txt, count=1)
                    if k != 1:
                        raise Refused(f"{f}: no functor {fn} in its Module {m}")
                    args = signature_arguments(tree, tf, fn, m)
                    if args:
                        new, k = re.subn(r"\.(\s*)$", lambda q: ".\n" + "\n".join(args) + q.group(1), new, count=1)
                        if k != 1:
                            raise Refused(f"{f}: its Module {m} does not end its block")
                    body[-1] = [(sp, new)]
                    t_used.append((f, m, tf))
                    report.append(f"{f}: Module {m} is {tf}.{fn}, the transparent copy (TRANSPARENT_USES)"
                                  + (f", {len(args)} Arguments lines (the signature's explicit arguments)" if args else ""))
                used.update(p for n, p in own.items() if n in r)
                used.update(p for q, p in quals.items() if q in r)
                rep_spans += [sp for sp in b if sp in codes]
                if hit or local or gen_top:
                    note_repeated(affected, affect_names([codes[s] for s in b]), f, base)
                    note_fields(affected, [codes[s] for s in b], f)
                rep_types.update(type_names(b, codes, f))
                if defines:
                    repeated += 1
                else:
                    settings += 1
            else:
                kept += 1
                kept_spans += b
        logical = module_of(tree, base)
        early, index = forward_refs(tree, f, bl, codes, rep_spans, kept_spans, imported, affected)
        if early:
            report.append(f"{f}: used before {base}.v defines them, so written as the imported names: "
                          + " ".join(f"{lg}.{n}" for n, (j, lg) in sorted(early.items())))
        # `Import <logical>` imports again CompCert's modules that the file Require Exports
        # (backend/Conventions.v's x86/Conventions1.v), hiding the functor's repeated ones that the
        # nested module's own `Export Conventions1.` made visible (C4.Conventions's
        # callee_save_loc read CompCert's is_callee_save, C4.LTL's return_regs the functor's, and
        # backend/Lineartyping.v:350's `rewrite H3` found no subterm): so they are imported once more
        reimports = []
        own_top = {n for c, nest in zip([codes[sp] for b in bl for sp in b],
                                        in_nested_module([codes[sp] for b in bl for sp in b]))
                   if not nest for n in global_names(c)}
        for lg in export_closure(tree, logical):
            kb = lg.rsplit(".", 1)[1]
            if kb not in CHUNK_BASES or kb == base or (kb in chunk_files and kb not in [o[0] for o in out]):
                continue
            clash = sorted(n for n in own_top if f"{kb}.{n}" in affected)
            if clash:
                raise Refused(f"{f} defines {clash}, also repeated in {kb}: its re-import would hide them")
            reimports.append(f"Import {CHUNK_BASES[kb]}.")
        # The fields of a Record repeated in another file, which CompCert's hypotheses
        # are named after (shadowed_fields)
        shadow = sorted(shadowed_fields(affected, f, text))
        reimports += [f"Local Notation {n} := {n} (only parsing)." for n in shadow]
        if shadow:
            report.append(f"{f}: fields of a Record repeated in another file, as abbreviations "
                          "(hypotheses named after them as in CompCert): " + " ".join(shadow))
        out.append((base, f, logical, imports, qualify_early(body, early, index, codes), reimports))
        report.append(f"{f}: {repeated} defining blocks repeated, {kept} kept as CompCert's ({logical}), "
                      f"{settings} other blocks repeated")
        if kept_inner:
            report.append(f"{f}: kept as CompCert's inside repeated Sections: " + " ".join(kept_inner))
        gen_f = [n for g, n in GENERATED if g == f]
        if gen_f:
            report.append(f"{f}: repeated, as the text names a hypothesis generated from them: "
                          + " ".join(gen_f))
    for f, _ in spec["files"]:
        for m in TRANSPARENT_USES.get(f, {}):
            if [u for u in t_used if u[:2] == (f, m)] != [(f, m, TRANSPARENT_USES[f][m][0])]:
                raise Refused(f"{f}: not one sentence `Module {m} := {TRANSPARENT_USES[f][m][1]}(...)` (TRANSPARENT_USES)")
    report.append("repeated types (new inductive types of the functor): "
                  + (" ".join(f"{n} ({os.path.basename(g)})" for n, g in sorted(rep_types.items())) or "none"))
    types, cp_requires = param_types()
    missing = [p for p in sorted(used) if p not in types]
    if missing:
        raise Refused(f"no type in CompilerParams.v for {missing}")
    lines = ["(* Generated by audit/bridge/certify/params/functorize.py gen (chunk " + chunk + ") from the",
             "   CompCert 3.18 files " + ", ".join(f for f, _ in spec["files"]) + ",",
             "   each checked against its sha256 pin.  CompCert is copyright INRIA and AbsInt, under its",
             "   own LICENSE (non-commercial; see the tree's LICENSE file); this file is a build artifact",
             "   and is never committed.  Each nested module repeats the blocks of its file that read a",
             "   Parameter, with the Parameter as a field of PARAMS. *)", ""]
    sig_imports = []
    for ln in cp_requires:  # CompilerParams.v's Requires: loaded here, imported inside Params<CHUNK> only
        m = re.match(r"From (\w+) Require (?:(Import|Export) )?(.*)\.$", ln)
        lines.append(f"From {m.group(1)} Require {m.group(3)}.")
        if m.group(2):
            sig_imports += [f"  Import {mod if m.group(1) != 'compcert' else module_of(tree, mod)}."
                            for mod in m.group(3).split()]
    seen = []
    for lib, mod in requires:
        if (lib, mod) not in seen:
            seen.append((lib, mod))
    for lib, mod in seen:
        lines.append(f"From {lib or 'compcert'} Require {mod}.")
    if deps:
        lines.append("From LeanCodegenParams Require " + " ".join(f"CompCertP{d}" for d in deps) + ".")
    if t_used:
        lines.append("From LeanCodegenParams Require " + " ".join(sorted({u[2] for u in t_used})) + ".")
    lines += ["", f"Module Type Params{chunk}."] + sig_imports + [f"  {types[p]}" for p in types if p in used]
    lines += [f"End Params{chunk}.", ""]
    lines += [f"Module Make (PARAMS : Params{chunk}).", ""]
    # A dep that another dep instantiates too (chunk 7: chunk 4, inside chunks 5 and 6) is
    # that dep's instance, not a third one. Each functor application makes new inductive types, so
    # a third C4 made chunk 7's `Asm.semantics` (its own C4.Asm's, with its own Asm.step) another
    # constant than the C6.C4.Asm.semantics of C6's Asmgenproof (CompCertP7.v:357
    # `Unable to unify`). The alias is written after the deps that contain it, and imported last,
    # so `Asm`, `LTL`, ... name the instance the deps' proofs are stated over
    lines += dep_lines(deps)
    if deps:
        lines.append("")
    for base, f, logical, imports, body, reimports in out:
        # Import {logical} makes every name of the file visible at once, also the names the file
        # defines only further down; where the repeated text uses such a name earlier it means the
        # imported one (x86/SelectOpproof.v:110 `eval_addressing` is Op's; the file's own Theorem
        # eval_addressing is at :936), so qualify_early wrote those uses with the imported name
        lines += [f"(* ---- {f} ---- *)", f"Module {base}.", ""] + imports + [f"Import {logical}."] + reimports + [""]
        lines.append("".join(body).rstrip() + "\n")
        lines += [f"End {base}.", ""]
    lines += ["End Make.", ""]
    return "\n".join(lines), report, sorted(used), affected


# CompCert's modules sealed by an opaque ascription
# (`Module M (...) : SIG`), whose functions no proof unfolds (DiagSeal.v): Kildall.v:938's
# Backward_Dataflow_Solver (Allocation.v:1254's DS, Deadcode.v:177, Liveness.v:111), Kildall.v:1139's
# BBlock_solver (CSE.v:487) and UnionFind.v:137's UF (Tunneling.v:73). `transparent` writes each file's
# copy, the module's text from its `Module` keyword to its `End`, with the header's one opaque `:`
# written `<:` (a transparent ascription to the same signature) and nothing else changed. The copy is
# compiled under the file's own Requires and settings (those before the header), and `Import`s the
# installed file, so every other name it uses is CompCert's own constant. The generated file ends with
# `Module Check_<M> <binders> : <SIG> := <M> <args>.`: the copy ascribed, opaquely, CompCert's own
# signature text, which is the only statement Rocq has of the sealed module.
SEALED = {"TKildall": ("backend/Kildall.v", "0736f19d19cdc73747b90b1d99aa727ab28b38feee001366ffb1f6d37adcc3ff",
                       ["Backward_Dataflow_Solver", "BBlock_solver"]),
          "TUnionFind": ("lib/UnionFind.v", "43202468394db313db0c2c2d050d7be2eb5c6ae6bfedb0392a3b1d09149c816c",
                         ["UF"])}
SETTINGS = {"Set", "Unset", "Open", "Close"}
WITH_CLAUSE = re.compile(r"\bwith\s+(?:Module|Definition)\s+[\w.]+\s*:=\s*[\w.]+")


def seal_colon(code):
    """The offset of a Module header's opaque-ascription colon: the one `:` at parenthesis depth 0
    that is not part of `:=` or `<:`. None if the header has none or more than one."""
    depth, found = 0, []
    for i, c in enumerate(code):
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif c == ":" and depth == 0 and code[i + 1:i + 2] != "=" and code[i - 1:i] != "<":
            found.append(i)
    return found[0] if len(found) == 1 else None


def opens(code):
    """A sentence that opens a body closed by `End`: a Section, a Module Type, or a Module that is
    not defined by `:=` (a `with Module L := LAT` clause of its signature does not count)."""
    kw, _ = head(code)
    if kw == "Section":
        return True
    return kw == "Module" and ":=" not in WITH_CLAUSE.sub(" ", code)


def transparent_copy(text, name):
    """(copy, start, end, header): the text of the top-level `Module <name>` of `text` from its
    keyword to the end of its `End <name>.`, with the header's opaque `:` written `<:`; header is
    the header's code (comments blanked). Refused unless there is exactly one such Module at the
    top level, sealed by one `:`, closed by `End <name>.`"""
    spans = sentences(text)
    codes = [strip_strings(code_of(text[a:b])) for a, b in spans]
    depth, at = 0, []
    for k, c in enumerate(codes):
        if depth == 0 and re.match(rf"\s*Module\s+{re.escape(name)}(?![\w'])", c) and opens(c):
            at.append(k)
        if opens(c):
            depth += 1
        elif head(c)[0] == "End":
            depth -= 1
    if len(at) != 1:
        raise Refused(f"{len(at)} top-level `Module {name}` with a body")
    k = at[0]
    depth, j = 0, k
    for j in range(k, len(codes)):
        if opens(codes[j]):
            depth += 1
        elif head(codes[j])[0] == "End":
            depth -= 1
            if depth == 0:
                break
    if depth or not re.match(rf"\s*End\s+{re.escape(name)}\s*\.\s*$", codes[j]):
        raise Refused(f"no `End {name}.` closes the Module {name}")
    hdr = codes[k]
    col = seal_colon(hdr)
    if col is None:
        raise Refused(f"the header of Module {name} has no single opaque `:`: {hdr.strip()[:120]}")
    s0 = spans[k][0] + re.match(r"\s*", hdr).end()
    c0 = spans[k][0] + col
    e0 = spans[j][1]
    assert text[c0] == ":"
    copy = text[s0:c0] + "<:" + text[c0 + 1:e0]
    assert copy[:c0 - s0] + ":" + copy[c0 - s0 + 2:] == text[s0:e0]
    return copy, k, j, hdr


def signature_arguments(tree, tf, fn, m):
    """Implicit arguments (the transparent chunk 6 stops at its copy of backend/Allocproof.v,
    `exploit DS.fixpoint_allnodes_solution`, "Cannot infer the implicit parameter A"): an instance of
    a transparent copy has the implicit arguments of the copy's own text, and CompCert's sealed
    instance those of the signature (Kildall.v's `Axiom fixpoint_allnodes_solution: forall A ...`
    takes A explicitly; its proof, in a Section with `Context {A: Type}`, implicitly). The lines
    `Arguments <m>.<field> : clear implicits.` that give the instance the signature's: one for each
    Parameter or Axiom of the signature with arguments and no implicit binder in its leading
    `forall` (the signature is refused under Set Implicit Arguments). A field with an implicit
    binder keeps the copy's (Kildall.v's fixpoint and fixpoint_allnodes: `{A: Type}` in both)."""
    f, pin, _ = SEALED[tf]
    raw = open(os.path.join(tree, f), "rb").read()
    got = hashlib.sha256(raw).hexdigest()
    if got != pin:
        raise Refused(f"{f} in {tree} is not the 3.18 file (sha256 {got[:16]}, pinned {pin[:16]})")
    text = raw.decode("utf-8")
    hdr = " ".join(transparent_copy(text, fn)[3].split())
    sig = hdr[seal_colon(hdr) + 1:].strip()
    sname = re.match(r"[A-Za-z_][\w']*", sig).group(0)
    codes = [strip_strings(code_of(text[a:b])) for a, b in sentences(text)]
    at = [k for k, c in enumerate(codes) if re.match(rf"\s*Module\s+Type\s+{re.escape(sname)}\s*\.\s*$", c)]
    if len(at) != 1:
        raise Refused(f"{f}: {len(at)} sentences `Module Type {sname}.` (the signature of {fn})")
    setting = None
    for c in codes[:at[0]]:
        q = re.match(r"\s*(?:Local\s+|Global\s+)?(Set|Unset)\s+Implicit\s+Arguments\s*\.", c)
        if q:
            setting = q.group(1)
    if setting == "Set":
        raise Refused(f"{f}: Module Type {sname} is under Set Implicit Arguments")
    out = []
    for c in codes[at[0] + 1:]:
        kw = head(c)[0]
        if kw == "End":
            break
        q = re.match(r"\s*(?:Parameter|Axiom)\s+([A-Za-z_][\w']*)\s*:(.*)$", c, re.S)
        if kw not in ("Parameter", "Axiom") or not q:
            continue
        typ = " ".join(q.group(2).split())
        if typ.startswith("forall "):
            depth, seg = 0, typ
            for i, ch in enumerate(typ):
                depth += ch in "({[" and 1 or ch in ")}]" and -1 or 0
                if ch == "," and depth == 0:
                    seg = typ[:i]
                    break
            if "{" in seg:
                continue
        elif "->" not in typ:
            continue
        out.append(f"Arguments {m}.{q.group(1)} : clear implicits.")
    return out


def transparent(tree, outdir):
    """Write OUTDIR/<T>.v for each file of SEALED; return the report lines."""
    report = []
    for tname, (f, pin, names) in SEALED.items():
        raw = open(os.path.join(tree, f), "rb").read()
        got = hashlib.sha256(raw).hexdigest()
        if got != pin:
            raise Refused(f"{f} in {tree} is not the 3.18 file (sha256 {got[:16]}, pinned {pin[:16]})")
        text = raw.decode("utf-8")
        base = os.path.basename(f)[:-2]
        copies = [(n,) + transparent_copy(text, n) for n in names]
        first, last = min(c[2] for c in copies), max(c[3] for c in copies)
        spans = sentences(text)
        codes = [strip_strings(code_of(text[a:b])) for a, b in spans]
        depth, pre, later = 0, [], set()
        for k, c in enumerate(codes):
            kw = head(c)[0]
            if depth == 0 and kw in {"Require", "From", "Import", "Export"} | SETTINGS:
                if first < k < last:
                    raise Refused(f"{f}: a {kw} between the copied modules: {c.strip()[:80]}")
                if k < first:
                    pre.append(" ".join(c.split()))
            if depth == 0 and k > last:
                m = re.match(r"\s*(?:Local\s+|Global\s+|#\[[^\]]*\]\s*)*(?:Module(?:\s+Type)?|"
                             + "|".join(sorted(DEFINING)) + r")\s+([A-Za-z_][\w']*)", c)
                if m:
                    later.add(m.group(1))
            if opens(c):
                depth += 1
            elif kw == "End":
                depth -= 1
        lines = [f"(* Generated by audit/bridge/certify/params/functorize.py transparent from the CompCert 3.18",
                 f"   file {f}, checked against its sha256 pin.  CompCert is copyright INRIA and AbsInt, under",
                 "   its own LICENSE (non-commercial; see the tree's LICENSE file); this file is a build artifact",
                 "   and is never committed.  The module" + ("s " if len(names) > 1 else " ") + ", ".join(names)
                 + " of the file, each with its header's opaque `:`",
                 "   written `<:` and nothing else changed, under the file's own Requires and settings. *)", ""]
        for c in pre:
            m = re.match(r"(?:From\s+(\w+)\s+)?Require\s+((?:Import|Export)\s+)?(.*)\.$", c)
            if m:
                lines.append(f"From {m.group(1) or 'compcert'} Require {m.group(2) or ''}{m.group(3)}.")
            else:
                lines.append(c)
        lines += [f"From compcert Require Import {base}.", ""]
        for n, copy, k, j, hdr in copies:
            used = refs(code_of(copy)) & later
            if used:
                raise Refused(f"{f}: Module {n} names {sorted(used)}, which {base}.v defines after it")
            s0 = spans[k][0] + re.match(r"\s*", codes[k]).end()
            a, b = text[:s0].count("\n") + 1, text[:spans[j][1]].count("\n") + 1
            lines += [f"(* ---- {f}:{a}-{b}, `:` written `<:` ---- *)", copy, ""]
            report.append(f"{f}:{a}-{b}: Module {n}, opaque `:` written `<:` ({copy.count(chr(10)) + 1} lines)")
        for n, copy, k, j, hdr in copies:
            h = " ".join(hdr.split())
            col = seal_colon(h)
            binders = h[len(re.match(rf"\s*Module\s+{re.escape(n)}", h).group(0)):col].strip()
            sig = h[col + 1:].strip()
            assert sig.endswith(".")
            args = re.findall(r"\(\s*([A-Za-z_][\w']*)\s*:", binders)
            lines.append(f"Module Check_{n} {binders} : {sig[:-1].strip()} := {n} {' '.join(args)}.".replace("  ", " "))
        lines.append("")
        with open(os.path.join(outdir, tname + ".v"), "w", encoding="utf-8") as fh:
            fh.write("\n".join(lines))
        report.append(f"{tname}.v: {len(names)} copies, {len(pre)} Requires and settings of {f}")
    return report


def stock(chunk):
    spec = CHUNKS[chunk]
    files = " ".join(os.path.basename(f)[:-2] for f, _ in spec["files"])
    out = ["(* Generated by audit/bridge/certify/params/functorize.py stock (chunk " + chunk + ").  At [Stock]",
           "   (each field CompCert's own Parameter) the functor's " + ("linked " if spec.get("unlinked") else "")
           + "functions are CompCert's, by",
           "   conversion: the repeated text differs from CompCert's only in its Parameter",
           "   references. *)", "",
           "From compcert Require " + files + ".",
           "From LeanCodegenParams Require Import CompilerParams.",
           f"From LeanCodegenParams Require CompCertP{chunk}.", "",
           f"Module StockP{chunk} := CompCertP{chunk}.Make Stock.", ""]
    both = sorted(set(spec["links"]) & set(spec.get("unlinked", {})))
    if both:
        raise Refused(f"chunk {chunk}: {both} both linked and unlinked")
    bad = [f for f in spec.get("link_kernel", []) if f not in spec["links"] or f in spec.get("link_uses", {})]
    if bad:
        raise Refused(f"chunk {chunk}: link_kernel {bad} not a link, or also in link_uses")
    for f, why in spec.get("unlinked", {}).items():
        if "the transparent copy" in why:  # TRANSPARENT_USES
            out += [f"(** No link for [{f}]:", f"    {why}. CompCert's module is sealed, so",
                    "    conversion does not unfold its functions and the copy's are not CompCert's. *)", ""]
            continue
        out += [f"(** No link for [{f}]:", f"    {why}. Rocq makes new inductive types at each",
                "    functor application, so at [Stock] it is not CompCert's function by conversion. *)", ""]
    for f in spec["links"]:
        n = f.replace(".", "_")
        mod, name = f.rsplit(".", 1)
        full = "compcert." + [os.path.dirname(p) for p, _ in spec["files"] if os.path.basename(p)[:-2] == mod][0] + "." + f
        uses = spec.get("link_uses", {}).get(f, [])
        if [u for u in uses if u not in spec["links"][:spec["links"].index(f)]]:
            raise Refused(f"chunk {chunk}: {f}'s link_uses name a link that is not before it")
        # a link whose body names earlier links (link_uses): both sides unfolded once, those links
        # rewritten, then the two bodies are the same term up to conversion of the rest
        prf = (f"Proof. unfold StockP{chunk}.{f}, {full}. rewrite "
               + ", ".join(f"?stock_{u.replace('.', '_')}" for u in uses) + ". reflexivity. Qed."
               if uses else
               # link_kernel: no unifier; the kernel checks eq_refl against the statement at Qed
               # (change_no_check writes the goal as b = b without comparing the sides)
               "Proof. match goal with |- @eq ?T _ ?b => change_no_check (@eq T b b) end. reflexivity. Qed."
               if f in spec.get("link_kernel", []) else "Proof. reflexivity. Qed.")
        out += [f"(** The functor's [{f}] at CompCert's own Parameters is CompCert's [{f}]. *)",
                f"Lemma stock_{n} : StockP{chunk}.{f} = {full}.", prf, "",
                f"Print Assumptions StockP{chunk}.{f}.", ""]
    return "\n".join(out)


def row2(params, export, rec):
    """Chunk 2's row file: Cshmgen and Cminorgen (CompCert's own constants) and Selection (the
    functor) after chunk 1's SimplLocals, and the forward simulation from the row's Clight
    program to its CminorSel program."""
    calls = [ln for ln in open(rec, encoding="utf-8").read().splitlines()
             if ln.startswith("Selection.if_conversion_heuristic ")]
    if calls:
        raise Refused(f"{rec}: if_conversion_heuristic was called at this row ({len(calls)} lines); "
                      "its answers are not keyed by their arguments")
    P = "RowP2"
    empty = "{| AST.prog_defs := nil; AST.prog_public := nil; AST.prog_main := 1%positive |}"
    return f"""(* Generated by audit/bridge/certify/params/functorize.py row 2 {params} {export} {os.path.basename(rec)}.
   Passes 2-4 of transf_clight_program at one row, after Row1_{params}.v's SimplLocals:
   Cshmgen and Cminorgen (they read no Parameter: CompCert's own constants) and Selection (the
   functor CompCertP2.Make, at the values recorded from ccomp-cert's compilation of the row). *)

From compcert Require Import Coqlib Errors AST Smallstep.
From compcert Require Clight Csharpminor Cminor CminorSel Cshmgen Cminorgen Cshmgenproof Cminorgenproof.
From compcert Require Cminortyping.
From LeanCodegenParams Require Import CompilerParams Recorded_{params} WfFunction.
From LeanCodegenParams Require CompCertP2 {export} Row1_{params}.

(** The recorded values and the one oracle Selection reads that the record does not give:
    ccomp-cert never called [if_conversion_heuristic] at this row ({os.path.basename(rec)} has no
    Selection.if_conversion_heuristic line), so at this row its answer decides nothing. Here it
    answers [false]; [selection_at_row_true] below checks the answer [true]. *)
Module {params}_2.
  Include {params}.
  Definition if_conversion_heuristic :
    ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool :=
    fun _ _ _ _ _ _ => false.
End {params}_2.

Module {P} := CompCertP2.Make {params}_2.

(** The same values with [if_conversion_heuristic] answering [true]: [selection_at_row_true]
    below shows that Selection's output at the row is the same at both constant answers. *)
Module {params}_2t.
  Include {params}.
  Definition if_conversion_heuristic :
    ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool :=
    fun _ _ _ _ _ _ => true.
End {params}_2t.

Module {P}t := CompCertP2.Make {params}_2t.

Definition csharpminor_out : Csharpminor.program :=
  match Cshmgen.transl_program Row1_{params}.simpl_locals_out with OK p => p | Error _ => {empty} end.
Definition cminor_out : Cminor.program :=
  match Cminorgen.transl_program csharpminor_out with OK p => p | Error _ => {empty} end.
Definition cminorsel_out : CminorSel.program :=
  match {P}.Selection.sel_program cminor_out with OK p => p | Error _ => {empty} end.

Lemma cshmgen_ok :
  match Cshmgen.transl_program Row1_{params}.simpl_locals_out with OK _ => True | Error _ => False end.
Proof. Time (vm_compute; exact I). Qed.

(** Cshmgen (pass 2) at the row. *)
Lemma cshmgen_at_row : Cshmgen.transl_program Row1_{params}.simpl_locals_out = OK csharpminor_out.
Proof.
  pose proof cshmgen_ok as H. unfold csharpminor_out.
  destruct (Cshmgen.transl_program Row1_{params}.simpl_locals_out); [reflexivity | destruct H].
Qed.

Lemma cminorgen_ok :
  match Cminorgen.transl_program csharpminor_out with OK _ => True | Error _ => False end.
Proof. Time (vm_compute; exact I). Qed.

(** Cminorgen (pass 3) at the row. *)
Lemma cminorgen_at_row : Cminorgen.transl_program csharpminor_out = OK cminor_out.
Proof.
  pose proof cminorgen_ok as H. unfold cminor_out.
  destruct (Cminorgen.transl_program csharpminor_out); [reflexivity | destruct H].
Qed.

(** Selection.v:472 calls [Cminortyping.type_function] for each function, and that calls
    [Cminortyping.S.solve_constraints] (common/Unityping.v:161), a [Function] by well-founded
    recursion whose termination proof is opaque ([Qed]), so [vm_compute] alone stops there.
    [cminortyping_unstick] (WfFunction.v) computes each such call that is left in
    the goal by [WfFunction.wf_value], which holds for every input; nothing is assumed. *)
Lemma selection_ok :
  match {P}.Selection.sel_program cminor_out with OK _ => True | Error _ => False end.
Proof. Time (vm_compute; cminortyping_unstick; exact I). Qed.

(** Selection (pass 4) at the row, at the recorded values: compile_switch's recorded answer and
    symbol_is_relocatable's table. SelectDiv.v reads optim_for_size, which ccomp-cert did not
    read at this row. *)
Lemma selection_at_row : {P}.Selection.sel_program cminor_out = OK cminorsel_out.
Proof.
  pose proof selection_ok as H. unfold cminorsel_out.
  destruct ({P}.Selection.sel_program cminor_out); [reflexivity | destruct H].
Qed.

(** Selection.v:380 asks [if_conversion_heuristic] last in a conjunction
    ([select_supported], [is_known], [safe_expr] twice), and the extracted ccomp-cert never got
    that far at this row. In Rocq the output is the same at the answer [true]. (A call reached
    with the other conjuncts true would give an [Sassign] of a select at [true] and the [if] at
    [false], so the two outputs would differ.) So at the row Selection's output does not depend
    on the oracle. *)
Lemma selection_at_row_true : {P}t.Selection.sel_program cminor_out = OK cminorsel_out.
Proof. Time (vm_compute; cminortyping_unstick; reflexivity). Qed.

(** The row's Clight program (semantics1) to its CminorSel program: SimplLocals and Selection
    proved inside their functors for every parameter value, Cshmgen and Cminorgen CompCert's own,
    composed at the row. This is one row's program and the first four passes. *)
Theorem cminorsel_correct_at_row :
  forward_simulation (Clight.semantics1 {export}.prog) (CminorSel.semantics cminorsel_out).
Proof.
  eapply compose_forward_simulations. exact Row1_{params}.simpl_locals_correct_at_row.
  eapply compose_forward_simulations.
  exact (Cshmgenproof.transl_program_correct _ _ (Cshmgenproof.transf_program_match _ _ cshmgen_at_row)).
  eapply compose_forward_simulations.
  exact (Cminorgenproof.transl_program_correct _ _ (Cminorgenproof.transf_program_match _ _ cminorgen_at_row)).
  exact ({P}.Selectionproof.transf_program_correct _ _ ({P}.Selectionproof.transf_program_match _ _ selection_at_row)).
Qed.

Print Assumptions cshmgen_at_row.
Print Assumptions cminorgen_at_row.
Print Assumptions selection_at_row.
Print Assumptions selection_at_row_true.
Print Assumptions cminorsel_correct_at_row.
Print Assumptions {P}.Selection.sel_program.
"""


COMPILER_V = ("driver/Compiler.v", "1782a975c8df642a54d28c891405714145997c1cfe4d227f07a4c4d71ff525fb")


def pipeline(tree, name, subst):
    """The text after `:=` of Compiler.v's `Definition NAME (p: ...) : res Asm.program := ... .`,
    read from TREE (pinned), with each (old, new) of SUBST replaced exactly once."""
    f, pin = COMPILER_V
    raw = open(os.path.join(tree, f), "rb").read()
    if hashlib.sha256(raw).hexdigest() != pin:
        raise Refused(f"{f} in {tree} is not the 3.18 file")
    m = re.search(rf"^Definition {name} \(p: \w+\.program\) : res Asm\.program :=\n(.*?\.)\n",
                  raw.decode("utf-8"), re.S | re.M)
    if not m:
        raise Refused(f"no Definition {name} in {f}")
    body = m.group(1)
    for old, new in subst:
        if len(re.findall(rf"(?<![\w.]){re.escape(old)}(?![\w])", body)) != 1:
            raise Refused(f"{f}: {name} does not name {old} once")
        body = re.sub(rf"(?<![\w.]){re.escape(old)}(?![\w])", lambda _m: new, body)
    return body


def remaining(tree, params, export):
    """The one obligation left of the compilation equation at the row after chunks 1 and 2:
    the passes from RTLgen on (driver/Compiler.v:149-153 and :120-146), with the oracles that
    the record does not give as values (more_likely, regalloc, enumerate_aux). A named
    statement and the proof that it suffices, at Row1's and Row2's outputs."""
    R1, R2 = f"Row1_{params}", f"Row2_{params}"
    rec = f"Recorded_{params}.{params}"
    cminor = pipeline(tree, "transf_cminor_program", [
        ("print_Cminor", f"{rec}.print_Cminor"), ("Selection.sel_program", f"{R2}.RowP2.Selection.sel_program"),
        ("RTLgen.transl_program", "rtlgen"), ("transf_rtl_program", "rtl")])
    clight = pipeline(tree, "transf_clight_program", [
        ("print_Clight", f"{rec}.print_Clight"), ("SimplLocals.transf_program", f"{R1}.RowP1.SimplLocals.transf_program"),
        ("transf_cminor_program", "transf_cminor_program_at rtlgen rtl")])
    return f"""(* Generated by audit/bridge/certify/params/functorize.py remaining {params} {export}.
   The one obligation left of the compilation equation at the row {export} after chunks 1 and 2
   of the functor (audit/bridge/certify/params/functorize.py; audit/bridge/certify/README.md,
   "The compilation equation: the method"). *)

From compcert Require Import Coqlib Errors AST Compiler.
From compcert Require Clight Cminor CminorSel RTL Asm Cshmgen Cminorgen RTLgen Allocation Linearize.
From compcert Require Cminortyping.
From LeanCodegenParams Require Import WfFunction.
From LeanCodegenParams Require Recorded_{params} {export} {R1} {R2}.

(** [transf_clight_program] (driver/Compiler.v:156) and [transf_cminor_program] (:149), the
    same text with SimplLocals and Selection taken from the functors of chunks 1 and 2 at the
    row's values ({R1}.RowP1, {R2}.RowP2; at Stock they are CompCert's, CompCertP1Stock.v and
    CompCertP2Stock.v), the printers at the record's (they return [tt]; [print] discards
    them), and the passes from RTLgen on as arguments: [rtlgen] for [RTLgen.transl_program] and
    [rtl] for [transf_rtl_program] (:120). *)
Definition transf_cminor_program_at (rtlgen : CminorSel.program -> res RTL.program)
    (rtl : RTL.program -> res Asm.program) (p : Cminor.program) : res Asm.program :=
{cminor}

Definition transf_clight_program_at (rtlgen : CminorSel.program -> res RTL.program)
    (rtl : RTL.program -> res Asm.program) (p : Clight.program) : res Asm.program :=
{clight}

(** THE REMAINING OBLIGATION at {export}: the passes from RTLgen on send the row's CminorSel
    program ({R2}.cminorsel_out, the output of passes 1-4 at the row) to an Asm program.
    Written here with CompCert's own [RTLgen.transl_program] and [transf_rtl_program]. These
    read the Parameters as opaque constants: the oracles [RTLgen.more_likely] (RTLgen.v:542),
    [Allocation.regalloc] (Allocation.v:1355) and [Linearize.enumerate_aux] (Linearize.v:97),
    and the other Parameters of CompilerParams.v that these files read (Compopts' flags,
    Archi.win64, Inlining's three, the printers; the Print Assumptions of
    [equation_at_row_of_rtlgen_on] below lists them). No proof computes an opaque Parameter, so
    at those constants the statement cannot be proved. It is a Definition: not an axiom, not a
    Parameter, and nothing assumes it.
    Method (i) proves the same text, with [RTLgen.transl_program], [transf_rtl_program] and
    every file they read taken from the functor of chunks 3-6 at R (the record
    Recorded_{params} with the three oracles defined from the record), by vm_compute. The fourth
    oracle, [Selection.if_conversion_heuristic], belongs to chunk 2 and is settled at the row
    ({R2}.selection_at_row and selection_at_row_true). *)
Definition rtlgen_on_at_row : Prop :=
  exists tp : Asm.program,
    (RTLgen.transl_program {R2}.cminorsel_out @@@ transf_rtl_program) = OK tp.

(** With passes 1-4 proved at the row ({R1}.simpl_locals_at_row, {R2}.cshmgen_at_row,
    {R2}.cminorgen_at_row, {R2}.selection_at_row), the equation of the whole compiler at the
    row is the equation of the passes from RTLgen on, for every [rtlgen] and [rtl]. The proof
    rewrites with those four lemmas, pass by pass. (If that fails, it computes passes 1-4 by
    vm_compute, with [rtlgen] and [rtl] left as variables and [cminortyping_unstick] for
    Selection's type inference, as in Row2; the log names the way taken.) *)
Theorem transf_clight_program_at_row :
  forall (rtlgen : CminorSel.program -> res RTL.program) (rtl : RTL.program -> res Asm.program)
         (tp : Asm.program),
  (rtlgen {R2}.cminorsel_out @@@ rtl) = OK tp ->
  transf_clight_program_at rtlgen rtl {export}.prog = OK tp.
Proof.
  intros rtlgen rtl tp H.
  first
    [ unfold transf_clight_program_at, transf_cminor_program_at, Compiler.apply_partial,
        Compiler.apply_total, Compiler.print, Compiler.time;
      cbv beta iota zeta; rewrite {R1}.simpl_locals_at_row;
      cbv beta iota zeta; rewrite {R2}.cshmgen_at_row;
      cbv beta iota zeta; rewrite {R2}.cminorgen_at_row;
      cbv beta iota zeta; rewrite {R2}.selection_at_row;
      idtac "transf_clight_program_at_row: the four row lemmas rewrote";
      cbv beta iota zeta; exact H
    | idtac "transf_clight_program_at_row: by vm_compute";
      revert H; time (vm_compute; cminortyping_unstick); intro H; exact H ].
Qed.

(** The obligation, once proved, gives the equation at the row: here at CompCert's own
    [RTLgen.transl_program] and [transf_rtl_program]; under method (i) at chunks 3-6's. *)
Corollary equation_at_row_of_rtlgen_on :
  rtlgen_on_at_row ->
  exists tp, transf_clight_program_at RTLgen.transl_program transf_rtl_program {export}.prog = OK tp.
Proof.
  intros [tp H]. exists tp. exact (transf_clight_program_at_row _ _ tp H).
Qed.

Check RTLgen.more_likely.
Check Allocation.regalloc.
Check Linearize.enumerate_aux.
Print Assumptions transf_clight_program_at_row.
Print Assumptions equation_at_row_of_rtlgen_on.
"""

def row3(params, export):
    """Chunk 3's row file: RTLgen (the functor CompCertP3.Make) after Row2's Selection, at the
    row's [more_likely] table (Oracles_PARAMS.v, record-params.py oracles), and the forward
    simulation from the row's Clight program to its RTL program."""
    P = "RowP3"
    R2 = f"Row2_{params}"
    empty = "{| AST.prog_defs := nil; AST.prog_public := nil; AST.prog_main := 1%positive |}"
    return f"""(* Generated by audit/bridge/certify/params/functorize.py row 3 {params} {export}.
   Pass 5 of transf_clight_program at one row, after {R2}.v's Selection: RTLgen, the functor
   CompCertP3.Make at [{params}_more_likely] (Oracles_{params}.v: the answers that ccomp-cert's
   RTLgen.more_likely gave at this row, keyed by CompilerParams.more_likely_key).  This is
   Make(Row)'s RTLgen, not CompCert's [RTLgen.transl_program] with its Parameter: the two are
   connected only at Stock (CompCertP3Stock.v, by reflexivity). *)

From Stdlib Require Import ZArith List Bool.
From compcert Require Import Coqlib Errors AST Smallstep.
From compcert Require Clight CminorSel RTL.
From LeanCodegenParams Require Import CompilerParams Oracles_{params} WfFunction.
From LeanCodegenParams Require CompCertP3 {export} {R2}.

Module {P} := CompCertP3.Make {params}_more_likely.

(** [vm_compute] stops at each of Selection's calls of [Cminortyping.S.solve_constraints], a
    [Function] by well-founded recursion whose termination proof is opaque ({R2}.selection_ok),
    and a computation over the stuck program repeats itself in each branch of each stuck match
    ([more_likely_keys_at_row] by [vm_compute] alone runs 818 s to 26 GiB before it is
    stopped). So each lemma below names the program [p] ([remember]), computes [p]'s equation
    alone, computes each stuck call in it by WfFunction.wf_value at fuel 1000 (as
    [cminortyping_unstick] does in a goal, here in the hypothesis), and only then computes on the
    closed program. *)
Ltac cminortyping_unstick_in H :=
  repeat match type of H with
  | context [Cminortyping.S.solve_constraints_terminate ?e] =>
      let w := eval vm_compute in
        (Recdef.iter _ 1000 Cminortyping.S.solve_constraints_F Cminortyping.S.solve_constraints e) in
      let W := fresh "WF" in
      assert (W : Cminortyping.S.solve_constraints e = w)
        by (apply (wf_value _ _ Cminortyping.S.solve_constraints_F Cminortyping.S.solve_constraints
                     cminortyping_solve_constraints_term 1000 e w); intro; vm_compute; reflexivity);
      vm_compute in W; rewrite W in H; clear W; vm_compute in H
  end.

Ltac closed_cminorsel :=
  let p := fresh "p" in
  let Hp := fresh "Hp" in
  remember {R2}.cminorsel_out as p eqn:Hp;
  time (vm_compute in Hp; cminortyping_unstick_in Hp);
  subst p.

(** RTLgen calls [more_likely] once at each [Sifthenelse] of a function body
    (backend/RTLgen.v:603).  At this row each such call's key is in the table, so no call takes
    the default answer, and there are as many as ccomp-cert's calls. *)
Lemma more_likely_keys_at_row :
  forallb (fun k => existsb (fun e => Z.eqb (fst e) k) {params}_more_likely.more_likely_answers)
          (program_ifs_keys {R2}.cminorsel_out) = true.
Proof. closed_cminorsel. Time (vm_compute; reflexivity). Qed.

Lemma more_likely_calls_at_row :
  List.length (program_ifs_keys {R2}.cminorsel_out) = {params}_more_likely.more_likely_calls.
Proof. closed_cminorsel. Time (vm_compute; reflexivity). Qed.

Definition rtl_out : RTL.program :=
  match {P}.RTLgen.transl_program {R2}.cminorsel_out with OK p => p | Error _ => {empty} end.

Lemma rtlgen_ok :
  match {P}.RTLgen.transl_program {R2}.cminorsel_out with OK _ => True | Error _ => False end.
Proof. closed_cminorsel. Time (vm_compute; exact I). Qed.

(** RTLgen (pass 5) at the row, at the recorded [more_likely]. *)
Lemma rtlgen_at_row : {P}.RTLgen.transl_program {R2}.cminorsel_out = OK rtl_out.
Proof.
  pose proof rtlgen_ok as H. unfold rtl_out.
  destruct ({P}.RTLgen.transl_program {R2}.cminorsel_out); [reflexivity | destruct H].
Qed.

(** The row's Clight program (semantics1) to its RTL program: {R2}.cminorsel_correct_at_row and
    RTLgenproof's [transf_program_correct], proved inside the functor for every [more_likely],
    applied at the row's.  This is one row's program and the first five passes. *)
Theorem rtl_correct_at_row :
  forward_simulation (Clight.semantics1 {export}.prog) (RTL.semantics rtl_out).
Proof.
  eapply compose_forward_simulations. exact {R2}.cminorsel_correct_at_row.
  exact ({P}.RTLgenproof.transf_program_correct _ _ ({P}.RTLgenproof.transf_program_match _ _ rtlgen_at_row)).
Qed.

Print Assumptions more_likely_keys_at_row.
Print Assumptions rtlgen_at_row.
Print Assumptions rtl_correct_at_row.
Print Assumptions {P}.RTLgen.transl_program.
"""


def row(chunk, params, export):
    if CHUNKS[chunk]["row"] != "simpl_locals":
        raise Refused(f"no row file for chunk {chunk}")
    P = f"RowP{chunk}"
    return f"""(* Generated by audit/bridge/certify/params/functorize.py row {chunk} {params} {export}.
   The chunk's passes at one row: [{export}.prog] is the row's Clight program as ccomp-cert
   exported it (-export-clight), and [{params}] holds the values recorded from the same
   compilation (record-params.py rocq). *)

From compcert Require Import Coqlib Errors AST Ctypes Clight Smallstep.
From compcert Require Cshmgen Cminorgen.
From LeanCodegenParams Require Import CompilerParams Recorded_{params}.
From LeanCodegenParams Require CompCertP{chunk} {export}.

Module {P} := CompCertP{chunk}.Make {params}.

(** The output of SimplLocals at the row, at the recorded values (the row's program if it fails). *)
Definition simpl_locals_out : Clight.program :=
  match {P}.SimplLocals.transf_program {export}.prog with OK p => p | Error _ => {export}.prog end.

(** SimplLocals, the first pass of transf_clight_program, does not fail at the row: computed by
    vm_compute at the recorded values. *)
Lemma simpl_locals_ok :
  match {P}.SimplLocals.transf_program {export}.prog with OK _ => True | Error _ => False end.
Proof. Time (vm_compute; exact I). Qed.

(** SimplLocals at the recorded values sends the row's Clight program to [simpl_locals_out]. This
    is one row's program and one pass. *)
Lemma simpl_locals_at_row :
  {P}.SimplLocals.transf_program {export}.prog = OK simpl_locals_out.
Proof.
  pose proof simpl_locals_ok as H. unfold simpl_locals_out.
  destruct ({P}.SimplLocals.transf_program {export}.prog); [reflexivity | destruct H].
Qed.

(** Its forward simulation at the row: SimplLocalsproof's [transf_program_correct] and
    [match_transf_program], proved inside the functor for every parameter value, applied at the
    recorded ones. *)
Theorem simpl_locals_correct_at_row :
  forward_simulation (Clight.semantics1 {export}.prog) (Clight.semantics2 simpl_locals_out).
Proof.
  exact ({P}.SimplLocalsproof.transf_program_correct _ _
           ({P}.SimplLocalsproof.match_transf_program _ _ simpl_locals_at_row)).
Qed.

(** Cshmgen and Cminorgen (passes 2 and 3; they read no Parameter) compute to OK on it. *)
Lemma cminor_at_row :
  match Cshmgen.transl_program simpl_locals_out with
  | OK p => match Cminorgen.transl_program p with OK _ => True | Error _ => False end
  | Error _ => False
  end.
Proof. Time (vm_compute; exact I). Qed.

Print Assumptions simpl_locals_at_row.
Print Assumptions cminor_at_row.
Print Assumptions simpl_locals_correct_at_row.
Print Assumptions {P}.SimplLocals.transf_program.
"""


def main(argv):
    try:
        if argv[1:] == ["--chunks"]:
            for c, spec in CHUNKS.items():
                for f, pin in spec["files"]:
                    print(f"{c} {f} {pin}")
            return 0
        if len(argv) == 5 and argv[1] == "gen":
            text, report, used = gen(argv[2], argv[3])
            with open(argv[4], "w", encoding="utf-8") as fh:
                fh.write(text)
            for r in report:
                print(f"functorize: {r}")
            print(f"functorize: chunk {argv[3]} reads {len(used)} Parameters: {' '.join(used)}; {argv[4]} "
                  f"({text.count(chr(10))} lines)")
            return 0
        if len(argv) == 4 and argv[1] == "transparent":
            for r in transparent(argv[2], argv[3]):
                print(f"functorize: {r}")
            return 0
        if len(argv) == 3 and argv[1] == "stock":
            sys.stdout.write(stock(argv[2]))
            return 0
        if len(argv) == 6 and argv[1] == "row" and argv[2] == "2":
            sys.stdout.write(row2(argv[3], argv[4], argv[5]))
            return 0
        if len(argv) == 5 and argv[1] == "row" and argv[2] == "3":
            sys.stdout.write(row3(argv[3], argv[4]))
            return 0
        if len(argv) == 5 and argv[1] == "row" and argv[2] == "1":
            sys.stdout.write(row(argv[2], argv[3], argv[4]))
            return 0
        if len(argv) == 5 and argv[1] == "remaining":
            sys.stdout.write(remaining(argv[2], argv[3], argv[4]))
            return 0
    except Refused as e:
        print(f"functorize: refused: {e}", file=sys.stderr)
        return 1
    print("usage:\n" + "\n".join(__doc__.strip().splitlines()[3:11]), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
