#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regressions of audit/bridge/certify/params/functorize.py:

    python3 audit/bridge/certify/tests/check_functorize.py

No Rocq and no CompCert text: a scratch tree with two small Rocq files written here
(backend/Toy.v, a program file with a Parameter `knob`, and backend/Toyproof.v, a file that
Requires it), registered as a chunk "T" with their sha256 pins, and `knob` as a table Parameter
(the field optim_CSE of CompilerParams.v). It runs `gen` on the chunk and checks the split of a
repeated Section: what is repeated inside the functor and what stays the
installed module's constant. Cases:
  keep-type: a parameter-free Inductive of a hit Section (`shape`) and a term-defined constant
    over it (`plain`) stay CompCert's: not repeated, listed as kept;
  keep-outside: a top-level Inductive (`color`) is not repeated;
  repeat-param: the Definition that reads the Parameter (`pick`) is repeated, with
    `PARAMS.optim_CSE`; the Section's Variable and Context are repeated;
  repeat-local: a Definition that names a Variable of the Section (`offset`) is repeated;
  repeat-implicit: a Definition whose only use of the Context binder is implicit (`twice`) is kept
    (the repeated text's references re-resolve the instance; see the rule in functorize.py);
  repeat-generated: a Record (`box`) whose field name the file uses as a generated hypothesis
    name (`box_ok0`) is repeated, reported, and listed as a new type of the functor;
  repeat-local-decl: a `Local Definition` is repeated;
  repeat-dependent: a kept-looking Definition that names a repeated one (`uses_pick`) is repeated;
  nested-kept: a nested Section that names nothing repeated or local is kept whole;
  nested-split: a nested Section with a hit is split, its own Variable repeated;
  wf-group: a `Function ... {measure ...}` and its termination proof are one block (kept whole,
    or repeated whole when it reads the Parameter: `count_knob` with its Proof and Defined);
  proof-file: in Toyproof.v, a top-level Lemma about `flip` is not repeated; in the hit Section
    a Lemma about `pick` is repeated, and so is one about `flip` (a statement is never kept
    inside a repeated Section: its proof script may use a Section hypothesis without naming it);
  local-binders and generated-from: the helpers on single sentences;
 deps: a chunk "U" whose deps are ["T"] instantiates T's functor inside Make and
    imports its repeated file (Import CT.Toy.); scope: a short name that T repeated, in a file
    that does not Require Toy, is not a hit; params-order: Params<N> in CompilerParams.v's order
    (inlining_info before inlining_analysis, whose type names it); self-names: an Inductive's
    own names (a constructor argument of its own type) are not forward references, a
    Definition's are; generated-from-globals: a digit-suffixed use that is a global of the file
    (`ntop1`) is not a generated hypothesis name; row-3: `row 3` instantiates CompCertP3.Make at
    the oracle module of Oracles_<PARAMS>.v and states the RTLgen equation and the simulation
    from the row's Clight program, after Row2's, each computation on the CminorSel program
    after its Cminortyping calls are computed in the hypothesis of `closed_cminorsel` (without
    it Row3 ran 818 s to 26 GiB); nested-module: in a
    file that Require Exports Toy, a binder `flip` used before the file's own `Module Inner`
    defines a `flip` is not written as an imported name (a nested module's names are not file
    names: backend/ValueDomain.v:1246's `ge`); file-names-nested: `file_names` maps `flip` to
    Toy, not to the nested module; export-closure: the modules an Import brings with it;
    reimport: after `Import <the file's module>` the functor's repeated module of its Require
    Export is imported again (backend/Conventions.v's Conventions1); chunk4-links: no Stock
    link for a kept name (Conventions1.loc_result reads no Parameter).
  repeat-generated-top: a top-level Record (`cell`) that names no
    Parameter is repeated when the file names a hypothesis generated from one of its fields
    (`cell_ok0`; backend/Deadcodeproof.v's `ma_memval0`), and reported; generated-bound: a
    top-level Record (`pane`) whose field name appears digit-suffixed only as a name the text binds
    itself (`eqn:pane_ok1`, `fix pane_ok2`) is not; record-fields: the field names of a Record
    sentence (a field type with braces and semicolons inside); link-uses: `stock` proves a link of
    link_uses by unfolding both sides and rewriting with the earlier links it names, the others by
    reflexivity, and refuses a link_uses entry that names a link that is not before it;
    chunk4-uses: the link_uses of chunk 4; chunk7-unlinked and chunk5-unlinked:
    no Stock link for chunk 5's Constprop, CSE and Deadcode (they compute with the lattices and
    solvers the functor applies anew, new inductive types), with the reason in the Stock file,
    and none for chunk 7's functions, which run them; link-kernel: chunk 6's Debugvar link is
    checked by the kernel (`change_no_check`, then `Qed`); unlinked-refused and
    link-kernel-refused: a name both linked and unlinked, a link_kernel entry that is not a link;
    shadowed-fields: in Toyproof.v,
    which names `cell_ok` as the hypothesis that `destruct` of Toy's Record `cell` gives (CompCert
    names it so: Toy's field is a constant of another file), the functor's copy gets `Local
    Notation cell_ok := cell_ok (only parsing).` after its imports, as Rocq would otherwise avoid
    the repeated field (a constant of a nested module) and name the hypothesis cell_ok0
    (backend/Allocproof.v:2441's `wt_params`, a field of RTLtyping's wt_function); not for a field
    the file does not name (`cell_two`) and not in the Record's own file.
The last line counts the cases; the script exits 1 when one fails.
"""
import hashlib
import importlib.util
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = importlib.util.spec_from_file_location("functorize", os.path.join(HERE, "..", "params", "functorize.py"))
fz = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fz)

TOY = """From Stdlib Require Import List Arith Lia Recdef.

Parameter knob : unit -> bool.

Inductive color : Type := Red | Green.

Class Pal := { pal : color }.

Section PICK.
Variable base : nat.
Context {pl : Pal}.

Inductive shape : Type := Circle (r : nat) | Square.

Definition flip (c : color) : color := match c with Red => Green | Green => Red end.

Definition twice (c : color) : color := flip (flip pal).

Definition pick (n : nat) : color := if knob tt then flip pal else pal.

Definition uses_pick (n : nat) : color := flip (pick n).

Definition offset (n : nat) : nat := n + base.

Definition plain (s : shape) : nat := match s with Circle r => r | Square => 0 end.

Record box : Prop := mk_box { box_ok : True; box_two : True }.

Lemma box_any : box -> True.
Proof. intros H. destruct H. exact box_ok0. Qed.

Local Definition hidden (n : nat) : nat := n.

Section INNER.
Variable k : nat.
Definition inner_add (n : nat) : nat := n + k.
End INNER.

Section INNER2.
Variable k2 : nat.
Definition inner_pick (n : nat) : nat := if knob tt then n else k2.
End INNER2.

Function count (n : nat) {measure (fun x => x) n} : nat :=
  match n with 0 => 0 | S m => count m end.
Proof. intros. lia. Defined.

Function count_knob (n : nat) {measure (fun x => x) n} : nat :=
  match n with 0 => 0 | S m => if knob tt then count_knob m else 0 end.
Proof. intros; lia. intros; lia. Defined.

End PICK.

Record cell : Prop := mk_cell { cell_ok : True; cell_two : True }.

Lemma cell_any : cell -> True.
Proof. intros H. destruct H. exact cell_ok0. Qed.

Record pane : Prop := mk_pane { pane_ok : True }.

Lemma pane_any : forall n : nat, n = n.
Proof. intros n. destruct n eqn:pane_ok1; reflexivity. Qed.

Definition pane_fix := fix pane_ok2 (n : nat) : nat := match n with 0 => 0 | S m => pane_ok2 m end.
"""

TOYPROOF = """From Stdlib Require Import List.
Require Import Toy.

Lemma flip_twice : forall c, flip (flip c) = c.
Proof. destruct c; reflexivity. Qed.

Section PROOFS.
Context {pl : Pal}.

Lemma pick_color : forall n, pick n = pick n.
Proof. reflexivity. Qed.

Lemma flip_flip : forall c, flip (flip c) = c.
Proof. destruct c; reflexivity. Qed.

End PROOFS.

Lemma cell_use : cell -> True.
Proof. intros H. destruct H. exact cell_ok. Qed.
"""

TOYUSE = """Require Import Toy.

Parameter dial_info : Type.
Parameter dial : nat -> dial_info.

Definition again (n : nat) : color := pick n.

Definition dialed (n : nat) : dial_info := dial n.

Definition plainer (c : color) : color := c.
"""

# A binder named like a definition of the file's own nested module, and an export
TOYEXP = """Require Export Toy.

Definition early (flip : nat) : nat := if knob tt then flip else 0.

Module Inner.
Definition flip := 0.
End Inner.
"""

# A Require Import after the first definition (imported in place), and one
# whose module defines a name of the file (refused)
TOYLATE = """Require Import Toy.

Definition late_pick (n : nat) : color := pick n.

Require Import Errors.

Definition later_pick (n : nat) : color := pick n.
"""

TOYCLASH = """Require Import Toy.

Definition early := 0.

Require Import Toyexp.
"""

# no Require of Toy: its short name `pick` (a binder here) is not Toy's
STRANGER = """Definition stranger (pick : nat) : nat := pick.
"""

passed = failed = 0


def check(name, ok, detail=""):
    global passed, failed
    if ok:
        passed += 1
        print(f"PASS {name}")
    else:
        failed += 1
        print(f"FAIL {name}: {detail}")


def module_text(text, base):
    a = text.index(f"Module {base}.\n")
    return text[a:text.index(f"End {base}.\n", a)]


def main():
    tmp = tempfile.mkdtemp(prefix="check_functorize.")
    os.makedirs(os.path.join(tmp, "backend"))
    # empty stand-ins on the load path for the compcert modules that CompilerParams.v imports
    # (gen reads only their location, as `Import compcert.<dir>.<M>` inside Params<CHUNK>)
    for d, mods in (("lib", ["Coqlib", "Maps"]), ("common", ["AST", "Errors", "Switch"])):
        os.makedirs(os.path.join(tmp, d), exist_ok=True)
        for m in mods:
            open(os.path.join(tmp, d, m + ".v"), "w").close()
    files = []
    for name, body in (("backend/Toy.v", TOY), ("backend/Toyproof.v", TOYPROOF)):
        with open(os.path.join(tmp, name), "w", encoding="utf-8") as fh:
            fh.write(body)
        files.append((name, hashlib.sha256(body.encode()).hexdigest()))
    fz.CHUNKS["T"] = {"files": files, "links": ["Toy.pick"], "row": "toy"}
    fz.PARAMETERS[("backend/Toy.v", "knob")] = "optim_CSE"
    text, report, used = fz.gen(tmp, "T")
    toy, proof = module_text(text, "Toy"), module_text(text, "Toyproof")
    rep = "\n".join(report)
    kept_line = next((r for r in report if r.startswith("backend/Toy.v: kept as CompCert's inside")), "")
    check("reads", used == ["optim_CSE"], used)
    check("keep-type", "Inductive shape" not in toy and "Definition plain" not in toy
          and " shape" in kept_line and " plain" in kept_line, kept_line)
    check("keep-outside", "Inductive color" not in toy and "Class Pal" not in toy, toy[:300])
    check("repeat-param", "Definition pick (n : nat) : color := if PARAMS.optim_CSE tt then flip pal else pal."
          in toy and "Variable base : nat." in toy and "Context {pl : Pal}." in toy, toy)
    check("repeat-local", "Definition offset" in toy, toy)
    check("repeat-implicit", "Definition twice" not in toy and " twice" in kept_line, kept_line)
    check("repeat-generated", "Record box" in toy and "Lemma box_any" in toy
          and "backend/Toy.v: repeated, as the text names a hypothesis generated from them: "
              "box_ok" in rep and "box (Toy.v)" in rep, rep)
    gen_line = next((r for r in report if r.startswith("backend/Toy.v: repeated, as the text names")), "")
    check("repeat-generated-top", "Record cell : Prop := mk_cell" in toy and "Lemma cell_any" in toy
          and gen_line.split(": ", 2)[2].split() == ["box_ok", "cell_ok"] and "cell (Toy.v)" in rep, (gen_line, rep))
    check("generated-bound", "Record pane" not in toy and "Lemma pane_any" not in toy and "pane_fix" not in toy
          and "pane (Toy.v)" not in rep
          and fz.generated_from({"BC", "join"}, "destruct b eqn:BC1. exact (fix join2 n := n). apply BC1.") == set()
          and fz.generated_from({"BC"}, "destruct b eqn:E. apply BC1.") == {"BC"}, (gen_line, toy))
    check("record-fields", fz.record_fields(
              "Record magree (m1 m2: mem) (P: locset) : Prop := mk_magree { ma_perm: forall b, P b; "
              "ma_memval: { x : nat | x = 0 /\\ True }; ma_nextblock :> nat }.") == {"ma_perm", "ma_memval", "ma_nextblock"}
          and fz.record_fields("Record r := { a : nat; b : { n : nat & n = n } }.") == {"a", "b"}
          and fz.record_fields("Inductive t := A.") == set())
    check("repeat-local-decl", "Local Definition hidden" in toy, toy)
    check("repeat-dependent", "Definition uses_pick" in toy, toy)
    check("nested-kept", "Section INNER." not in toy and "Section:INNER" in kept_line, kept_line)
    check("nested-split", "Section INNER2." in toy and "Variable k2 : nat." in toy
          and "if PARAMS.optim_CSE tt then n else k2" in toy and "End INNER2." in toy, toy)
    check("wf-group", "Function count (n" not in toy and " count" in kept_line
          and "Function count_knob" in toy and "Proof. intros; lia. intros; lia. Defined." in toy
          and "Proof. intros. lia. Defined." not in toy, toy)
    check("section-frame", "Section PICK." in toy and "End PICK." in toy, toy)
    shadow_line = next((r for r in report if r.startswith("backend/Toyproof.v: fields of a Record")), "")
    check("shadowed-fields", "Import compcert.backend.Toyproof.\nLocal Notation cell_ok := cell_ok (only parsing).\n" in proof
          and "Lemma cell_use" in proof and "Local Notation" not in toy
          and shadow_line.endswith(": cell_ok") and "cell_two" not in proof.split("Lemma cell_use")[0],
          (shadow_line, proof[:500]))
    check("proof-file", "Lemma pick_color" in proof and "Lemma flip_flip" in proof
          and "Lemma flip_twice" not in proof and "Import Toy." in proof, proof)
    check("local-binders", fz.local_binders("Variable defmap: PTree.t globdef.") == {"defmap"}
          and fz.local_binders("Context {hf: helper_functions}.") == {"hf"}
          and fz.local_binders("Variables a b : nat.") == {"a", "b"}
          and fz.local_binders("Hypothesis TRANSF: match_prog prog tprog.") == {"TRANSF"}
          and fz.local_binders("Let ge := Genv.globalenv prog.") == {"ge"}
          and fz.local_binders("Context (x y : nat) {z : nat}.") == {"x", "y", "z"})
    check("generated-from", fz.generated_from({"me_vars", "me_temps", "x"}, "destruct H. apply me_vars0; auto.")
          == {"me_vars"} and fz.generated_from({"id"}, "Definition id_x := 1.") == set())
    # A chunk with deps (chunk "U" on "T"), the scope of a short name, the order of
    # Params<N>, a defining sentence's own names, and file globals in the digit-suffix rule
    files_u = []
    for name, body in (("backend/Toyuse.v", TOYUSE), ("backend/Stranger.v", STRANGER)):
        with open(os.path.join(tmp, name), "w", encoding="utf-8") as fh:
            fh.write(body)
        files_u.append((name, hashlib.sha256(body.encode()).hexdigest()))
    fz.CHUNKS["U"] = {"files": files_u, "links": ["Toyuse.again"], "row": "toy", "deps": ["T"]}
    fz.PARAMETERS[("backend/Toyuse.v", "dial")] = "inlining_analysis"
    fz.PARAMETERS[("backend/Toyuse.v", "dial_info")] = "inlining_info"
    text_u, report_u, used_u = fz.gen(tmp, "U")
    use = module_text(text_u, "Toyuse")
    rep_u = "\n".join(report_u)
    check("deps", "Module CT := CompCertPT.Make PARAMS.\nImport CT." in text_u
          and "From LeanCodegenParams Require CompCertPT." in text_u and "Import CT.Toy." in use
          and "Definition again (n : nat) : color := pick n." in use
          and used_u == ["inlining_analysis", "inlining_info", "optim_CSE"], (used_u, use))
    # A dep that a later dep has among its own deps is that dep's
    # module, so the chunk has one instance of it (chunk 7's own C4 made C4.Asm.semantics another
    # inductive than C6's Asmgenproof is about); the real chunk 7 takes C4 from C6
    fz.CHUNKS["DA"] = {"files": []}
    fz.CHUNKS["DB"] = {"files": [], "deps": ["DA"]}
    lines_ab = fz.dep_lines(["DA", "DB"])
    check("deps-alias", lines_ab == ["Module CDB := CompCertPDB.Make PARAMS.", "Import CDB.",
                                     "Module CDA := CDB.CDA.", "Import CDA."], lines_ab)
    lines_7 = fz.dep_lines(fz.CHUNKS["7"]["deps"])
    check("deps-alias-chunk7", lines_7 == [x for d in "12356" for x in (f"Module C{d} := CompCertP{d}.Make PARAMS.", f"Import C{d}.")]
          + ["Module C4 := C6.C4.", "Import C4."]
          and fz.dep_lines(fz.CHUNKS["5"]["deps"]) == ["Module C4 := CompCertP4.Make PARAMS.", "Import C4."], lines_7)
    del fz.CHUNKS["DA"], fz.CHUNKS["DB"]
    check("scope", "backend/Stranger.v: 0 defining blocks repeated" in rep_u
          and "Module Stranger." not in text_u.split("Module Make")[1].split("Module Toyuse.")[0], rep_u)
    sig = text_u[text_u.index("Module Type ParamsU."):text_u.index("End ParamsU.")]
    check("params-order", sig.index("Parameter inlining_info") < sig.index("Parameter inlining_analysis")
          and "Parameter optim_CSE" in sig, sig)
    check("self-names", "instruction" in fz.self_names("Inductive instruction : Type := Lgoto (i : instruction).")
          and fz.self_names("Definition step (n : nat) : nat := step0 n.") == set())
    t = "Definition ntop1 (v : nat) := v. Lemma l : True. Proof. pose ntop1. pose uns0. exact I. Qed."
    fz.FILE_GLOBALS.clear()
    fz.FILE_GLOBALS[id(t)] = {"ntop1", "l"}
    check("generated-from-globals", fz.generated_from({"ntop", "uns"}, t) == {"uns"})
    r3 = fz.row3("Px", "PxWrap")
    check("row-3", "From LeanCodegenParams Require Import CompilerParams Oracles_Px WfFunction." in r3
          and "Module RowP3 := CompCertP3.Make Px_more_likely." in r3
          and "(program_ifs_keys Row2_Px.cminorsel_out) = true." in r3
          and "Lemma rtlgen_at_row : RowP3.RTLgen.transl_program Row2_Px.cminorsel_out = OK rtl_out." in r3
          and "forward_simulation (Clight.semantics1 PxWrap.prog) (RTL.semantics rtl_out)." in r3
          and "exact Row2_Px.cminorsel_correct_at_row." in r3
          and r3.count("Proof. closed_cminorsel. Time (vm_compute;") == 3
          and "remember Row2_Px.cminorsel_out as p eqn:Hp;" in r3
          and "cminortyping_solve_constraints_term 1000 e w" in r3
          and "not CompCert's [RTLgen.transl_program] with its Parameter" in r3
          and "Admitted" not in r3 and "admit" not in r3, r3)
    # Nested modules, the export closure, the re-import
    name = "backend/Toyexp.v"
    with open(os.path.join(tmp, name), "w", encoding="utf-8") as fh:
        fh.write(TOYEXP)
    fz.CHUNKS["V"] = {"files": [(name, hashlib.sha256(TOYEXP.encode()).hexdigest())],
                      "links": ["Toyexp.early"], "row": "toy", "deps": ["T"]}
    text_v, report_v, used_v = fz.gen(tmp, "V")
    exp = module_text(text_v, "Toyexp")
    rep_v = "\n".join(report_v)
    check("nested-module", "Definition early (flip : nat) : nat := if PARAMS.optim_CSE tt then flip else 0."
          in exp and "used before" not in rep_v and "Definition flip := 0." not in exp, (rep_v, exp))
    names = fz.file_names(tmp, "compcert.backend.Toyexp")
    check("file-names-nested", names.get("flip") == "compcert.backend.Toy"
          and names.get("early") == "compcert.backend.Toyexp", names)
    check("export-closure", fz.export_closure(tmp, "compcert.backend.Toyexp") == ["compcert.backend.Toy"]
          and fz.export_closure(tmp, "compcert.backend.Toy") == [])
    check("reimport", "Export compcert.backend.Toy.\nExport CT.Toy.\nImport compcert.backend.Toyexp.\nImport CT.Toy.\n"
          in exp, exp[:400])
    check("chunk4-links", "Conventions1.loc_result" not in fz.CHUNKS["4"]["links"]
          and "Conventions1.is_callee_save" in fz.CHUNKS["4"]["links"])
    # A link proved by unfolding and rewriting with earlier links (link_uses)
    fz.CHUNKS["W"] = {"files": files, "links": ["Toy.flip", "Toy.pick"], "row": "toy",
                      "link_uses": {"Toy.pick": ["Toy.flip"]}}
    st = fz.stock("W")
    check("link-uses", "Lemma stock_Toy_pick : StockPW.Toy.pick = compcert.backend.Toy.pick.\n"
          "Proof. unfold StockPW.Toy.pick, compcert.backend.Toy.pick. rewrite ?stock_Toy_flip. reflexivity. Qed." in st
          and "Lemma stock_Toy_flip : StockPW.Toy.flip = compcert.backend.Toy.flip.\nProof. reflexivity. Qed." in st
          and st.count("reflexivity. Qed.") == 2, st)
    fz.CHUNKS["W"]["link_uses"] = {"Toy.flip": ["Toy.pick"]}
    try:
        fz.stock("W")
        err = None
    except fz.Refused as e:
        err = str(e)
    check("link-uses-order", err == "chunk W: Toy.flip's link_uses name a link that is not before it", err)
    check("chunk4-uses", fz.CHUNKS["4"]["link_uses"] == {"Conventions1.destroyed_at_call": ["Conventions1.is_callee_save"]}
          and all(u in fz.CHUNKS["4"]["links"][:fz.CHUNKS["4"]["links"].index("Conventions1.destroyed_at_call")]
                  for u in fz.CHUNKS["4"]["link_uses"]["Conventions1.destroyed_at_call"]))
    # No link for a function that computes with a type the functor makes anew
    # (Diag5.v: chunk 5's Constprop, CSE and Deadcode), and none for chunk 7's, which run them;
    # Debugvar's link is checked by the kernel at Qed (Diag6.v: the unifier did not end in 120 s)
    check("chunk7-unlinked", fz.CHUNKS["7"]["links"] == [] and not fz.CHUNKS["7"].get("link_uses")
          and sorted(fz.CHUNKS["7"].get("unlinked", {})) == ["Compiler.transf_clight_program", "Compiler.transf_cminor_program",
                                                     "Compiler.transf_rtl_program"])
    st5 = fz.stock("5")
    check("chunk5-unlinked", fz.CHUNKS["5"]["links"] == ["Tailcall.transf_program", "Inlining.transf_program"]
          and sorted(fz.CHUNKS["5"].get("unlinked", {})) == ["CSE.transf_program", "Constprop.transf_program", "Deadcode.transf_program"]
          and "Lemma stock_Constprop" not in st5 and st5.count("Lemma stock_") == 2
          and "(** No link for [Constprop.transf_program]:\n    it computes with the functor's own ValueDomain.AE, VA and DS." in st5
          and "the functor's linked functions are CompCert's" in st5
          and "the functor's linked" not in fz.stock("4"), st5)
    check("link-kernel", fz.CHUNKS["6"].get("link_kernel") == ["Debugvar.transf_program"]
          and "Lemma stock_Debugvar_transf_program : StockP6.Debugvar.transf_program = compcert.backend.Debugvar.transf_program.\n"
          "Proof. match goal with |- @eq ?T _ ?b => change_no_check (@eq T b b) end. reflexivity. Qed." in fz.stock("6")
          and fz.stock("6").count("change_no_check") == 1)
    for spec, msg in (({"links": ["Toy.flip"], "unlinked": {"Toy.flip": "x"}}, "chunk W: ['Toy.flip'] both linked and unlinked"),
                      ({"links": ["Toy.flip"], "link_kernel": ["Toy.pick"]},
                       "chunk W: link_kernel ['Toy.pick'] not a link, or also in link_uses")):
        fz.CHUNKS["W"] = dict({"files": files, "row": "toy"}, **spec)
        try:
            fz.stock("W")
            err = None
        except fz.Refused as e:
            err = str(e)
        check("unlinked-refused" if "unlinked" in spec else "link-kernel-refused", err == msg, err)
    # A Require Import after the file's first definition is imported in place
    # (backend/RTLgenproof.v:346's `Require Import Errors`: at the head, Errors.OK hid RTLgen.OK in
    # the repeated text before it), and gen refuses one whose module defines a name of the file
    for key, name, body in (("X", "backend/Toylate.v", TOYLATE), ("Y", "backend/Toyclash.v", TOYCLASH)):
        with open(os.path.join(tmp, name), "w", encoding="utf-8") as fh:
            fh.write(body)
        fz.CHUNKS[key] = {"files": [(name, hashlib.sha256(body.encode()).hexdigest())],
                          "links": [], "row": "toy", "deps": ["T"]}
    text_x, report_x, _ = fz.gen(tmp, "X")
    late = module_text(text_x, "Toylate")
    head_x = late.split("Import compcert.backend.Toylate.")[0]
    check("import-in-place", "Errors" not in head_x and "\nImport compcert.common.Errors.\n" in late
          and late.index("Definition late_pick") < late.index("\nImport compcert.common.Errors.\n")
          < late.index("Definition later_pick")
          and "backend/Toylate.v: imported in place, after the first definition: Import compcert.common.Errors."
          in report_x, ("\n".join(report_x), late))
    try:
        fz.gen(tmp, "Y")
        err = None
    except fz.Refused as e:
        err = str(e)
    check("import-in-place-clash", err == "backend/Toyclash.v: its Require Import Toyexp after its first "
          "definition defines ['early'], which the file defines too", err)
    # `transparent` copies a sealed module's text from its
    # `Module` keyword to its `End`, with the header's one opaque `:` written `<:` and nothing else
    # changed, under the file's Requires and settings before it; a `with Module L := LAT` clause
    # neither opens a body nor counts as the seal; the copy is checked against the sealed signature
    toy_seal = ("(* toy *)\nRequire Import Coqlib.\nLocal Unset Elimination Schemes.\n"
                "Module Type SIG.\n  Declare Module L : LT.\n  Parameter f : nat -> nat.\nEnd SIG.\n\n"
                "(* the solver *)\nModule Solver (LAT: LT) (NS: NT): SIG with Module L := LAT.\n"
                "Module L := LAT.\nSection S.\nDefinition f (n : nat) : nat := n.\nEnd S.\nEnd Solver.\n"
                "Module Open (M: LT) <: SIG with Module L := M.\nModule L := M.\nDefinition f (n : nat) := n.\nEnd Open.\n"
                "Definition after := 0.\n")
    copy, k, j, hdr = fz.transparent_copy(toy_seal, "Solver")
    want = ("Module Solver (LAT: LT) (NS: NT)<: SIG with Module L := LAT.\nModule L := LAT.\nSection S.\n"
            "Definition f (n : nat) : nat := n.\nEnd S.\nEnd Solver.")
    check("transparent-copy", copy == want, copy)
    try:
        fz.transparent_copy(toy_seal, "Open")
        err = None
    except fz.Refused as e:
        err = str(e)
    check("transparent-not-sealed", err is not None and "no single opaque" in err, err)
    check("transparent-colon", fz.seal_colon("Module U (M: MAP) : UNIONFIND with Definition elt := M.elt.") == 18
          and fz.seal_colon("Module U (M: MAP) <: UNIONFIND.") is None
          and fz.opens("Module U (M: MAP) : UNIONFIND with Definition elt := M.elt.")
          and not fz.opens("Module DS := Backward_Dataflow_Solver(LEq)(NodeSetBackward)."), "seal_colon/opens")
    os.makedirs(os.path.join(tmp, "trsrc", "backend"), exist_ok=True)
    os.makedirs(os.path.join(tmp, "trsrc", "lib"), exist_ok=True)
    os.makedirs(os.path.join(tmp, "trout"), exist_ok=True)
    saved = dict(fz.SEALED)
    with open(os.path.join(tmp, "trsrc", "backend", "Toyseal.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_seal)
    import hashlib as _h
    fz.SEALED.clear()
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", _h.sha256(toy_seal.encode()).hexdigest(), ["Solver"])
    rep_t = fz.transparent(os.path.join(tmp, "trsrc"), os.path.join(tmp, "trout"))
    out_t = open(os.path.join(tmp, "trout", "TToyseal.v"), encoding="utf-8").read()
    check("transparent-file", "From compcert Require Import Coqlib.\nLocal Unset Elimination Schemes.\n"
          "From compcert Require Import Toyseal.\n" in out_t and want in out_t
          and "Module Check_Solver (LAT: LT) (NS: NT) : SIG with Module L := LAT := Solver LAT NS." in out_t
          and "(* toy *)" not in out_t and "(* the solver *)" not in out_t
          and rep_t[0].startswith("backend/Toyseal.v:10-15: Module Solver"), (rep_t, out_t))
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", "0" * 64, ["Solver"])
    try:
        fz.transparent(os.path.join(tmp, "trsrc"), os.path.join(tmp, "trout"))
        err = None
    except fz.Refused as e:
        err = str(e)
    check("transparent-pin", err is not None and "is not the 3.18 file" in err, err)
    toy_late = toy_seal.replace("Definition f (n : nat) : nat := n.\nEnd S.", "Definition f (n : nat) : nat := after.\nEnd S.")
    with open(os.path.join(tmp, "trsrc", "backend", "Toyseal.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_late)
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", _h.sha256(toy_late.encode()).hexdigest(), ["Solver"])
    try:
        fz.transparent(os.path.join(tmp, "trsrc"), os.path.join(tmp, "trout"))
        err = None
    except fz.Refused as e:
        err = str(e)
    check("transparent-later-name", err is not None and "defines after it" in err, err)
    fz.SEALED.clear()
    fz.SEALED.update(saved)
    # TRANSPARENT_USES, a chunk's instance of a sealed module read from its transparent copy
    toy_alloc = ("Require Import Coqlib.\n(* uses the solver *)\nModule DS := Solver(LAT0)(NS0).\n"
                 "Definition analyze (n : nat) : nat := DS.f n.\nDefinition plain2 : nat := 3.\n")
    with open(os.path.join(tmp, "backend", "Toyalloc.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_alloc)
    saved_tu = dict(fz.TRANSPARENT_USES)
    fz.TRANSPARENT_USES.clear()
    fz.TRANSPARENT_USES["backend/Toyalloc.v"] = {"DS": ("TToyseal", "Solver")}
    fz.CHUNKS["V"] = {"files": [("backend/Toyalloc.v", hashlib.sha256(toy_alloc.encode()).hexdigest())],
                      "links": [], "row": "toy"}
    # the instance gets the signature's explicit arguments: `clear implicits` for each
    # Parameter or Axiom with arguments and no implicit binder (f, g_spec), none for g ({A}) or n0
    toy_seal_use = toy_seal.replace("  Parameter f : nat -> nat.\nEnd SIG.",
                                    "  Parameter f : nat -> nat.\n  Parameter g : forall {A : Type}, A -> A.\n"
                                    "  Axiom g_spec : forall A (x : A), g x = x.\n  Parameter n0 : nat.\nEnd SIG.")
    with open(os.path.join(tmp, "backend", "Toyseal.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_seal_use)
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", _h.sha256(toy_seal_use.encode()).hexdigest(), ["Solver"])
    text_v, report_v, _ = fz.gen(tmp, "V")
    mod_v = module_text(text_v, "Toyalloc")
    check("transparent-arguments", "Module DS := TToyseal.Solver(LAT0)(NS0).\nArguments DS.f : clear implicits.\n"
          "Arguments DS.g_spec : clear implicits.\n" in mod_v and mod_v.count("Arguments") == 2
          and fz.signature_arguments(tmp, "TToyseal", "Solver", "DS") == ["Arguments DS.f : clear implicits.",
                                                                          "Arguments DS.g_spec : clear implicits."],
          mod_v)
    toy_set = toy_seal_use.replace("Module Type SIG.", "Set Implicit Arguments.\nModule Type SIG.")
    with open(os.path.join(tmp, "backend", "Toyseal.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_set)
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", _h.sha256(toy_set.encode()).hexdigest(), ["Solver"])
    try:
        fz.signature_arguments(tmp, "TToyseal", "Solver", "DS")
        err = None
    except fz.Refused as e:
        err = str(e)
    check("transparent-arguments-set", err == "backend/Toyseal.v: Module Type SIG is under Set Implicit Arguments", err)
    with open(os.path.join(tmp, "backend", "Toyseal.v"), "w", encoding="utf-8") as fh:
        fh.write(toy_seal_use)
    fz.SEALED["TToyseal"] = ("backend/Toyseal.v", _h.sha256(toy_seal_use.encode()).hexdigest(), ["Solver"])
    check("transparent-use", "Module DS := TToyseal.Solver(LAT0)(NS0)." in mod_v
          and "Definition analyze (n : nat) : nat := DS.f n." in mod_v and "plain2" not in mod_v
          and "From LeanCodegenParams Require TToyseal.\n" in text_v
          and "backend/Toyalloc.v: Module DS is TToyseal.Solver, the transparent copy (TRANSPARENT_USES), 2 Arguments "
          "lines (the signature's explicit arguments)" in report_v,
          (report_v, mod_v))
    fz.TRANSPARENT_USES["backend/Toyalloc.v"] = {"DS": ("TToyseal", "Other")}
    try:
        fz.gen(tmp, "V")
        err = None
    except fz.Refused as e:
        err = str(e)
    check("transparent-use-missing", err == "backend/Toyalloc.v: not one sentence `Module DS := Other(...)` (TRANSPARENT_USES)", err)
    fz.TRANSPARENT_USES.clear()
    fz.TRANSPARENT_USES.update(saved_tu)
    fz.SEALED.clear()
    fz.SEALED.update(saved)
    check("transparent-chunk6", {f: fz.TRANSPARENT_USES[f] for f in ("backend/Allocation.v", "backend/Tunneling.v")}
          == {"backend/Allocation.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
              "backend/Tunneling.v": {"U": ("TUnionFind", "UF")}}
          and [f for f, _ in fz.CHUNKS["6"]["files"]].index("backend/Tunneling.v") + 1
          == [f for f, _ in fz.CHUNKS["6"]["files"]].index("backend/Tunnelingproof.v")
          and "Allocation.transf_program" not in fz.CHUNKS["6"]["links"]
          and sorted(fz.CHUNKS["6"].get("unlinked", {})) == ["Allocation.transf_program", "Tunneling.tunnel_program"]
          and "CompCert's module is sealed, so" in fz.stock("6"), fz.CHUNKS["6"])
    # Every sealed instance that transf_clight_program computes with is the transparent
    # copy, for every row: chunk 5 holds backend/Liveness.v (ValueAnalysis.v:193's analyze reads
    # Liveness.last_uses) just before backend/ValueAnalysis.v, and its DS, Deadcode.v's DS and CSE.v's
    # Solver are TKildall's
    files5 = [f for f, _ in fz.CHUNKS["5"]["files"]]
    check("transparent-chunk5", fz.TRANSPARENT_USES == {"backend/Liveness.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                                                        "backend/CSE.v": {"Solver": ("TKildall", "BBlock_solver")},
                                                        "backend/Deadcode.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                                                        "backend/Allocation.v": {"DS": ("TKildall", "Backward_Dataflow_Solver")},
                                                        "backend/Tunneling.v": {"U": ("TUnionFind", "UF")}}
          and files5.index("backend/Liveness.v") + 1 == files5.index("backend/ValueAnalysis.v")
          and dict(fz.CHUNKS["5"]["files"])["backend/Liveness.v"] == "54c96c28d62eb4661e6e1f32da1feccbe9bb0e24a3d80887d67864ad248cc727"
          and all(f in files5 for f in ("backend/CSE.v", "backend/Deadcode.v"))
          and fz.CHUNKS["5"]["links"] == ["Tailcall.transf_program", "Inlining.transf_program"], files5)
    print(f"functorize regressions: {passed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
