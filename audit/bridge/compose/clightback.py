#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""ClightBack.v, Make(P)'s compiler from SimplLocals' output on.

  clightback.py gen [TREE] OUT.v      write ClightBack.v from TREE/driver/Compiler.v
  clightback.py check [TREE] FILE.v   FILE.v is the file gen writes from TREE (provenance check)
  clightback.py gen-at TREE OUT.v NAME P AB [LIB...]
                                      write OUT.v: module NAME, BackAt.v's proof at the AsmBridge
                                      instance AB (a module path, AB = AsmBridge.AsmBridge P)
  clightback.py check-at TREE FILE.v NAME P AB [LIB...]   FILE.v is the file gen-at writes

TREE defaults to $COMPCERT_TREE, else clightat.DEFAULT_TREE. OUT.v goes into a build
directory (compose/run.sh's wrapof-bridge.sh writes build/compose/ClightBack.v): a build
artifact, never committed (the LICENSE rule: no line of CompCert's sources in this repository).

The source is the text of ClightAt.v that audit/bridge/certify/params/clightat.py's generate
writes from TREE's driver/Compiler.v (sha256 pinned there), read in memory. ClightBack.v states,
for every PARAMS : CompCertP7.Params7, at the instance AsmBridge.AsmBridge PARAMS (so that its
Make(PARAMS) is AsmBridge's, whose Asm step is CompCert's by asm_step_eq):
  transf_clight_back_match   Make(P)'s transf_clight_program p = OK tp and Make(P)'s
                             SimplLocals.transf_program p = OK p2 give the passes from Cshmgen on,
                             from p2 to tp;
  clight_back_preservation   those passes are a forward simulation of Clight.semantics2 p2 by
                             Make(P)'s Asm.semantics tp.
compose/BackAt.v composes them with AsmBridge's forward_of_step (back_correct_at).

gen-at: the same at an AsmBridge instance that another file creates, e.g. a
certify row's `Module RowAB := AsmBridge.AsmBridge Row.` (params/rows/Endpoint_<row>.v): the
inductive types of a functor application are generative, so Make(P)'s equation proved at that
instance is about that instance's names, and a second application (BackAt P's own) is another
instance. OUT.v holds one module NAME, not a functor: `Module PARAMS := P.` and, in its module CB,
`Module AB := AB.` (module aliases, the same names as the instance's) in place of the functor
head and AsmBridge's application, then ClightBack's text with one line after its scope line,
`Local Opaque PARAMS.<f> ...` for every field of P that the text reads (ClightAt's proofs are
CompCert's for an abstract P: at a P whose fields compute, such as a certify row's recorded
booleans, `simpl in T` would drop the passes a false flag disables and the destructs that follow
would no longer match, as at Endpoint_Certify2_classify.RowAB), then BackAt.v's functor
body (from its `Module AB := CB.AB.` line to `End BackAt.`, as it is: simpl_locals_eq and
back_correct_at).
So NAME.M.Compiler.transf_clight_program is AB.CA.M.Compiler.transf_clight_program, and
NAME.back_correct_at takes the equation as the instance's file states it. LIB...: the
LeanCodegenParams libraries that define P and AB (Required). A P that is not AB's parameter is
a type error at NAME.back_correct_at (its asm_step_eq is about AB's parameter).

The anchors (each must match exactly once in ClightAt's text) and the rules:
  head    `From LeanCodegenParams Require CompCertP7.`: also AsmBridge; `Module ClightAt (...)`:
          the functor ClightBack; `Module M := CompCertP7.Make PARAMS.`: AsmBridge's instance AB
          and M its Make(P), AB.CA.M; ClightAt's imports of chunk 7's names, as they are.
  passes  `Definition Clight_passes :=` up to `  ::: pass_nil _.`: named Clight_back_passes,
          its first pass (the one line that names SimplLocalsproof) omitted.
  match   `Theorem transf_clight_program_match:` up to its `Qed.`: named
          transf_clight_back_match, SimplLocals' output p2 a hypothesis (the destruct line is a
          rewrite) and its match step omitted.
  ltac    `Ltac DestructMC :=` up to `  end.`, as it is.
  sim     `Theorem clight_semantic_preservation:` up to its `Qed.`: named
          clight_back_preservation, from Clight.semantics2 p2, without the SimplLocals step and
          the `  eapply compose_forward_simulations.` before it.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PARAMS_DIR = os.path.join(HERE, "..", "certify", "params")
sys.path.insert(0, PARAMS_DIR)
import clightat  # noqa: E402

Refused = clightat.Refused
GEN = "audit/bridge/compose/clightback.py"


def one(lines, text, what):
    hits = [i for i, ln in enumerate(lines) if ln == text]
    if len(hits) != 1:
        raise Refused(f"anchor {what} ({text!r}) matches {len(hits)} times in ClightAt's text, not once")
    return hits[0]


def upto(lines, start, text, what):
    for i in range(start + 1, len(lines)):
        if lines[i] == text:
            return i
    raise Refused(f"anchor {what}: no {text!r} after line {start + 1} of ClightAt's text")


def replace_one(block, old, new, what):
    hits = [i for i, ln in enumerate(block) if ln == old]
    if len(hits) != 1:
        raise Refused(f"rule {what}: {len(hits)} lines {old!r}, not 1")
    out = list(block)
    if new is None:
        del out[hits[0]]
    else:
        out[hits[0]] = new
    return out


def header(digest, at_digest):
    return f"""\
(* ClightBack.v: generated by {GEN}
   from the ClightAt.v text that audit/bridge/certify/params/clightat.py writes from
   driver/Compiler.v of a CompCert 3.18 tree, sha256 {digest}
   (ClightAt text sha256 {at_digest}); a build artifact, never committed.
   For every P, at AsmBridge's instance: Make(P)'s compiler, from SimplLocals' output p2 on, is a
   forward simulation of Clight.semantics2 p2 by Make(P)'s Asm semantics. The proofs are
   ClightAt's (CompCert's own, as chunk 7 copies them) without their first pass, SimplLocals. *)"""


def generate(data):
    at_text, digest, _ = clightat.generate(data)
    at_digest = hashlib.sha256(at_text.encode("utf-8")).hexdigest()
    lines = at_text.split("\n")
    report = []
    # head
    r0 = one(lines, "From compcert Require Import Coqlib Errors AST Linking Smallstep.", "head (requires)")
    r1 = one(lines, "From LeanCodegenParams Require CompCertP7.", "head (CompCertP7)")
    f0 = one(lines, "Module ClightAt (PARAMS : CompCertP7.Params7).", "head (functor)")
    m0 = one(lines, "Module M := CompCertP7.Make PARAMS.", "head (Make)")
    sc = one(lines, "Local Open Scope linking_scope.", "head (scope)")
    if not r0 < r1 < f0 < m0 < sc:
        raise Refused("anchor head: the requires, the functor, Make and the scope are not in this order")
    imports = lines[m0 + 1:sc + 1]
    if not all(ln.startswith("Import ") for ln in imports[:-1]) or len(imports) < 10:
        raise Refused("rule head: the lines between Make and the scope are not ClightAt's imports")
    requires = lines[r0:r1] + ["From LeanCodegenParams Require CompCertP7 AsmBridge."]
    head = requires + ["", "Module ClightBack (PARAMS : CompCertP7.Params7).", "",
                       "(** AsmBridge's instance and its Make(P), and chunk 7's imports (as ClightAt's). *)",
                       "Module AB := AsmBridge.AsmBridge PARAMS.", "Module M := AB.CA.M."] + imports
    report.append(f"head: {len(requires)} requires, {len(imports) - 1} imports")
    # passes
    a = one(lines, "Definition Clight_passes :=", "passes")
    e = upto(lines, a, "  ::: pass_nil _.", "passes")
    passes = lines[a + 1:e + 1]
    if passes[0] != "      mkpass SimplLocalsproof.match_prog" or not passes[1].startswith("  ::: "):
        raise Refused(f"rule passes: the first two lines are {passes[:2]!r}")
    if any("SimplLocals" in ln for ln in passes[1:]):
        raise Refused("rule passes: a later pass names SimplLocals")
    passes = ["(** Make(P)'s passes after SimplLocals: ClightAt's [Clight_passes] without its first. *)",
              "Definition Clight_back_passes :=", "      " + passes[1][len("  ::: "):]] + passes[2:]
    report.append(f"passes: {e - a - 1} of {e - a} (SimplLocalsproof omitted)")
    # match
    t = one(lines, "Theorem transf_clight_program_match:", "match")
    tq = upto(lines, t, "Qed.", "match")
    tp = upto(lines, t, "Proof.", "match (Proof.)")
    body = lines[tp + 1:tq + 1]
    body = replace_one(body, "  intros p tp T.", "  intros p p2 tp T P2.", "match (intros)")
    body = replace_one(body, "  destruct (SimplLocals.transf_program p) as [p2|e] eqn:P2; simpl in T; try discriminate.",
                       "  rewrite P2 in T; simpl in T.", "match (SimplLocals' output a hypothesis)")
    body = replace_one(body, "  unfold match_prog_clight; simpl.", "  simpl.", "match (pass_match)")
    body = replace_one(body, "  exists p2; split. apply SimplLocalsproof.match_transf_program; auto.", None,
                       "match (the SimplLocals step)")
    if any("SimplLocalsproof" in ln or "match_prog_clight" in ln for ln in body):
        raise Refused("rule match: the proof still names SimplLocalsproof or match_prog_clight")
    match = ["(** Make(P)'s compilation of [p], with SimplLocals' output [p2], gives the passes from",
             "    Cshmgen on, from [p2] to [tp]. *)",
             "Theorem transf_clight_back_match:", "  forall p p2 tp,", "  transf_clight_program p = OK tp ->",
             "  SimplLocals.transf_program p = OK p2 ->",
             "  pass_match (compose_passes Clight_back_passes) p2 tp.", "Proof."] + body
    report.append(f"match: {tq - tp} proof lines, the SimplLocals destruct a rewrite, its step omitted")
    # ltac
    lt = one(lines, "Ltac DestructMC :=", "ltac")
    le = upto(lines, lt, "  end.", "ltac")
    ltac = lines[lt:le + 1]
    # sim
    s = one(lines, "Theorem clight_semantic_preservation:", "sim")
    sq = upto(lines, s, "Qed.", "sim")
    sp = upto(lines, s, "Proof.", "sim (Proof.)")
    body = lines[sp + 1:sq + 1]
    body = replace_one(body, "  intros p tp M0. unfold match_prog_clight, pass_match in M0; simpl in M0.",
                       "  intros p2 tp M0. unfold pass_match in M0; simpl in M0.", "sim (intros)")
    hit = [i for i, ln in enumerate(body) if "SimplLocalsproof" in ln]
    if len(hit) != 1 or body[hit[0]] != "    eapply SimplLocalsproof.transf_program_correct; eassumption." \
            or body[hit[0] - 1] != "  eapply compose_forward_simulations.":
        raise Refused(f"rule sim: the SimplLocals step is not one line after a composition ({hit})")
    body = body[:hit[0] - 1] + body[hit[0] + 1:]
    sim = ["(** Those passes are a forward simulation of [Clight.semantics2 p2] by Make(P)'s Asm. *)",
           "Theorem clight_back_preservation:", "  forall p2 tp,",
           "  pass_match (compose_passes Clight_back_passes) p2 tp ->",
           "  forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).", "Proof."] + body
    report.append(f"sim: {sq - sp - 2} proof lines, the SimplLocals step omitted")
    out = [header(digest, at_digest)] + head + [""] + passes + [""] + match + [""] + ltac + [""] + sim + \
        ["", "End ClightBack."]
    text = "\n".join(out) + "\n"
    if "Compopts.debug" in text or "SimplLocalsproof." in "\n".join(passes + match + sim):
        raise Refused("rule: the generated text names Compopts.debug or a SimplLocalsproof step")
    return text, digest, report


MODPATH = re.compile(r"[A-Z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_']*)*")
BACKAT = os.path.join(HERE, "BackAt.v")


def generate_at(data, name, params, ab, libs, backat_text):
    """OUT.v of gen-at: ClightBack's text at the instance AB (module CB) and BackAt.v's functor
    body after its CB line, in one module NAME."""
    for w, what in [(name, "NAME"), (params, "P"), (ab, "AB")] + [(lib, "LIB") for lib in libs]:
        if not MODPATH.fullmatch(w):
            raise Refused(f"{what} {w!r} is not a module path")
    if "." in name:
        raise Refused(f"NAME {name!r} is not one identifier")
    text, digest, report = generate(data)
    lines = text.rstrip("\n").split("\n")
    f0 = one(lines, "Module ClightBack (PARAMS : CompCertP7.Params7).", "gen-at (functor)")
    a0 = one(lines, "Module AB := AsmBridge.AsmBridge PARAMS.", "gen-at (instance)")
    r0 = one(lines, "From LeanCodegenParams Require CompCertP7 AsmBridge.", "gen-at (requires)")
    e0 = one(lines, "End ClightBack.", "gen-at (end)")
    if not r0 < f0 < a0 < e0 or e0 != len(lines) - 1:
        raise Refused("gen-at: ClightBack's requires, functor, instance and end are not in this order")
    bl = backat_text.split("\n")
    b0 = one(bl, "Module BackAt (PARAMS : CompCertP7.Params7).", "BackAt.v (functor)")
    c0 = one(bl, "Module CB := Bridge.ClightBack.ClightBack PARAMS.", "BackAt.v (CB)")
    be = one(bl, "End BackAt.", "BackAt.v (end)")
    if (not b0 < c0 < be or bl[c0 + 1] != "Module AB := CB.AB." or bl[c0 + 2] != "Module M := AB.CA.M."
            or bl[c0 + 3] != "Module B1 := Bridge1.Bridge1 PARAMS."):
        raise Refused("BackAt.v: the functor head, its CB, AB, M and B1 lines and its end are not as gen-at reads them")
    body = bl[c0 + 1:be]
    if any(ln.startswith(("Module ", "End ", "Require", "From ")) for ln in body[3:]):
        raise Refused("BackAt.v: its functor body after B1 has a module, end or require line")
    bh = hashlib.sha256(backat_text.encode("utf-8")).hexdigest()
    head = [f"(* {name}: generated by {GEN} gen-at:",
            "   ClightBack's text and compose/BackAt.v's back_correct_at at the AsmBridge instance",
            f"   {ab} (parameter {params}), in one module (no functor application, so",
            "   that its names are the instance's), from the ClightAt.v text of driver/Compiler.v",
            f"   sha256 {digest}",
            f"   and BackAt.v sha256 {bh}; a build artifact, never committed. *)"]
    q0 = one(lines, "From compcert Require Import Coqlib Errors AST Linking Smallstep.", "gen-at (first require)")
    if not q0 < r0:
        raise Refused("gen-at: ClightBack's requires are not in order")
    fixed = ['CompCertP7', 'AsmBridge', 'Bridge1']
    reqs = lines[q0:r0] + [f"From LeanCodegenParams Require {' '.join(fixed + [x for x in libs if x not in fixed])}.",
                          "From compcert Require Archi SimplLocals."]
    cbody = lines[a0 + 1:e0]
    s0 = one(cbody, "Local Open Scope linking_scope.", "gen-at (scope)")
    fields = []
    for f in re.findall(r"\bPARAMS\.([A-Za-z_][A-Za-z0-9_']*)", "\n".join(cbody)):
        if f not in fields:
            fields.append(f)
    if not fields:
        raise Refused("gen-at: ClightBack's text reads no field of PARAMS")
    opaque = ["", "(** The fields of P that the proofs below read, opaque to [simpl], so that they are the functor's",
              "    proofs also at a P whose fields compute (a certify row's recorded booleans). *)",
              "Local Opaque " + " ".join(f"PARAMS.{f}" for f in fields) + "."]
    cb = ["", f"Module {name}.", "", "(** The instance's parameter and the instance itself (module aliases). *)",
          f"Module PARAMS := {params}.", "", "Module CB.", f"Module AB := {ab}."] + cbody[:s0 + 1] + opaque + cbody[s0 + 1:] + ["End CB.", ""]
    out = head + reqs + cb + body + [f"End {name}."]
    report = report + [f"at: {name}, PARAMS := {params}, CB.AB := {ab}, opaque {' '.join(fields)}, BackAt.v body {len(body)} lines"]
    return "\n".join(out) + "\n", digest, report


def main(argv):
    if len(argv) >= 7 and argv[1] in ("gen-at", "check-at"):
        try:
            with open(BACKAT, encoding="utf-8") as fh:
                backat_text = fh.read()
            text, digest, report = generate_at(clightat.read(argv[2]), argv[4], argv[5], argv[6], argv[7:], backat_text)
            if argv[1] == "gen-at":
                with open(argv[3], "w", encoding="utf-8") as fh:
                    fh.write(text)
                for r in report:
                    print(f"clightback: {r}")
                print(f"clightback: {argv[3]} ({text.count(chr(10))} lines) from {argv[2]}/driver/Compiler.v, sha256 {digest}")
                return 0
            with open(argv[3], encoding="utf-8") as fh:
                have = fh.read()
            if text != have:
                raise Refused(f"{argv[3]} is not the text gen-at writes from {argv[2]}/driver/Compiler.v and BackAt.v")
            print(f"clightback: ok, {argv[3]} is gen-at's text from {argv[2]}/driver/Compiler.v (sha256 {digest}) and BackAt.v")
            return 0
        except Refused as e:
            print(f"clightback: refused: {e}", file=sys.stderr)
            return 1
        except OSError as e:
            print(f"clightback: {e}", file=sys.stderr)
            return 1
    if len(argv) == 3 and argv[1] in ("gen", "check"):
        argv = argv[:2] + [os.environ.get("COMPCERT_TREE", clightat.DEFAULT_TREE)] + argv[2:]
    try:
        if len(argv) == 4 and argv[1] == "gen":
            text, digest, report = generate(clightat.read(argv[2]))
            with open(argv[3], "w", encoding="utf-8") as fh:
                fh.write(text)
            for r in report:
                print(f"clightback: {r}")
            print(f"clightback: {argv[3]} ({text.count(chr(10))} lines) from {argv[2]}/driver/Compiler.v, sha256 {digest}")
            return 0
        if len(argv) == 4 and argv[1] == "check":
            with open(argv[3], encoding="utf-8") as fh:
                have = fh.read()
            text, digest, _ = generate(clightat.read(argv[2]))
            if text != have:
                raise Refused(f"{argv[3]} is not the text gen writes from {argv[2]}/driver/Compiler.v")
            print(f"clightback: ok, {argv[3]} is gen's text from {argv[2]}/driver/Compiler.v (sha256 {digest})")
            return 0
    except Refused as e:
        print(f"clightback: refused: {e}", file=sys.stderr)
        return 1
    except OSError as e:
        print(f"clightback: {e}", file=sys.stderr)
        return 1
    print("usage:\n" + "\n".join(__doc__.strip().splitlines()[2:8]), file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
