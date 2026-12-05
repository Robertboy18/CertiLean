#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""ClightAt.v, generated from CompCert 3.18's driver/Compiler.v.

  clightat.py gen [TREE] OUT.v      write ClightAt.v from TREE/driver/Compiler.v
  clightat.py check [TREE] FILE.v   FILE.v is the file gen writes from TREE (provenance check)

TREE defaults to $COMPCERT_TREE (the stock tree whose
library the endpoint files compile against). OUT.v goes into a build directory (build/ is
gitignored, and so is params/ClightAt.v, the path of the old tracked copy).

ClightAt.v states, for every PARAMS : CompCertP7.Params7, that Make(PARAMS)'s
transf_clight_program (chunk 7's copy of driver/Compiler.v, functorize.py gen TREE 7) is a
forward simulation of the Clight program by Make(PARAMS)'s Asm semantics. Its proofs are
CompCert's own (Compiler.v's transf_c_program_match and cstrategy_semantic_preservation) without
the first pass, SimplExpr (C to Clight), so nothing in it reads SimplExpr's Parameter
first_unused_ident. The file is a build artifact like the chunks, and no line of CompCert's sources is in this
repository (the LICENSE rule).

The source must have the sha256 that functorize.py pins for chunk 7's driver/Compiler.v, so
ClightAt.v and chunk 7 are read from the same text; gen writes that sha256 into the file's
header and check refuses a file whose recorded sha256, or whose text, is not what gen writes
from TREE. Each anchor below must match exactly once in the source (a missing anchor and an
anchor that matches twice are both refused), and each rule must apply as often as it says.

The anchors and the rules:
  passes  `Definition CompCert's_passes :=` up to the next `  ::: pass_nil _.`: named
          Clight_passes; its first pass (the one line that names SimplExpr) is omitted and the
          next line's `  ::: ` becomes the list's first indentation.
  match   `Definition match_prog: Csyntax.program -> Asm.program -> Prop :=` and its next
          line: match_prog_clight, from Clight.program, over Clight_passes.
  thm     `Theorem transf_c_program_match:` up to the next `Qed.`: named
          transf_clight_program_match, about transf_clight_program and match_prog_clight; the
          unfolding of transf_c_program and the two lines that name SimplExpr are omitted, and
          SimplExpr's output p1 is the input p.
  ltac    `Ltac DestructM :=` up to the next `  end.`: named DestructMC, its names M and MM
          written Mc and MMc (M is the module Make(PARAMS) here), placed before the theorem.
  sim     the block of `  assert (F: forward_simulation (Cstrategy.semantics p) (Asm.semantics p21)).`
          in `Theorem cstrategy_semantic_preservation:`, between its `  {` and `  }`: the proof
          of clight_semantic_preservation, without the step that names SimplExpr and the
          `  eapply compose_forward_simulations.` before it.
  flags   in the text taken from the source, each of Compopts' Parameters (functorize.py's
          PARAMETERS), written `Compopts.X` or bare, becomes `PARAMS.X`; no `Compopts.` is left.
The rest (the Requires, the functor head, chunk 7's imports, the statement of
clight_semantic_preservation and the theorem transf_clight_program_correct) is this script's own.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import functorize as fz  # noqa: E402

Refused = fz.Refused
SOURCE = "driver/Compiler.v"
PIN = dict(fz.CHUNKS["7"]["files"])[SOURCE]
FLAGS = sorted(n for (f, n) in fz.PARAMETERS if f == "driver/Compopts.v")
GEN = "audit/bridge/certify/params/clightat.py"


def word(name):
    return re.compile(rf"(?<![\w.']){re.escape(name)}(?![\w'])")


def anchor(lines, text, what):
    """The one index of the line equal to TEXT; refused when it is missing or matches twice."""
    hits = [i for i, ln in enumerate(lines) if ln == text]
    if not hits:
        raise Refused(f"anchor {what} ({text!r}) is missing from {SOURCE}")
    if len(hits) > 1:
        raise Refused(f"anchor {what} ({text!r}) matches {len(hits)} times in {SOURCE} "
                      f"(lines {', '.join(str(h + 1) for h in hits)})")
    return hits[0]


def block_end(lines, start, text, what):
    """The index of the first line equal to TEXT after START."""
    for i in range(start + 1, len(lines)):
        if lines[i] == text:
            return i
    raise Refused(f"anchor {what}: no {text!r} after line {start + 1} of {SOURCE}")


def drop(block, pred, count, what):
    """BLOCK without the lines PRED holds of; refused unless there are exactly COUNT."""
    hits = [ln for ln in block if pred(ln)]
    if len(hits) != count:
        raise Refused(f"rule {what}: {len(hits)} lines, not {count}")
    return [ln for ln in block if not pred(ln)]


def sub(block, pattern, repl, count, what):
    """BLOCK with PATTERN replaced by REPL; refused unless it is replaced exactly COUNT times."""
    out, n = [], 0
    for ln in block:
        ln2, k = pattern.subn(repl, ln)
        out.append(ln2)
        n += k
    if n != count:
        raise Refused(f"rule {what}: {n} replacements, not {count}")
    return out


def flags(block, what):
    """Each Compopts Parameter, `Compopts.X` or bare X, as PARAMS.X; at least one per block."""
    n = 0
    out = []
    for ln in block:
        for x in FLAGS:
            ln, k1 = re.subn(rf"(?<![\w.']){re.escape('Compopts.' + x)}(?![\w'])", f"PARAMS.{x}", ln)
            ln, k2 = word(x).subn(f"PARAMS.{x}", ln)
            n += k1 + k2
        if "Compopts." in ln:
            raise Refused(f"rule flags ({what}): a Compopts name that is not a Parameter: {ln.strip()!r}")
        out.append(ln)
    if n == 0:
        raise Refused(f"rule flags ({what}): no Parameter of Compopts")
    return out, n


HEAD = """\
From compcert Require Import Coqlib Errors AST Linking Smallstep.
From compcert Require Compopts Compiler Clight Asm.
From compcert Require SimplLocalsproof Cshmgenproof Cminorgenproof Selectionproof RTLgenproof.
From compcert Require Tailcallproof Inliningproof Renumberproof Constpropproof CSEproof Deadcodeproof.
From compcert Require Unusedglobproof Allocproof Tunnelingproof Linearizeproof CleanupLabelsproof.
From compcert Require Debugvarproof Stackingproof Asmgenproof0 Asmgenproof.
From LeanCodegenParams Require CompCertP7.

Module ClightAt (PARAMS : CompCertP7.Params7).

(** Make(P), and chunk 7's imports (CompCertP7.v, [Make] and its [Compiler] module). *)
Module M := CompCertP7.Make PARAMS.
Import M.C1.
Import M.C2.
Import M.C3.
Import M.C5.
Import M.C6.
Import M.C4.
Import compcert.lib.Coqlib.
Import compcert.common.Errors.
Import compcert.common.AST.
Import compcert.common.Linking.
Import compcert.common.Smallstep.
Import compcert.driver.Compopts.
Import compcert.driver.Compiler.
Import M.Compiler.
Local Open Scope linking_scope.

(** CompCert's passes after SimplExpr: [CompCert's_passes] without its first. *)"""

SIM_HEAD = """\
Theorem clight_semantic_preservation:
  forall p tp,
  match_prog_clight p tp ->
  forward_simulation (Clight.semantics1 p) (Asm.semantics tp).
Proof.
  intros p tp M0. unfold match_prog_clight, pass_match in M0; simpl in M0."""

TAIL = """\
(** THE ENDPOINT of Make(P)'s own correctness, from Clight. *)
Theorem transf_clight_program_correct:
  forall p tp,
  transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 p) (Asm.semantics tp).
Proof.
  intros. apply clight_semantic_preservation. apply transf_clight_program_match; auto.
Qed.

End ClightAt."""


def header(digest):
    return f"""\
(* ClightAt.v: generated by {GEN}
   from driver/Compiler.v of a CompCert 3.18 tree,
   sha256 {digest}
   (functorize.py's pin of chunk 7's Compiler.v); a build artifact, never committed.
   The correctness of the functor's compiler from Clight: for every P, Make(P)'s
   [transf_clight_program] (chunk 7's copy of driver/Compiler.v) is a forward simulation of the
   Clight program by the functor's Asm semantics (Make(P).C4.Asm.semantics, chunk 4's copy of
   Asm.v's step). The proofs are CompCert's own (Compiler.v's [transf_c_program_match] and
   [cstrategy_semantic_preservation], as chunk 7 copies them) without the first pass, SimplExpr
   (C to Clight), so nothing here reads SimplExpr's Parameter [first_unused_ident]
   (frontend/SimplExpr.v), which is in neither trusted list. Names resolve as in chunk 7's
   [Compiler] module: the same imports, in the same order. *)"""


def generate(data, check_pin=True):
    """The text of ClightAt.v from the bytes DATA of driver/Compiler.v, and a report."""
    digest = hashlib.sha256(data).hexdigest()
    if check_pin and digest != PIN:
        raise Refused(f"{SOURCE} is not the 3.18 file (sha256 {digest}, pinned {PIN})")
    lines = data.decode("utf-8").split("\n")
    report = []
    # passes
    a = anchor(lines, "Definition CompCert's_passes :=", "passes")
    e = block_end(lines, a, "  ::: pass_nil _.", "passes")
    anchor(lines, "  ::: pass_nil _.", "passes (end)")
    passes = lines[a + 1:e + 1]
    first = [i for i, ln in enumerate(passes) if "SimplExpr" in ln]
    if first != [0]:
        raise Refused(f"rule passes: the lines that name SimplExpr are {first}, not the first one alone")
    if not passes[1].startswith("  ::: "):
        raise Refused(f"rule passes: the second pass does not start with '  ::: ': {passes[1]!r}")
    lead = passes[0][:len(passes[0]) - len(passes[0].lstrip())]
    passes = [lead + passes[1][len("  ::: "):]] + passes[2:]
    passes, k = flags(passes, "passes")
    passes = ["Definition Clight_passes :="] + passes
    report.append(f"passes: {SOURCE}:{a + 1}-{e + 1}, first pass omitted, {k} flags as PARAMS")
    # match
    m = anchor(lines, "Definition match_prog: Csyntax.program -> Asm.program -> Prop :=", "match")
    if lines[m + 1] != "  pass_match (compose_passes CompCert's_passes).":
        raise Refused(f"rule match: line {m + 2} of {SOURCE} is not the composition of CompCert's_passes")
    match = ["Definition match_prog_clight : Clight.program -> Asm.program -> Prop :=",
             lines[m + 1].replace("CompCert's_passes", "Clight_passes")]
    report.append(f"match: {SOURCE}:{m + 1}-{m + 2}")
    # thm
    t = anchor(lines, "Theorem transf_c_program_match:", "thm")
    q = block_end(lines, t, "Qed.", "thm")
    thm = lines[t + 1:q + 1]
    thm = drop(thm, lambda ln: ln.strip() == "unfold transf_c_program, time in T. simpl in T.", 1,
               "thm (the unfolding of transf_c_program)")
    thm = drop(thm, lambda ln: "SimplExpr" in ln, 2, "thm (the lines that name SimplExpr)")
    thm = sub(thm, word("p1"), "p", 1, "thm (SimplExpr's output p1 is the input p)")
    thm = sub(thm, word("transf_c_program"), "transf_clight_program", 1, "thm (transf_clight_program)")
    thm = sub(thm, word("match_prog"), "match_prog_clight", 2, "thm (match_prog_clight)")
    thm, k = flags(thm, "thm")
    thm = ["Theorem transf_clight_program_match:"] + thm
    report.append(f"thm: {SOURCE}:{t + 1}-{q + 1}, {k} flags as PARAMS")
    # ltac
    s = anchor(lines, "Theorem cstrategy_semantic_preservation:", "sim")
    sq = block_end(lines, s, "Qed.", "sim")
    lt = anchor(lines, "Ltac DestructM :=", "ltac")
    if not s < lt < sq:
        raise Refused("anchor ltac: Ltac DestructM is not in cstrategy_semantic_preservation's proof")
    le = block_end(lines, lt, "  end.", "ltac")
    ltac = lines[lt:le + 1]
    ltac = sub(ltac, word("DestructM"), "DestructMC", 1, "ltac (DestructMC)")
    ltac = sub(ltac, re.compile(r'(?<![\w.\'])(MM|M)(?![\w\'])'), r"\1c", 6, "ltac (Mc, MMc)")
    rep = anchor(lines, "  repeat DestructM. subst tp.", "sim (repeat)")
    if not le < rep < sq:
        raise Refused("anchor sim (repeat): not after Ltac DestructM in the proof")
    report.append(f"ltac: {SOURCE}:{lt + 1}-{le + 1}")
    # sim
    f = anchor(lines, "  assert (F: forward_simulation (Cstrategy.semantics p) (Asm.semantics p21)).", "sim")
    if not rep < f < sq:
        raise Refused("anchor sim: the assert is not after `repeat DestructM` in the proof")
    if lines[f + 1] != "  {":
        raise Refused(f"anchor sim: line {f + 2} of {SOURCE} is not '  {{'")
    fe = block_end(lines, f + 1, "  }", "sim")
    if fe > sq:
        raise Refused("anchor sim: the assert's block ends after the proof")
    body = lines[f + 2:fe]
    hit = [i for i, ln in enumerate(body) if "SimplExpr" in ln]
    if len(hit) != 1:
        raise Refused(f"rule sim: {len(hit)} lines name SimplExpr, not 1")
    i = hit[0]
    if i == 0 or body[i - 1] != "  eapply compose_forward_simulations.":
        raise Refused("rule sim: the step that names SimplExpr does not follow '  eapply compose_forward_simulations.'")
    body = body[:i - 1] + body[i + 1:]
    if any("Compopts" in ln for ln in body):
        raise Refused("rule sim: the simulation names Compopts")
    report.append(f"sim: {SOURCE}:{f + 3}-{fe}, the SimplExpr step omitted")
    out = [header(digest), HEAD] + passes + [""] + match + [""] + thm + [""] + ltac + [""] + \
        SIM_HEAD.split("\n") + ["  repeat DestructMC. subst tp."] + body + ["Qed.", ""] + TAIL.split("\n")
    return "\n".join(out) + "\n", digest, report


def read(tree):
    path = os.path.join(tree, SOURCE)
    try:
        with open(path, "rb") as fh:
            return fh.read()
    except OSError as e:
        raise Refused(f"cannot read {path}: {e}")


RECORDED = re.compile(r"^\(\* ClightAt\.v: generated by \S+\n"
                      r"   from driver/Compiler\.v of a CompCert 3\.18 tree,\n"
                      r"   sha256 ([0-9a-f]{64})\n")


def check(tree, path):
    """The provenance check: PATH records the sha256 of TREE's Compiler.v, which is the pin, and
    its text is what gen writes from TREE."""
    with open(path, encoding="utf-8") as fh:
        have = fh.read()
    m = RECORDED.match(have)
    if not m:
        raise Refused(f"{path} has no recorded sha256 of its source (not written by {GEN})")
    data = read(tree)
    digest = hashlib.sha256(data).hexdigest()
    if m.group(1) != digest:
        raise Refused(f"{path} was generated from a different source (recorded sha256 {m.group(1)}, "
                      f"{tree}/{SOURCE} has {digest})")
    text, _, _ = generate(data)
    if text != have:
        raise Refused(f"{path} is not the text gen writes from {tree}/{SOURCE}")
    return digest


def main(argv):
    if len(argv) == 3 and argv[1] in ("gen", "check"):
        if not os.environ.get("COMPCERT_TREE"):
            print("clightat: refused: no TREE and COMPCERT_TREE is unset", file=sys.stderr)
            return 2
        argv = argv[:2] + [os.environ["COMPCERT_TREE"]] + argv[2:]
    try:
        if len(argv) == 4 and argv[1] == "gen":
            text, digest, report = generate(read(argv[2]))
            with open(argv[3], "w", encoding="utf-8") as fh:
                fh.write(text)
            for r in report:
                print(f"clightat: {r}")
            print(f"clightat: {argv[3]} ({text.count(chr(10))} lines) from {argv[2]}/{SOURCE}, sha256 {digest}")
            return 0
        if len(argv) == 4 and argv[1] == "check":
            digest = check(argv[2], argv[3])
            print(f"clightat: ok, {argv[3]} is gen's text from {argv[2]}/{SOURCE} (sha256 {digest}, the pin)")
            return 0
    except Refused as e:
        print(f"clightat: refused: {e}", file=sys.stderr)
        return 1
    print("usage:\n" + "\n".join(__doc__.strip().splitlines()[2:4]) + "\n(TREE: $COMPCERT_TREE)", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
