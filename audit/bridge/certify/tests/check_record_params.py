#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The regressions of audit/bridge/certify/params/record-params.py's oracle keys:

    python3 audit/bridge/certify/tests/check_record_params.py

No Rocq, no OCaml and no CompCert file: synthetic records written here, one real record
(tests/records/Certify5_identityWrap.rec.txt, the record of a ccomp-cert compilation of the row
Certify5_identityWrap by the recorder), and the script's own texts. Cases:
  files, pins: --files lists the two new files (lib/Recordparams.ml, backend/Recordltl.ml), and
    the texts RECORDER and RECORDLTL have the sha256 that FILES pins for them;
  key-tags: the OCaml tags are 1-19 and 21-36, each once;
  key-twin: the OCaml key functions (ml_*, the edit of backend/RTLgenaux.ml) and CompilerParams.v's
    key_* are the same function: per constructor, the same pattern, tag and calls in the same
    order, the same mix constants, and the same top-level call (more_likely_key);
  key-twin-bites: the comparison fails on a copy with one tag changed;
  oracles-rtlgen: more_likely as a table keyed by the key (duplicates merged, calls summed);
  oracles-ltl: regalloc keyed by the whole RTL function (rtl_function_eq; Error -> Error nil,
    OK -> the LTL term) and enumerate_aux keyed by the whole LTL function and reach set
    (ltl_function_eq, reach_eq; the node list as positives), never by the entry node, with
    the lemmas regalloc_recorded and enumerate_aux_recorded;
  two-answers: one key with two answers is refused (more_likely, regalloc, enumerate_aux), the
    key named by its entry node and the sha256 of its term;
  same-entry: two different RTL functions with one entry node and two answers are two keys;
  real-pair: in the real record, regalloc #1 and #3 are two different RTL functions with
    the entry node 2 and two different answers (a table keyed by the entry node would have two
    answers at one key), and oracles keeps both, each at its own function;
  before-rtlgen-keying, before-ltl-keying: a record with no key and no LTL term is refused by
    oracles rtlgen and ltl; one keyed by the entry node alone (regalloc and enumerate_aux with the
    entry node, no RTL function, no reach set) by oracles ltl;
  keyed-notes: rocq's module of the 20 names Oracles_<M>.v and OraclesLTL_<M>.v when the record
    has the keys, and "not a Rocq term keyed by its arguments" otherwise (and for
    if_conversion_heuristic always); rocq does not refuse a record that oracles refuses;
  main: the oracles command's exits (0, 1 on a refused record, 2 on a bad part).
The last line counts the cases; the script exits 1 when one fails.
"""
import contextlib
import hashlib
import importlib.util
import io
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PARAMS = os.path.join(HERE, "..", "params")
SPEC = importlib.util.spec_from_file_location("record_params", os.path.join(PARAMS, "record-params.py"))
rp = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(rp)

passed = failed = 0


def check(name, ok, detail=""):
    global passed, failed
    if ok:
        passed += 1
        print(f"PASS {name}")
    else:
        failed += 1
        print(f"FAIL {name}: {str(detail)[:2000]}")


# The lines that rocq() needs in any record (the 20 that are not oracles), as a compilation writes them.
BASE = [
    "Archi.win64 false calls 1",
    "Inlining.inlining_info the OCaml record type Inliningaux.inlining_info calls 1",
    "Compiler.print_Clight tt calls 1",
    "Compopts.debug false calls 3",
    "Compiler.print_RTL 0 tt calls 1",
    "Inlining.inlining_analysis (an inlining_info) calls 1",
    "Inlining.should_inline 48 lean_box true calls 1",
]
LTL = "(LTL.mkfunction (AST.mksignature [] AST.Xvoid AST.cc_default) 0 (@PTree_Properties.of_list LTL.bblock [(1, [LTL.Lreturn])]) 1)"
MD5 = "0123456789abcdef0123456789abcdef"


def rtl(entry, ret="None"):
    """An RTL function as recorder.ml prints it: one node, the entry, returning RET."""
    return ("(RTL.mkfunction (mksignature nil AST.Xvoid cc_default) [] 0 (@PTree_Properties.of_list RTL.instruction "
            f"[({entry}%positive, (RTL.Ireturn {ret}))]) {entry}%positive)")


def ltlf(entry, n=1):
    """An LTL function and a reach set as the recorder prints them, N return nodes from ENTRY."""
    nodes = "; ".join(f"({entry + i}%positive, [LTL.Lreturn])" for i in range(n))
    return (f"(LTL.mkfunction (mksignature nil AST.Xvoid cc_default) 0 (@PTree_Properties.of_list LTL.bblock [{nodes}]) "
            f"{entry}%positive)", f"(false, @PTree_Properties.of_list bool [({entry}%positive, true)])")


KEYED = [
    "RTLgen.more_likely #1 key 45307785 true calls 1",
    "RTLgen.more_likely #2 key 798536777 false calls 1",
    "RTLgen.more_likely #3 key 45307785 true calls 1",
    f"Allocation.regalloc #1 entry 10 rtl {rtl(10)} OK md5 {MD5} ltl {LTL} calls 1",
    f"Allocation.regalloc #2 entry 5 rtl {rtl(5)} Error calls 1",
    "Linearize.enumerate_aux #1 entry 9 ltl {} reach {} [9; 8; 7] calls 1".format(*ltlf(9)),
    "Linearize.enumerate_aux #2 entry 4 ltl {} reach {} [] calls 1".format(*ltlf(4)),
    "Selection.if_conversion_heuristic #1 7 f true calls 1",
]
PRE_RTLGEN_KEYING = [
    "RTLgen.more_likely #1 true calls 1",
    f"Allocation.regalloc #1 entry 10 OK md5 {MD5} calls 1",
    "Linearize.enumerate_aux #1 entry 9 [9; 8; 7] calls 1",
]
# keyed by the entry node alone (refused)
PRE_LTL_KEYING = KEYED[:3] + [
    f"Allocation.regalloc #1 entry 10 OK md5 {MD5} ltl {LTL} calls 1",
    "Allocation.regalloc #2 entry 5 Error calls 1",
    "Linearize.enumerate_aux #1 entry 9 [9; 8; 7] calls 1",
    "Linearize.enumerate_aux #2 entry 4 [] calls 1",
]
REAL = os.path.join(HERE, "records", "Certify5_identityWrap.rec.txt")


def record(tmp, name, lines):
    path = os.path.join(tmp, name)
    with open(path, "w") as fh:
        fh.write("record-params v1\n" + "".join(l + "\n" for l in lines) + f"end {len(lines)}\n")
    return path


def refused(f, *args):
    try:
        f(*args)
    except rp.RecordError as e:
        return str(e)
    return None


def ocaml_keys():
    text = next(t for p, _, _, t in rp.EDITS if p == "backend/RTLgenaux.ml")
    return text[text.index("let ml_mix"):]


def rocq_keys():
    with open(os.path.join(PARAMS, "CompilerParams.v")) as fh:
        text = fh.read()
    return text[text.index("Definition key_mix"):text.index("Fixpoint ifs_keys")]


def tokens(text):
    """The names and numerals of a pattern or body, in a common spelling: ml_ -> key_, no %Z, no
    OCaml tuple commas and wildcards, Datatypes.Coq_inl -> inl, Stdlib.List.length -> List.length,
    ml_skip_norm -> skip_norm (it is not a key function), and no Z.of_nat (the OCaml length is
    already an int)."""
    text = text.replace("Datatypes.Coq_", "").replace("Stdlib.List.length", "List.length")
    text = text.replace("ml_skip_norm", "skip_norm")
    text = re.sub(r"\bml_", "key_", text).replace("%Z", "")
    return [t for t in re.findall(r"[A-Za-z_][A-Za-z_0-9.']*|\d+", text) if t not in ("_", "Z.of_nat")]


def key_cases(text, arrow):
    """(the function, the pattern's tokens, the body's tokens) of each match case, in order."""
    out, fun = [], None
    for line in text.splitlines():
        m = re.match(r"\s*(?:let rec|let|and|with|Fixpoint|Definition)\s+(\w+)", line)
        if m:
            fun = re.sub(r"^ml_", "key_", m.group(1).replace("ml_skip_norm", "skip_norm"))
        m = re.match(rf"\s*\| (.*?) {arrow} (.*)$", line)
        if m:
            out.append((fun, tokens(m.group(1)), tokens(m.group(2))))
    return out


def twin(ml, coq):
    """'' when the OCaml and the Rocq key functions agree, else what differs."""
    a, b = key_cases(ml, "->"), key_cases(coq, "=>")
    nk = sum(1 for f, _, _ in a if f != "skip_norm")
    ns = sum(1 for f, _, _ in a if f == "skip_norm")
    # 35 key cases, one per tag (1-19, 21-36), and the 8 cases of skip_norm (the Sskip
    # halves of sequences, which export/ExportClight.ml does not print)
    if nk != 35 or ns != 8 or a != b:
        diff = [(x, y) for x, y in zip(a, b) if x != y] or [(nk, ns, len(a), len(b))]
        return f"cases differ: {diff[:3]}"
    if not (re.search(r"h \* 31 \+ t\) mod 1000000007", ml) and "Z.mul h 31%Z) t) 1000000007%Z" in coq):
        return "the mix constants differ"
    top_ml = re.search(r"\(ml_stmt \(ml_stmt \(ml_condexpr 0 c\) \(ml_skip_norm ifso\)\) \(ml_skip_norm ifnot\)\)", ml)
    top_coq = re.search(r"key_stmt \(key_stmt \(key_condexpr 0%Z c\) \(skip_norm ifso\)\) \(skip_norm ifnot\)\.", coq)
    if not (top_ml and top_coq):
        return "the top-level call differs"
    return ""


def main():
    tmp = tempfile.mkdtemp(prefix="check_record_params.")
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = rp.main(["record-params.py", "--files"])
    listed = out.getvalue().split()
    new = [p for p, before, _ in rp.FILES if before is None]
    check("files", code == 0 and new == ["lib/Recordparams.ml", "backend/Recordltl.ml"]
          and all(p in listed for p in new) and len(listed) == len(rp.FILES), (code, new, listed))
    pins = {p: after for p, _, after in rp.FILES}
    check("pins", hashlib.sha256(rp.RECORDER.encode()).hexdigest() == pins["lib/Recordparams.ml"]
          and hashlib.sha256(rp.RECORDLTL.encode()).hexdigest() == pins["backend/Recordltl.ml"])

    ml, coq = ocaml_keys(), rocq_keys()
    tags = sorted(int(t) for t in re.findall(r"ml_mix h (\d+)", ml))
    check("key-tags", tags == list(range(1, 20)) + list(range(21, 37)), tags)
    err = twin(ml, coq)
    check("key-twin", err == "", err)
    check("key-twin-bites", twin(ml.replace("ml_mix h 27", "ml_mix h 37"), coq) != ""
          and twin(ml, coq.replace("key_stmt (key_stmt (key_mix h 27%Z) a) b", "key_stmt (key_stmt (key_mix h 27%Z) b) a")) != ""
          and twin(ml.replace("mod 1000000007", "mod 1000000009"), coq) != "")
    # Both keys read each branch without the Sskip halves of its sequences
    check("skip-norm", "let rec ml_skip_norm = function" in ml and "Fixpoint skip_norm" in coq
          and "ExportClight.ml" in ml and "ExportClight.ml" in coq
          and twin(ml.replace("(ml_skip_norm ifso)", "ifso"), coq) != ""
          and twin(ml, coq.replace("(skip_norm ifnot)", "ifnot")) != ""
          and twin(ml, coq.replace("| a', CminorSel.Sskip => a'", "| a', CminorSel.Sskip => CminorSel.Sseq a' CminorSel.Sskip")) != ""
          and twin(ml.replace("| CminorSel.Sloop a -> CminorSel.Sloop (ml_skip_norm a)", "| CminorSel.Sloop a -> CminorSel.Sloop a"), coq) != "")

    keyed = record(tmp, "keyed.txt", BASE + KEYED)
    t = rp.oracles(keyed, "M", "rtlgen")
    check("oracles-rtlgen", "Module M_more_likely." in t and "End M_more_likely." in t
          and "[(45307785%Z, true);\n      (798536777%Z, false)].  (* 3 calls, 2 keys *)" in t
          and "Definition more_likely_calls : nat := 3%nat." in t
          and "Z.eqb (fst e) (more_likely_key c ifso ifnot)" in t and "| None => true" in t, t)
    t = rp.oracles(keyed, "M", "ltl")
    check("oracles-ltl", "Module M_ltl." in t and f"({rtl(10)}, OK {LTL})" in t
          and f"({rtl(5)}, Error nil)].  (* 2 arguments, 2 entry nodes *)" in t and "| None => Error nil" in t
          and "({}, {}, [9%positive; 8%positive; 7%positive])".format(*ltlf(9)) in t
          and "({}, {}, [])].  (* 2 arguments, 2 entry nodes *)".format(*ltlf(4)) in t
          and "proj_sumbool (rtl_function_eq (fst e) f)" in t
          and "proj_sumbool (ltl_function_eq g f) && proj_sumbool (reach_eq r reach)" in t
          and "fn_entrypoint" not in t and "Pos.eqb" not in t
          and "Definition rtl_function_eq : forall x y : RTL.function, {x = y} + {x <> y}." in t
          and "Definition ltl_function_eq : forall x y : LTL.function, {x = y} + {x <> y}." in t
          and "Definition reach_eq : forall x y : PMap.t bool, {x = y} + {x <> y}." in t
          and t.count("Defined.") == 8 and "Qed." in t and "Admitted" not in t and "admit" not in t
          and "Lemma regalloc_recorded : forall f, regalloc f = Error nil \\/ In (f, regalloc f) regalloc_answers." in t
          and "enumerate_aux f reach = nil \\/ In (f, reach, enumerate_aux f reach) enumerate_aux_answers." in t
          and "| None => nil" in t and "Local Open Scope string_scope." in t, t)
    # Maps.v defines PTree's tree and tree' under Unset Elimination Schemes, so
    # decide equality cannot compare trees (no tree'_rect): ptree_eq goes by PTree.beq; and Coqlib's
    # option_eq, AST.v's eq_builtin_arg and eq_builtin_res take their type argument implicitly
    pt = t[t.index("Definition ptree_eq"):t.index("Definition sum_eq")]
    check("oracle-eq", "tree'" not in t and "decide equality" not in pt
          and "destruct (@PTree.beq A (fun a b => proj_sumbool (eqA a b)) x y) eqn:E" in pt
          and "apply PTree.extensionality" in pt and pt.count("@PTree.beq_correct A") == 2
          and "option_eq" not in t and "(opt_eq peq)" in t and "Definition opt_eq" in t
          and "eq_builtin_arg _" not in t and "eq_builtin_res _" not in t
          and "(eq_builtin_arg peq)" in t and "(eq_builtin_res Machregs.mreg_eq)" in t, pt)

    two = [
        ("more_likely", "rtlgen", ["RTLgen.more_likely #1 key 5 true calls 1", "RTLgen.more_likely #2 key 5 false calls 1"],
         "RTLgen.more_likely: two answers at the key 5"),
        ("regalloc", "ltl", [f"Allocation.regalloc #1 entry 3 rtl {rtl(3)} OK md5 {MD5} ltl {LTL} calls 1",
                             f"Allocation.regalloc #2 entry 3 rtl {rtl(3)} Error calls 1",
                             "Linearize.enumerate_aux #1 entry 3 ltl {} reach {} [3] calls 1".format(*ltlf(3))],
         "Allocation.regalloc: two answers at the key the RTL function with entry node 3 (sha256 "
         f"{hashlib.sha256(rtl(3).encode()).hexdigest()[:16]})"),
        ("enumerate_aux", "ltl", [f"Allocation.regalloc #1 entry 3 rtl {rtl(3)} Error calls 1",
                                  "Linearize.enumerate_aux #1 entry 3 ltl {} reach {} [3] calls 1".format(*ltlf(3)),
                                  "Linearize.enumerate_aux #2 entry 3 ltl {} reach {} [3; 2] calls 1".format(*ltlf(3))],
         "Linearize.enumerate_aux: two answers at the key the LTL function and reach set with entry node 3 (sha256 "
         f"{hashlib.sha256(' '.join(ltlf(3)).encode()).hexdigest()[:16]})"),
    ]
    errs = [(n, refused(rp.oracles, record(tmp, f"two-{n}.txt", BASE + lines), "M", part), want)
            for n, part, lines, want in two]
    check("two-answers", all(e == w for _, e, w in errs), errs)

    # two different functions with one entry node and two answers: two keys, not a collision
    same = record(tmp, "same-entry.txt", BASE + KEYED[:3] + [
        f"Allocation.regalloc #1 entry 3 rtl {rtl(3)} OK md5 {MD5} ltl {LTL} calls 1",
        f"Allocation.regalloc #2 entry 3 rtl {rtl(3, '(Some 1%positive)')} Error calls 1",
        "Linearize.enumerate_aux #1 entry 3 ltl {} reach {} [3] calls 1".format(*ltlf(3)),
        "Linearize.enumerate_aux #2 entry 3 ltl {} reach {} [3; 4] calls 1".format(*ltlf(3, 2))])
    t = refused(rp.oracles, same, "M", "ltl") or rp.oracles(same, "M", "ltl")
    check("same-entry", f"({rtl(3)}, OK {LTL})" in t and f"({rtl(3, '(Some 1%positive)')}, Error nil)" in t
          and t.count("(* 2 arguments, 1 entry nodes *)") == 2
          and "({}, {}, [3%positive])".format(*ltlf(3)) in t and "({}, {}, [3%positive; 4%positive])".format(*ltlf(3, 2)) in t, t)

    # The real pair: regalloc #1 and #3 of Certify5_identityWrap (entry node 2 both)
    lines = {}
    for name, answer, calls in rp.parse(REAL):
        lines.setdefault(name, []).append(answer)
    ra = [re.fullmatch(r"#(\d+) entry (\d+) rtl (\(RTL\.mkfunction .+?\)) (OK md5 [0-9a-f]{32}) ltl (.+)", a)
          for a in lines.get("Allocation.regalloc", [])]
    pair = [(m.group(3), m.group(5)) for m in ra if m and m.group(2) == "2"]
    t = refused(rp.oracles, REAL, "Certify5_identity", "ltl") or rp.oracles(REAL, "Certify5_identity", "ltl")
    check("real-pair", len(ra) == 3 and all(ra) and [m.group(2) for m in ra] == ["2", "326", "2"]
          and len(pair) == 2 and pair[0][0] != pair[1][0] and pair[0][1] != pair[1][1]
          and ra[0].group(4) != ra[2].group(4)
          and "Module Certify5_identity_ltl." in t
          and all(f"({f}, OK {a})" in t for f, a in pair)
          and "(* 3 arguments, 2 entry nodes *)" in t, t[:3000])

    pre = record(tmp, "pre-rtlgen-keying.txt", BASE + PRE_RTLGEN_KEYING)
    e1, e2 = refused(rp.oracles, pre, "M", "rtlgen"), refused(rp.oracles, pre, "M", "ltl")
    check("before-rtlgen-keying", e1 == "pre-rtlgen-keying.txt has no keyed answers for rtlgen (a record from before rtlgen keying)"
          and e2 == "pre-rtlgen-keying.txt has no keyed answers for ltl (a record from before ltl keying: regalloc and "
                    "enumerate_aux keyed by the entry node alone)", (e1, e2))
    pre_ltl = record(tmp, "pre-ltl-keying.txt", BASE + PRE_LTL_KEYING)
    e3 = refused(rp.oracles, pre_ltl, "M", "ltl")
    t_ltl = refused(rp.oracles, pre_ltl, "M", "rtlgen") or rp.oracles(pre_ltl, "M", "rtlgen")
    check("before-ltl-keying", e3 == "pre-ltl-keying.txt has no keyed answers for ltl (a record from before ltl keying: regalloc and "
                          "enumerate_aux keyed by the entry node alone)"
          and "Module M_more_likely." in t_ltl
          and rp.rocq(pre_ltl, "M")[:rp.rocq(pre_ltl, "M").index(" *)")].count("not a Rocq term keyed by its arguments") == 4,
          (e3, t_ltl[:300]))

    t_keyed = rp.rocq(keyed, "M")
    t_pre = rp.rocq(pre, "M")
    t_two = rp.rocq(record(tmp, "two-ml.txt", BASE + two[0][2] + KEYED[3:]), "M")
    notes = lambda t: t[:t.index(" *)")]
    check("keyed-notes",
          "RTLgen.more_likely: 3 answers recorded (3 calls), a table keyed by its arguments in Oracles_M.v" in notes(t_keyed)
          and "Allocation.regalloc: 2 answers recorded (2 calls), a table keyed by its arguments in OraclesLTL_M.v" in notes(t_keyed)
          and "Linearize.enumerate_aux: 2 answers recorded (2 calls), a table keyed by its arguments in OraclesLTL_M.v" in notes(t_keyed)
          and "Selection.if_conversion_heuristic: 1 answers recorded (1 calls), not a Rocq term keyed by its arguments" in notes(t_keyed)
          and notes(t_pre).count("not a Rocq term keyed by its arguments") == 4
          and notes(t_two).count("not a Rocq term keyed by its arguments") == 4
          and "Module M <: RecordedParameters." in t_keyed, notes(t_keyed) + "\n" + notes(t_pre))

    def run(*args):
        o, e = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e):
            c = rp.main(["record-params.py", *args])
        return c, o.getvalue(), e.getvalue()
    c0, o0, _ = run("oracles", keyed, "M", "rtlgen")
    c1, _, e1 = run("oracles", pre, "M", "ltl")
    c2, _, e2 = run("oracles", keyed, "M", "lin")
    check("main", c0 == 0 and o0 == rp.oracles(keyed, "M", "rtlgen") and c1 == 1
          and e1.startswith("record-params.py oracles: ") and c2 == 2 and "oracles RECORD MODULE rtlgen|ltl" in e2,
          (c0, c1, e1, c2, e2))
    print(f"record-params regressions: {passed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
