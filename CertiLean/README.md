# CertiLean

CertiLean connects the Clight programs that LeanCodegen checks to
[CompCert4Lean](https://github.com/fanlong/compcert4lean), the Lean port of CompCert 3.17 by Cong Wang, Zhiyang Chen,
Fan Long and Martin Rinard ([paper](https://arxiv.org/abs/2611.21084)), and states what the x86-64 assembly that
CompCert produces from them computes. Everything stays in Lean, down to assembly.

## The theorem

`CertiLean.headline` (CertiLean/Headline.lean) covers every entry whose check passes
(`EntryCheck.check … = true`) and every checked program of its entry program. An entry program is a `main` that
calls one function at fixed arguments and returns its result (`zeroParameterProgram` and `callEntry` in
LeanCodegen). Suppose the program passes the initial-state check (`initialCheck`), its Clight translates to the
CompCert4Lean Clight program `q` (`Translate.program`), and CompCert compiles `q` to the assembly program `tp`
(`transf_clight_program`, at every configuration and oracle). Then, under `CertiLean.Hypotheses`, at every
external-call model the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`: `tp` terminates with the
empty trace and the result `w` that the check certified.

The step from Clight to assembly is CompCert4Lean's proofs of the passes, from `SimplLocalsproof` to `Asmgenproof`,
which `ClightAsm.transf_clight_program_correct` composes, with Asm determinacy. The compile equation
`transf_clight_program … q = OK tp` is a premise, as in CompCert's own correctness theorem. Below Clight, the theorem
rests on CompCert4Lean's semantics of x86-64 assembly, and, as with CompCert, the printing of the assembly, the
assembler and the linker aren't verified.

`#print axioms CertiLean.headline`: `propext`, `Classical.choice`, `Quot.sound`.

## One hypothesis left

`Hypotheses` (CertiLean/Hypotheses.lean) is a structure of theorem arguments, not axioms.

- H1 `ClightAgrees`: if our Clight semantics has an initial state and every initial state runs to the
  result `w` (with no external calls), then the CompCert4Lean Clight program that our program translates
  to terminates with the empty trace and the result `Translate.int32 w`, at every external-call model.
  - Witness: `answer_clightAgrees` (CertiLean/Answer.lean), for one program, `int main(void) { return 42; }`.
  - A proof of H1 for all checked programs needs, in order:
    1. the operators: done in Cast (casts, truth values, all unary and binary operators, pointer cases
       included), carrying successful evaluations of ours to CompCert4Lean's, given `FloatOps`, `Valid` and
       a composite environment whose `sizeof` is ours.
    2. `FloatOps`: 25 equalities between our floating-point operations and CompCert4Lean's (the
       conversions, truth values, addition, subtraction, multiplication, division, negation and comparisons
       at both widths, and the absolute value of doubles), not proved.
    3. the composite environment: done in Composites (for every checked program, the translated
       composite environment agrees with ours: `sizeof`, alignments, ranks and field offsets).
    4. the memory relation: done in Memory and Memory.Store for valid pointers, loads, stores,
       allocation and freeing (forward: when ours succeeds, CompCert4Lean's succeeds with agreeing
       memories); `malloc` and `free` as external calls are not proved.
    5. the global environment and the initial memory, not proved.
    6. expressions: done in Expr (`eval_expr`, `eval_lvalue`, forward, given the environment relation
       `Expr.Agrees` and `FloatOps`); statements, calls and the step simulation up to termination, not
       proved.

## Modules

| Module | Content |
|---|---|
| Translate | `Translate.program`: our V318 Clight programs to CompCert4Lean Clight programs |
| Initial | `initialCheck` and `initialCheck_sound`: a checked program that passes `initialCheck` has an initial state |
| Determinate | `terminates_unique`: in a determinate semantics, a terminating behaviour with an output trace (`E0` is one) is the only behaviour. Asm is determinate by CompCert4Lean's `Asm.semantics_determinate_proof` |
| ClightAsm | `transf_clight_program_correct` and `asm_behaves_iff` |
| Classify | the classifiers of `Cop` (`classify_cast`, ..., `classify_switch`) and `typeconv` commute with the translation of types, for every type |
| Words | `word`: our `w`-bit words to CompCert4Lean's, for every width. It commutes with every integer operation of Clight, and the guards of division, remainder and the shifts agree |
| Values | `val`: our Clight values to CompCert4Lean's. The integer conversions of casts are CompCert4Lean's, for every word, and `Translate.ident` and `val` are injective |
| Cast | our casts and usual arithmetic conversions are CompCert4Lean's (`sem_cast_val`, `sem_binarith_val`), and all sixteen binary operators agree on successful evaluations (`sem_binary_val`: if ours gives `r`, CompCert4Lean's gives `val r`), for every value and pair of types, pointer cases of `+`, `-` and the comparisons included, given the float operations `FloatOps`, the pointer validity of ours (`Valid`) and a composite environment whose `sizeof` is ours. So do the truth values and the unary operators, and `<<` and `>>` without `FloatOps` |
| Composites | for every checked program, the composite environment of its translation agrees with ours (`Composites.agree`): `sizeof`, `alignof`, `rank_type`, field offsets and access modes, for every type |
| Memory | `Memory.Agrees`: CompCert4Lean's memory is ours, cell for cell, with the same permissions and next block (the empty memories agree). For every agreeing pair, pointer validity and permissions are ours (`valid` gives the `Valid` premise of Cast), and a load of ours that succeeds succeeds in CompCert4Lean with the translated value |
| Memory.Store | for every agreeing pair, a store, `storebytes`, allocation, `free`, `free_list` or `drop_perm` of ours that succeeds succeeds in CompCert4Lean, and the results agree |
| Expr | for every checked program and expression, given `Expr.Agrees` (composites, locals, temporaries, symbols and memory, a satisfiable relation) and `FloatOps`: an evaluation of ours to a value or location gives CompCert4Lean's `eval_expr` or `eval_lvalue` of the translation to the translated value or location |
| Hypotheses | `ClightAgrees` (H1) and the structure `Hypotheses` |
| Answer | three premises of `headline` witnessed at `int main(void) { return 42; }`, H1 among them; not a complete instance |
| Headline | `headline` |

## Building

CertiLean needs LeanCodegen (this repository, at `..`) and CompCert4Lean at commit 0aeaf3278af8, which is on Lean
4.33. CompCert4Lean is not part of this repository. Clone it to `deps/compcert4lean` (ignored by git, and a link to a
copy elsewhere works too), make the changes in [PORTING.md](PORTING.md) so that it builds on Lean 4.35, then build
it and CertiLean. From the root of this repository:

```bash
cd CertiLean
git clone https://github.com/fanlong/compcert4lean.git deps/compcert4lean
git -C deps/compcert4lean checkout 0aeaf3278af8
# make the changes in PORTING.md inside deps/compcert4lean, then:
(cd deps/compcert4lean && lake build CompCert4Lean)
lake build
```

The first build takes a while. CompCert4Lean alone took us a bit under an hour on one core.

## License

CertiLean's own files are under Apache-2.0 ([LICENSE](LICENSE)), apart from `CertiLean/ClightAsm.lean`. That one
adapts the proof of `transf_c_program_correct` in CompCert4Lean's `Driver/Compiler.lean`, which is under CompCert's
INRIA Non-Commercial License Agreement, so it is under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`
at the root of the repository). CompCert4Lean's own LICENSE puts its authors' original work under MIT and keeps
CompCert's terms for what it translates from CompCert. The compiler passes that CertiLean uses (its Backend,
Cfrontend, Driver and X86 parts, apart from a few dual-licensed modules) are under the INRIA Non-Commercial License
Agreement, so a build that includes them is for research use only. This package comes with no warranty, and I take no
responsibility for how it's used.
