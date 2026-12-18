/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CellStaticReached
import CertiLean.Tactic.Certify.Certify

/-!
# Modules with structure arguments and `Int` temporaries at marked call positions

`tmAddSecs t s := tmOfNs (tmToNs t + s * 1000000000)` has the shape of the bodies of
`Std.Time.PlainTime.addSeconds` and its siblings: it passes its structure argument `t` to `tmToNs`,
which projects the four `Int` fields and reads closed terms through their once cells, multiplies
`s` by a closed term, adds, releases both temporaries and passes the sum to `tmOfNs`:

```
let x := tmToNs t; let c := tmToNs._closed_0; let y := Int.mul s c; let z := Int.add x y;
dec y; dec x; let r := tmOfNs z; dec z; return r
```

The module of `tmAddSecs`, `tmToNs` and `tmOfNs` fails `warmBigLetsModule` at the names of its
tables, which the route of both tables without marks needs at the inline-closure header. It passes
`markedWarmModule` at the marking `marksOf (closingMarks P)`, where no member drops a parameter,
and the names `markedNames`, here `[tmToNs]`, whose results are big numbers: the route takes it at
both tables with the `Int` arithmetic, at the claim
`EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`. `spanAdd`
and `spanSub`, of the shape of `Std.Time.Duration.add` and `Std.Time.Duration.sub`, stay certified
beside it. These are examples: the route takes every module with drops, count steps and the
`Int` arithmetic of `lean.h`, without the Nat arithmetic, `Int.natAbs`, `Int.ofNat` and the calls
of the table, that reads ground statics or closed terms and passes `markedWarmModule` at that
marking and those names.

`spanAddNs` stays rejected: it projects the fields of the result of a call of `spanOf`, a node
that the body search of the callee does not take.
-/

namespace CertiLean.Tactic.MarkedTablesTests

/-- A time of day as four `Int` fields. -/
structure Tm where
  h : Int
  m : Int
  s : Int
  n : Int

/-- The time of day of a number of nanoseconds. -/
@[noinline] def tmOfNs (ns : Int) : Tm :=
  let t := ns.ediv 1000000000
  ⟨(t / 3600) % 24, (t % 3600) / 60, t % 60, ns % 1000000000⟩

/-- The nanoseconds of a time of day. -/
@[noinline] def tmToNs (t : Tm) : Int :=
  t.h * 3600000000000 + t.m * 60000000000 + t.s * 1000000000 + t.n

/-- The time of day `s` seconds after `t`. -/
def tmAddSecs (t : Tm) (s : Int) : Tm := tmOfNs (tmToNs t + s * 1000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tmToNs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tmAddSecs

/-- The claim of `tmAddSecs`: at every value of the closed terms read that have the IR types of
their cells, its Clight function refines its body under the counts, the contracts and the `Int`
arithmetic at the inline-closure header, from big arguments at the marked positions (none here),
from a caller world whose once cells are warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ tmAddSecs.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines
      (CompCert.V318.Concrete.Runtime.marksOf [(``tmAddSecs, []), (``tmToNs, []), (``tmOfNs, [])])
      tmAddSecs.certified.program
      [tmAddSecs.certified.input,
        tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmToNs.input,
        tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmOfNs.input]
      tmAddSecs.certified.module_statics tmAddSecs.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration
        [tmAddSecs.certified.input,
          tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmToNs.input,
          tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmOfNs.input])
      tmAddSecs.certified.function tmAddSecs.certified.declaration tmAddSecs.certified.code :=
  tmAddSecs.certified.refines value typed

/-- `refines_reached` of `tmAddSecs`: at every value of the closed terms read that have the IR types
of their cells, the run from every memory reached from an initial world with statics by emitted
closure placements, constructor objects and stores into the reserved blocks, at those blocks, under
the caller premise of its claim (the once cells warm, `Closing.TablesWarm`), with no premise on the
counts or the tie of the memory (`CountedStaticReachedRuns.of_drops`) and none on the arguments:
the body drops and passes at a marked index of a call no parameter (`bigArgumentsTypedAt` at no
source type, `CountedStaticReachedRuns.of_freeAt`). -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ tmAddSecs.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    ∃ runtime projectionIds primitives,
      EndToEnd.CountedStaticReachedRuns tmAddSecs.certified.program runtime projectionIds primitives
        (CompCert.V318.Concrete.Runtime.nonvoidEntries tmAddSecs.certified.declaration.params.toList)
        (EndToEnd.Closing.TablesWarm
          [tmAddSecs.certified.input,
            tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmToNs.input,
            tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmOfNs.input]
          tmAddSecs.certified.program.input tmAddSecs.certified.module_statics tmAddSecs.certified.cells
          value)
        tmAddSecs.certified.function tmAddSecs.certified.declaration tmAddSecs.certified.code
        fun _ _ => True :=
  ⟨_, _, _, tmAddSecs.certified.refines_reached value typed⟩

/-- The check behind the premise of `refines_reached`: at the marking of the route, the body of
`tmAddSecs` drops and passes at a marked index of a call no parameter. -/
example : CompCert.V318.Concrete.Runtime.bigArgumentsTypedAt
    (List.map EndToEnd.Closing.Input.declaration
      [tmAddSecs.certified.input,
        tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmToNs.input,
        tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmOfNs.input])
    (CompCert.V318.Concrete.Runtime.marksOf [(``tmAddSecs, []), (``tmToNs, []), (``tmOfNs, [])])
    tmAddSecs.certified.declaration.name [] = true := by
  decide

/-- The caller premise of `refines_reached` of `tmAddSecs` holds at a reached memory: at the stored
value `lean_box(1)` of its once cells, the kernel passes the checks of
`Closing.Input.cellStaticReached` at the empty table of statics of its module, and there is a memory
reached from the initial world with statics by the stores of the cells, at every code map, where the
tables of the three members are warm. -/
theorem tmAddSecs_cellStaticReached :
    ∃ address allocation objects memory,
      (∀ entry ∈ tmAddSecs.certified.cells,
        EndToEnd.Closing.groundCellValue tmAddSecs.certified.module_statics address
          (fun _ => .tagged 1) entry.1 = .tagged 1) ∧
        (∀ code, EndToEnd.ClosureStaticReached tmAddSecs.certified.input.program code
          (EndToEnd.Closing.groundCellReserved tmAddSecs.certified.input.program.input
            tmAddSecs.certified.module_statics address tmAddSecs.certified.cells) allocation
          (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf allocation.sourceNext
            objects) memory) ∧
        EndToEnd.Closing.TablesWarm
          [tmAddSecs.certified.input,
            tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmToNs.input,
            tmAddSecs.certified.callee.CertiLean.Tactic.MarkedTablesTests.tmOfNs.input]
          tmAddSecs.certified.input.program.input tmAddSecs.certified.module_statics
          tmAddSecs.certified.cells
          (EndToEnd.Closing.groundCellValue tmAddSecs.certified.module_statics address
            fun _ => .tagged 1)
          (EndToEnd.Closing.groundCellReserved tmAddSecs.certified.input.program.input
            tmAddSecs.certified.module_statics address tmAddSecs.certified.cells) allocation memory :=
  EndToEnd.Closing.Input.cellStaticReached (input := tmAddSecs.certified.input) (names := [])
    (strings := []) (cellValue := fun _ => .tagged 1) (chunk := fun _ => .int64) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (fun _ _ => by
      rw [CompCert.V318.Concrete.Runtime.OnceStatics.slotChunk_of_isObject (value := .tagged 1)
        trivial]
      exact Nat.le_refl _)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (EndToEnd.Closing.cellTargets_of_words (cellValue := fun _ => .tagged 1) fun _ _ =>
      .inr ⟨1, rfl, by decide⟩)

/-- The table of once cells of `tmAddSecs`'s module is not empty. -/
example : tmAddSecs.certified.cells ≠ [] := by
  rw [← List.length_pos_iff]
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms tmAddSecs_cellStaticReached

/-- A span of time as seconds and nanoseconds. -/
structure Span where
  secs : Int
  nanos : Int

/-- The span of a number of nanoseconds. -/
@[noinline] def spanOf (n : Int) : Span := ⟨n.tdiv 1000000000, n.tmod 1000000000⟩

/-- The nanoseconds of a span. -/
@[noinline] def spanNs (s : Span) : Int := s.secs * 1000000000 + s.nanos

/-- The sum of two spans. -/
def spanAdd (a b : Span) : Span := spanOf (spanNs a + spanNs b)

/-- The difference of two spans. -/
def spanSub (a b : Span) : Span := spanOf (spanNs a + -spanNs b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanNs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanAdd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanSub

/-- `t` plus the span of `s` nanoseconds, through the fields of that span. -/
def spanAddNs (t : Span) (s : Int) : Span :=
  let u := spanOf s
  spanOf (t.secs * 1000000000 + t.nanos + (u.secs * 1000000000 + u.nanos))

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.MarkedTablesTests.spanAddNs (witness value (value (hole)), without node checks): let u.12 := CertiLean.Tactic.MarkedTablesTests.spanOf s.9; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean spanAddNs

end CertiLean.Tactic.MarkedTablesTests
