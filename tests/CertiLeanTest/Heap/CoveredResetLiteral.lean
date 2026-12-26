/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Heap.CoveredJoinsCheck
import CertiLeanTest.Certify.EarlierDecision

/-!
# Reset blocks that bind a natural literal

Lean 4.35 compiles a structure value that reuses the cell of an owned structure and has a small
natural literal in a field, as `start` below (`⟨t.buckets, 0⟩` from the table `t`), to a reset
block of `t` whose body binds the literal before the reuse join point:
`jp resetjp _x isShared := (let _x.4 := 0; jp reusejp r := ...; cases isShared | false => (stores
of _x.4 and the field read into _x); goto reusejp _x | true => let a := ctor ... _x.4; goto
reusejp a)`. `resetLets` takes that `let` when its literal is below `UInt32.size`, its type is an
object type and its local is fresh (the constructor `natural` of `ResetLets`); the reset block's
claim then reads the literal step of the runtime (`ResetLiterals`).

Each `verdict` example below is one kernel evaluation (`decide +kernel`) of `checkCoveredJoins` on
the recorded impure body, as in `CertiLeanTest.Heap.CoveredJoinsCheck`, with the layouts of
`Table` for `t`:
* `start`, `startSeven` and `walk` pass it with budget 1 (the increment of the slow arm), and not
  with budget 0; `walk` also makes the constructors `none` and `Walk.mk` in the reuse body;
* `startFar`, whose literal is `UInt32.size`, and `afterSize`, whose reset block adds `1` to the
  size of `t` before the reuse join point, do not pass it (shown with budget 4).

certify takes `start`, `startSeven` and `walk` by the covered route with reset blocks
(`CoveredJoinsRoute`): `f.certified.refines` is `CoveredJoinsEntryRefines` at budget 1 and the
layouts of `Table` at `t`, from `Closing.Input.coveredJoinsEntryRefines`, which holds for every
program; these three declarations are examples of it. `startFar` and `afterSize` stay rejected
there. The counted route, one of the last passes, certifies both.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.CoveredJoinsCheck (verdict pairLayouts)

namespace CertiLeanTest.Heap.CoveredResetLiteral

/-- A table: a size and an array of buckets. -/
structure Table where
  /-- The size. -/
  size : Nat
  /-- The buckets. -/
  buckets : Array Nat

/-- A cursor into an array. -/
structure Cursor where
  /-- The array. -/
  array : Array Nat
  /-- The position. -/
  position : Nat

/-- A cursor with the value under it. -/
structure Walk where
  /-- The cursor. -/
  cursor : Cursor
  /-- The value under the cursor. -/
  current : Option Nat

/-- The cursor at the first bucket of `t`. -/
def start (t : Table) : Cursor := ⟨t.buckets, 0⟩

/-- The cursor at the eighth bucket of `t`. -/
def startSeven (t : Table) : Cursor := ⟨t.buckets, 7⟩

/-- The walk from the first bucket of `t`, with no value read yet. -/
def walk (t : Table) : Walk := ⟨⟨t.buckets, 0⟩, none⟩

/-- The cursor at the bucket `UInt32.size` of `t`. -/
def startFar (t : Table) : Cursor := ⟨t.buckets, 4294967296⟩

/-- The cursor after the size of `t`. -/
def afterSize (t : Table) : Cursor := ⟨t.buckets, t.size + 1⟩

example : verdict (recording_of% start) [some pairLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% start) [some pairLayouts] 0 = false := by decide +kernel

example : verdict (recording_of% startSeven) [some pairLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% startSeven) [some pairLayouts] 0 = false := by decide +kernel

example : verdict (recording_of% walk) [some pairLayouts] 1 = true := by decide +kernel

example : verdict (recording_of% walk) [some pairLayouts] 0 = false := by decide +kernel

example : verdict (recording_of% startFar) [some pairLayouts] 4 = false := by decide +kernel

example : verdict (recording_of% afterSize) [some pairLayouts] 4 = false := by decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean start

/-- `refines` of `start` is the claim of the covered route with reset blocks in the module of
`start` alone, at budget 1, the increment of the slow arm, and the layouts of `Table` at `t`. -/
example : CoveredJoinsEntryRefines
    (start.certified.input.headerProgram start.certified.inline_closure)
    (start.certified.input.headerRuntime start.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [start.certified.input.declaration]))
    [start.certified.input.declaration] start.certified.input.declaration
    start.certified.input.function 1 start.certified.layouts :=
  start.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean startSeven

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean walk

/-- `refines` of `walk` is the claim of the covered route with reset blocks in the module of `walk`
alone, at budget 1 and the layouts of `Table` at `t`. -/
example : CoveredJoinsEntryRefines
    (walk.certified.input.headerProgram walk.certified.inline_closure)
    (walk.certified.input.headerRuntime walk.certified.inline_closure)
    CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (CertiLean.Source.Model.prims.withPartialApply
      (CertiLean.GlobalInfo.ofDecls [walk.certified.input.declaration]))
    [walk.certified.input.declaration] walk.certified.input.declaration
    walk.certified.input.function 1 walk.certified.layouts :=
  walk.certified.refines

-- `startFar`: the literal `UInt32.size` is not below `UInt32.size`, so `resetLets` stops at it and
-- the reset block is rejected. The counted route takes it.
/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp.3 is not a let, a cases block on a byte or a return
  line: join point resetjp.3 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes startFar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean startFar
example := (startFar.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := []))

-- `afterSize`: the reset block's body computes `t.size + 1` before the reuse join point, and
-- `resetLets` takes no addition. The counted route takes it.
/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment
casesLine after increments, field projections, UInt32 unboxes, partial applications and
constructors: join point resetjp.4 is not a let, a cases block on a byte or a return
  line: join point resetjp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or
unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes afterSize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean afterSize
example := (afterSize.certified.refines : HeaderRouteModuleCallRefines _ _ _ _ _ _ .none false
  (Contract.registry ++ Contract.NatArith.family.entries))

end CertiLeanTest.Heap.CoveredResetLiteral
