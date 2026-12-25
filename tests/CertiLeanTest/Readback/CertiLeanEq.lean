/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Source.DropRC
import CertiLean.Source.Record
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLean.Tactic.Readback.CertiLeanEq

/-!
# Tests for `certilean_eq`

Each test records a function with `#record_impure` under `certiLean.source.dropRC` (the RC-free
top half) and proves, for every argument and every state `s`, that the semantic summary of its
call in the recorded program returns `s` and the value of the Lean function:

* `UInt32` arithmetic: `cube`, `affine`;
* a match on `Bool` (`pick`) and on a four-constructor enum (`Dir.weight`);
* a match on `Option UInt32` (`isSomeW`): `none` as a tagged value, `some` as a heap object with
  tag 1 (the heap hypotheses are used through `certilean_eq hP *`);
* an `if` on a decided proposition (`eqSel`);
* structural recursion with the small-`Nat` bound (`powN`), by `certilean_eq_induct` (functional
  induction on `powN`);
* structural recursion with an accumulator (`sumAcc`), whose induction hypothesis is used at
  `acc + 1` under the bound `n + acc < bound`;
* the mutual pair `evenM`/`oddM` of the corpus and the mutual pair `ping`/`pong` (two and three
  arguments, a literal argument in a mutual call), by `certilean_eq_induct hP using f.mutual_induct`
  on the conjunction of the equations of the block.

Every `Nat` is a tagged value `.tagged n` under a bound that keeps it, and every intermediate
`Nat`, below `bound` (`2^63`); the big-number branches are closed as contradictory.

`cube`, `pick`, `Dir.weight` and `powN` are lifted to partial correctness at the source with
`uint32_partialCorrect_of_semCall`, and `evenM`, `oddM` with `value_partialCorrect_of_semCall`
(result `boolVal`), each with the guard proof of its program; `cube` also to the existential form
without the guard (`uint32_returnsCorrectly_of_semCall`). Two negative tests: a false claim about `cube`, where
`certilean_eq` leaves the residual goal `x * x * x = x * x` open, and `getOr0`, which projects a
field and is outside the fragment the guard accepts.

The validator `validate` is decided at concrete inputs from the empty state: `Dir.weight` on all
four inputs (`weight_validate`, through `validate_sound_all`), `cube` and `powN` at a few inputs,
and two failed validations (a wrong value, and too little fuel).

Scope: the recorded programs are compiled without reference counting (`Source.DropRC`); nothing
here is about the default compiler pipeline.
-/

set_option certiLean.source.dropRC true
set_option compiler.extract_closed false

namespace CertiLeanTest.Readback.CertiLeanEq

/-- `UInt32` arithmetic. -/
def cube (x : UInt32) : UInt32 := x * x * x

/-- `UInt32` arithmetic on two arguments. -/
def affine (x y : UInt32) : UInt32 := x * y + x

/-- A match on `Bool`. -/
def pick (b : Bool) (x : UInt32) : UInt32 :=
  match b with
  | true => x + 1
  | false => x * 3

/-- A four-constructor enum, compiled to `UInt8`. -/
inductive Dir where
  | north | east | south | west

/-- A match on `Dir`. -/
def Dir.weight : Dir → UInt32
  | .north => 1
  | .east => 2
  | .south => 3
  | .west => 4

/-- A match on `Option UInt32` that reads only the constructor. -/
def isSomeW (o : Option UInt32) : UInt32 :=
  match o with
  | some _ => 1
  | none => 0

/-- A match on `Option UInt32` that reads the field (a projection: outside the fragment). -/
def getOr0 (o : Option UInt32) : UInt32 :=
  match o with
  | some x => x
  | none => 0

/-- An `if` on `UInt32` equality. -/
def eqSel (x y : UInt32) : UInt32 := if x = y then x else x + y

/-- Structural recursion on `Nat`. -/
def powN : Nat → UInt32 → UInt32
  | 0, _ => 1
  | n + 1, x => x * powN n x

#record_impure cube as cube.impure
#record_impure affine as affine.impure
#record_impure pick as pick.impure
#record_impure Dir.weight as Dir.weight.impure
#record_impure isSomeW as isSomeW.impure
#record_impure getOr0 as getOr0.impure
#record_impure eqSel as eqSel.impure
#record_impure powN as powN.impure

/-- Structural recursion on `Nat` with an accumulator. -/
def sumAcc : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sumAcc n (acc + 1)

mutual
/-- Mutual structural recursion with `pong`, passing a literal to it. -/
def ping : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => pong n (acc + 1) 2
/-- Mutual structural recursion with `ping`, on three arguments. -/
def pong : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | n + 1, acc, k => ping n (acc + k)
end

#record_impure sumAcc as sumAcc.impure
#record_impure ping as ping.impure
#record_impure pong as pong.impure

end CertiLeanTest.Readback.CertiLeanEq

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source
open CertiLean.Source.Model CertiLean.Source.Readback CertiLean.Source.Corpus
open CertiLean.Source.Claim

namespace CertiLeanTest.Readback.CertiLeanEq

/-! ## `UInt32` arithmetic -/

/-- The recorded program of `cube`. -/
noncomputable def progCube : Program := ⟨[cube.impure], [``UInt32.mul]⟩

theorem progCube_guard : Guard.check progCube = true := by decide

theorem cube_semCall (x : UInt32) (s : rt.State) :
    semCall (closedCall progCube.decls prim enter leave) ``cube [.scalar (.uint32 x)] s =
      some (s, .scalar (.uint32 (cube x))) := by
  certilean_eq progCube_guard

/-- Partial correctness at the source for `cube`. -/
theorem cube_partialCorrect :
    PartialCorrect (sourceRun progCube ``cube)
      (specInputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_covers _ cube))
      (specOutputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_distinguishes _ cube fun _ _ => True)) cube :=
  uint32_partialCorrect_of_semCall progCube_guard _ cube cube_semCall

/-- The existential form at the source for `cube`, without the guard. -/
example :
    ReturnsCorrectly (sourceRun progCube ``cube)
      (specInputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_covers _ cube))
      (specOutputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_distinguishes _ cube fun _ _ => True)) cube :=
  uint32_returnsCorrectly_of_semCall _ cube cube_semCall

/-- The recorded program of `affine`. -/
noncomputable def progAffine : Program := ⟨[affine.impure], [``UInt32.mul, ``UInt32.add]⟩

theorem progAffine_guard : Guard.check progAffine = true := by decide

theorem affine_semCall (x y : UInt32) (s : rt.State) :
    semCall (closedCall progAffine.decls prim enter leave) ``affine
      [.scalar (.uint32 x), .scalar (.uint32 y)] s =
        some (s, .scalar (.uint32 (affine x y))) := by
  certilean_eq progAffine_guard

/-! ## Matches -/

/-- The recorded program of `pick`. -/
noncomputable def progPick : Program := ⟨[pick.impure], [``UInt32.mul, ``UInt32.add]⟩

theorem progPick_guard : Guard.check progPick = true := by decide

theorem pick_semCall (b : Bool) (x : UInt32) (s : rt.State) :
    semCall (closedCall progPick.decls prim enter leave) ``pick [boolVal b, .scalar (.uint32 x)] s =
      some (s, .scalar (.uint32 (pick b x))) := by
  cases b <;> certilean_eq progPick_guard

/-- Partial correctness at the source for `pick`. -/
theorem pick_partialCorrect :
    PartialCorrect (sourceRun progPick ``pick)
      (specInputs (uint32Spec (fun a : Bool × UInt32 => [boolVal a.1, .scalar (.uint32 a.2)])
        fun a => pick a.1 a.2) (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun a : Bool × UInt32 => [boolVal a.1, .scalar (.uint32 a.2)])
        fun a => pick a.1 a.2) (uint32Spec_distinguishes _ _ fun _ _ => True))
      fun a => pick a.1 a.2 :=
  uint32_partialCorrect_of_semCall progPick_guard _ _ fun a => pick_semCall a.1 a.2

/-- The recorded program of `Dir.weight`. -/
noncomputable def progDir : Program := ⟨[Dir.weight.impure], []⟩

theorem progDir_guard : Guard.check progDir = true := by decide

theorem weight_semCall (d : Dir) (s : rt.State) :
    semCall (closedCall progDir.decls prim enter leave) ``Dir.weight
      [.scalar (.uint8 d.ctorIdx.toUInt8)] s = some (s, .scalar (.uint32 d.weight)) := by
  cases d <;> certilean_eq progDir_guard

/-- Partial correctness at the source for `Dir.weight`. -/
theorem weight_partialCorrect :
    PartialCorrect (sourceRun progDir ``Dir.weight)
      (specInputs (uint32Spec (fun d : Dir => [.scalar (.uint8 d.ctorIdx.toUInt8)]) Dir.weight)
        (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun d : Dir => [.scalar (.uint8 d.ctorIdx.toUInt8)]) Dir.weight)
        (uint32Spec_distinguishes _ _ fun _ _ => True)) Dir.weight :=
  uint32_partialCorrect_of_semCall progDir_guard _ _ weight_semCall

/-- The recorded program of `isSomeW`. -/
noncomputable def progIsSome : Program := ⟨[isSomeW.impure], []⟩

theorem progIsSome_guard : Guard.check progIsSome = true := by decide

theorem isSomeW_none_semCall (s : rt.State) :
    semCall (closedCall progIsSome.decls prim enter leave) ``isSomeW [.tagged 0] s =
      some (s, .scalar (.uint32 (isSomeW none))) := by
  certilean_eq progIsSome_guard

theorem isSomeW_some_semCall (s : rt.State) (a : Nat) (o : HeapObject)
    (ho : State.heap s a = some o) (ht : o.header.tag = 1) (x : UInt32) :
    semCall (closedCall progIsSome.decls prim enter leave) ``isSomeW [.heap a] s =
      some (s, .scalar (.uint32 (isSomeW (some x)))) := by
  certilean_eq progIsSome_guard *

/-- `getOr0` reads the field of `some x`: the guard rejects its program. -/
theorem progGetOr0_guard : Guard.check ⟨[getOr0.impure], []⟩ = false := by decide

/-! ## A decided branch -/

/-- The recorded program of `eqSel`. -/
noncomputable def progEqSel : Program := ⟨[eqSel.impure], [``UInt32.decEq, ``UInt32.add]⟩

theorem progEqSel_guard : Guard.check progEqSel = true := by decide

theorem eqSel_semCall (x y : UInt32) (s : rt.State) :
    semCall (closedCall progEqSel.decls prim enter leave) ``eqSel
      [.scalar (.uint32 x), .scalar (.uint32 y)] s =
        some (s, .scalar (.uint32 (eqSel x y))) := by
  certilean_eq progEqSel_guard [eqSel]

/-! ## Recursion -/

/-- The recorded program of `powN`. -/
noncomputable def progPowN : Program := ⟨[powN.impure], [``Nat.decEq, ``Nat.sub, ``UInt32.mul]⟩

theorem progPowN_guard : Guard.check progPowN = true := by decide

theorem powN_semCall (n : Nat) (h : n < bound) (x : UInt32) (s : rt.State) :
    semCall (closedCall progPowN.decls prim enter leave) ``powN
      [.tagged n, .scalar (.uint32 x)] s = some (s, .scalar (.uint32 (powN n x))) := by
  certilean_eq_induct progPowN_guard (powN n x) generalizing s [powN]

/-- Partial correctness at the source for `powN` on tagged (small) `Nat`s. -/
theorem powN_partialCorrect :
    PartialCorrect (sourceRun progPowN ``powN)
      (specInputs (uint32Spec (fun a : {n // n < bound} × UInt32 =>
          [.tagged a.1.1, .scalar (.uint32 a.2)]) fun a => powN a.1.1 a.2)
        (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun a : {n // n < bound} × UInt32 =>
          [.tagged a.1.1, .scalar (.uint32 a.2)]) fun a => powN a.1.1 a.2)
        (uint32Spec_distinguishes _ _ fun _ _ => True))
      fun a => powN a.1.1 a.2 :=
  uint32_partialCorrect_of_semCall progPowN_guard _ _ fun a => powN_semCall a.1.1 a.1.2 a.2

/-- The recorded program of `sumAcc`. -/
noncomputable def progSumAcc : Program := ⟨[sumAcc.impure], [``Nat.decEq, ``Nat.sub, ``Nat.add]⟩

theorem progSumAcc_guard : Guard.check progSumAcc = true := by decide

theorem sumAcc_semCall (n acc : Nat) (h : n + acc < bound) (s : rt.State) :
    semCall (closedCall progSumAcc.decls prim enter leave) ``sumAcc [.tagged n, .tagged acc] s =
      some (s, .tagged (sumAcc n acc)) := by
  certilean_eq_induct progSumAcc_guard (sumAcc n acc) generalizing s [sumAcc]

open EvenMCheck in
theorem evenM_oddM_semCall :
    (∀ n, n < bound → ∀ s : rt.State,
      semCall (closedCall programEvenM7.decls prim enter leave) ``evenM [.tagged n] s =
        some (s, boolVal (evenM n))) ∧
    (∀ n, n < bound → ∀ s : rt.State,
      semCall (closedCall programEvenM7.decls prim enter leave) ``oddM [.tagged n] s =
        some (s, boolVal (oddM n))) := by
  certilean_eq_induct programEvenM7_guard using evenM.mutual_induct [evenM, oddM]

/-- The recorded program of `ping` and `pong`. -/
noncomputable def progPing : Program :=
  ⟨[ping.impure, pong.impure], [``Nat.decEq, ``Nat.sub, ``Nat.add]⟩

theorem progPing_guard : Guard.check progPing = true := by decide

theorem ping_pong_semCall :
    (∀ n acc, 3 * n + acc < bound → ∀ s : rt.State,
      semCall (closedCall progPing.decls prim enter leave) ``ping [.tagged n, .tagged acc] s =
        some (s, .tagged (ping n acc))) ∧
    (∀ n acc k, k ≤ 2 → 3 * n + acc + k < bound → ∀ s : rt.State,
      semCall (closedCall progPing.decls prim enter leave) ``pong
          [.tagged n, .tagged acc, .tagged k] s =
        some (s, .tagged (pong n acc k))) := by
  certilean_eq_induct progPing_guard using ping.mutual_induct [ping, pong]

open EvenMCheck in
/-- Partial correctness at the source for `evenM` on tagged (small) `Nat`s, with the result as `boolVal`. -/
theorem evenM_partialCorrect :
    PartialCorrect (sourceRun programEvenM7 ``evenM)
      (specInputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => evenM n.1) (valueSpec_covers _ _ _))
      (specOutputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => evenM n.1) (valueSpec_distinguishes _ (fun _ _ => boolVal_inj) _ fun _ _ => True))
      fun n => evenM n.1 :=
  value_partialCorrect_of_semCall programEvenM7_guard _ (fun _ _ => boolVal_inj) _ fun n s =>
    evenM_oddM_semCall.1 n.1 n.2 s

open EvenMCheck in
/-- Partial correctness at the source for `oddM` on tagged (small) `Nat`s, with the result as `boolVal`. -/
theorem oddM_partialCorrect :
    PartialCorrect (sourceRun programEvenM7 ``oddM)
      (specInputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => oddM n.1) (valueSpec_covers _ _ _))
      (specOutputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => oddM n.1) (valueSpec_distinguishes _ (fun _ _ => boolVal_inj) _ fun _ _ => True))
      fun n => oddM n.1 :=
  value_partialCorrect_of_semCall programEvenM7_guard _ (fun _ _ => boolVal_inj) _ fun n s =>
    evenM_oddM_semCall.2 n.1 n.2 s

/-! ## The validator -/

/-- `Dir.weight` on every input from the empty state, by kernel evaluation. -/
theorem weight_validate (d : Dir) : ∃ s', closedCall progDir.decls prim enter leave ``Dir.weight
    [.scalar (.uint8 d.ctorIdx.toUInt8)] State.empty s' (.scalar (.uint32 d.weight)) :=
  validate_sound_all (enc := fun d : Dir => [.scalar (.uint8 d.ctorIdx.toUInt8)])
    (out := fun d => .scalar (.uint32 d.weight)) (n := 1) (xs := [.north, .east, .south, .west])
    (by decide) (fun d => by cases d <;> simp) d

example : validate progCube ``cube 1 (fun x : UInt32 => [.scalar (.uint32 x)])
    (fun x => .scalar (.uint32 (cube x))) [0, 1, 7, 0xFFFFFFFF] = true := by decide

example : validate progPowN ``powN 4 (fun x : Nat × UInt32 => [.tagged x.1, .scalar (.uint32 x.2)])
    (fun x => .scalar (.uint32 (powN x.1 x.2))) [(0, 5), (3, 2)] = true := by decide

/-- A failed validation: `cube 2` is not `2 * 2`. -/
example : validate progCube ``cube 1 (fun x : UInt32 => [.scalar (.uint32 x)])
    (fun x => .scalar (.uint32 (x * x))) [2] = false := by decide

/-- Fuel `3` does not reach the base case of `powN 3`. -/
example : validate progPowN ``powN 3 (fun x : Nat × UInt32 => [.tagged x.1, .scalar (.uint32 x.2)])
    (fun x => .scalar (.uint32 (powN x.1 x.2))) [(3, 2)] = false := by decide

/-! ## A residual -/

/-- A false claim: `certilean_eq` evaluates the body and leaves `x * x * x = x * x` open (it does
not use the hypothesis `h`). -/
example (x : UInt32) (s : rt.State) (h : x * x * x = x * x) :
    semCall (closedCall progCube.decls prim enter leave) ``cube [.scalar (.uint32 x)] s =
      some (s, .scalar (.uint32 (x * x))) := by
  certilean_eq progCube_guard
  guard_target =ₛ x * x * x = x * x
  exact h

end CertiLeanTest.Readback.CertiLeanEq
