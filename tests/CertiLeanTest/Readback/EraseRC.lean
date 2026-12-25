/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.EraseRC
import CertiLean.Source.Record
import CertiLean.Tactic.Readback.CertiLeanEq

/-!
# Partial correctness for default-pipeline recordings

Each function is recorded with `#record_impure` under the default compiler pipeline (reference
counting on; only `compiler.extract_closed` is off), so the recorded bodies of `powN`, `evenM` and
`oddM` contain `dec` instructions and borrowed parameters. For each program `P`:

* `Guard.check P.eraseRC = true` and `P.rcScopedDecls = true`, by `decide`;
* the semantic summary of the call in the erasure `P.eraseRC` is computed by `certilean_eq` (and
  `certilean_eq_induct` for `powN`, and `certilean_eq_induct hP using evenM.mutual_induct` on the
  conjunction of the two equations for `evenM`/`oddM`);
* partial correctness at the source for `P` itself is `PartialCorrect (sourceRunRC P f) ...`, obtained from
  `uint32_partialCorrect_of_semCall` / `value_partialCorrect_of_semCall` on the erasure and
  `PartialCorrect.ofEraseRC`; for `cube` the existential form `ReturnsCorrectly (sourceRunRC P f)`
  also, from `uint32_returnsCorrectly_of_semCall` and `ReturnsCorrectly.ofEraseRC` (which needs
  `P.rcScopedDecls = true`).

`sourceRunRC P f` is the closed run of `P` on `ghostRC Model.rt`, where `inc`, `dec` and `del`
keep the state; the statements say nothing about reference counts. The validator `validate`
applies to the erasure (`decide`), and `Model.closedCall_ghost_of_eraseRC` moves its run to `P`.
-/

set_option compiler.extract_closed false

namespace CertiLeanTest.Readback.EraseRC

/-- `UInt32` arithmetic. -/
def cube (x : UInt32) : UInt32 := x * x * x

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

/-- Structural recursion on `Nat`; the compiled body decrements the predecessor after the call. -/
def powN : Nat → UInt32 → UInt32
  | 0, _ => 1
  | n + 1, x => x * powN n x

mutual
/-- Parity by mutual structural recursion, with `oddM`. -/
def evenM : Nat → Bool
  | 0 => true
  | n + 1 => oddM n

/-- Odd parity by mutual structural recursion, with `evenM`. -/
def oddM : Nat → Bool
  | 0 => false
  | n + 1 => evenM n
end

#record_impure cube as cube.impure
#record_impure pick as pick.impure
#record_impure Dir.weight as Dir.weight.impure
#record_impure powN as powN.impure
#record_impure evenM as evenM.impure
#record_impure oddM as oddM.impure

end CertiLeanTest.Readback.EraseRC

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime CertiLean.Source
open CertiLean.Source.Model CertiLean.Source.Readback CertiLean.Source.Claim

namespace CertiLeanTest.Readback.EraseRC

/-! ## The recordings contain reference counting -/

/-- The erasure changes the recorded body of `powN` (it has a `dec`). -/
example : (eraseRCDecl powN.impure).value ≠ powN.impure.value := by
  simp [powN.impure, eraseRCDecl, eraseRC, eraseRCCases, eraseRCAlts, eraseRCAltList, eraseRCAlt]

/-- The erasure changes the recorded body of `evenM` (it has a `dec`). -/
example : (eraseRCDecl evenM.impure).value ≠ evenM.impure.value := by
  simp [evenM.impure, eraseRCDecl, eraseRC, eraseRCCases, eraseRCAlts, eraseRCAltList, eraseRCAlt]

/-! ## `UInt32` arithmetic -/

/-- The recorded program of `cube`. -/
noncomputable def progCube : Program := ⟨[cube.impure], [``UInt32.mul]⟩

theorem progCube_guard : Guard.check progCube.eraseRC = true := by decide

theorem progCube_rcScoped : progCube.rcScopedDecls = true := by decide

theorem cube_semCall (x : UInt32) (s : rt.State) :
    semCall (closedCall progCube.eraseRC.decls prim enter leave) ``cube
      [.scalar (.uint32 x)] s = some (s, .scalar (.uint32 (cube x))) := by
  certilean_eq progCube_guard

/-- Partial correctness at the source for the default-pipeline `cube`. -/
theorem cube_partialCorrect :
    PartialCorrect (sourceRunRC progCube ``cube)
      (specInputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_covers _ cube))
      (specOutputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_distinguishes _ cube fun _ _ => True)) cube :=
  .ofEraseRC (uint32_partialCorrect_of_semCall progCube_guard _ cube cube_semCall)

/-- The existential form at the source for the default-pipeline `cube`. -/
theorem cube_returnsCorrectly :
    ReturnsCorrectly (sourceRunRC progCube ``cube)
      (specInputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_covers _ cube))
      (specOutputs (uint32Spec (fun x => [.scalar (.uint32 x)]) cube)
        (uint32Spec_distinguishes _ cube fun _ _ => True)) cube :=
  .ofEraseRC progCube_rcScoped (uint32_returnsCorrectly_of_semCall _ cube cube_semCall)

/-! ## Matches -/

/-- The recorded program of `pick`. -/
noncomputable def progPick : Program := ⟨[pick.impure], [``UInt32.mul, ``UInt32.add]⟩

theorem progPick_guard : Guard.check progPick.eraseRC = true := by decide

theorem progPick_rcScoped : progPick.rcScopedDecls = true := by decide

theorem pick_semCall (b : Bool) (x : UInt32) (s : rt.State) :
    semCall (closedCall progPick.eraseRC.decls prim enter leave) ``pick
      [boolVal b, .scalar (.uint32 x)] s = some (s, .scalar (.uint32 (pick b x))) := by
  cases b <;> certilean_eq progPick_guard

/-- Partial correctness at the source for the default-pipeline `pick`. -/
theorem pick_partialCorrect :
    PartialCorrect (sourceRunRC progPick ``pick)
      (specInputs (uint32Spec (fun a : Bool × UInt32 => [boolVal a.1, .scalar (.uint32 a.2)])
        fun a => pick a.1 a.2) (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun a : Bool × UInt32 => [boolVal a.1, .scalar (.uint32 a.2)])
        fun a => pick a.1 a.2) (uint32Spec_distinguishes _ _ fun _ _ => True))
      fun a => pick a.1 a.2 :=
  .ofEraseRC
    (uint32_partialCorrect_of_semCall progPick_guard _ _ fun a => pick_semCall a.1 a.2)

/-- The recorded program of `Dir.weight`. -/
noncomputable def progDir : Program := ⟨[Dir.weight.impure], []⟩

theorem progDir_guard : Guard.check progDir.eraseRC = true := by decide

theorem progDir_rcScoped : progDir.rcScopedDecls = true := by decide

theorem weight_semCall (d : Dir) (s : rt.State) :
    semCall (closedCall progDir.eraseRC.decls prim enter leave) ``Dir.weight
      [.scalar (.uint8 d.ctorIdx.toUInt8)] s = some (s, .scalar (.uint32 d.weight)) := by
  cases d <;> certilean_eq progDir_guard

/-- Partial correctness at the source for the default-pipeline `Dir.weight`. -/
theorem weight_partialCorrect :
    PartialCorrect (sourceRunRC progDir ``Dir.weight)
      (specInputs (uint32Spec (fun d : Dir => [.scalar (.uint8 d.ctorIdx.toUInt8)]) Dir.weight)
        (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun d : Dir => [.scalar (.uint8 d.ctorIdx.toUInt8)]) Dir.weight)
        (uint32Spec_distinguishes _ _ fun _ _ => True)) Dir.weight :=
  .ofEraseRC (uint32_partialCorrect_of_semCall progDir_guard _ _ weight_semCall)

/-! ## Recursion with `dec` -/

/-- The recorded program of `powN`. -/
noncomputable def progPowN : Program := ⟨[powN.impure], [``Nat.decEq, ``Nat.sub, ``UInt32.mul]⟩

theorem progPowN_guard : Guard.check progPowN.eraseRC = true := by decide

theorem progPowN_rcScoped : progPowN.rcScopedDecls = true := by decide

theorem powN_semCall (n : Nat) (h : n < bound) (x : UInt32) (s : rt.State) :
    semCall (closedCall progPowN.eraseRC.decls prim enter leave) ``powN
      [.tagged n, .scalar (.uint32 x)] s = some (s, .scalar (.uint32 (powN n x))) := by
  certilean_eq_induct progPowN_guard (powN n x) generalizing s [powN]

/-- Partial correctness at the source for the default-pipeline `powN` on tagged (small) `Nat`s. -/
theorem powN_partialCorrect :
    PartialCorrect (sourceRunRC progPowN ``powN)
      (specInputs (uint32Spec (fun a : {n // n < bound} × UInt32 =>
          [.tagged a.1.1, .scalar (.uint32 a.2)]) fun a => powN a.1.1 a.2)
        (uint32Spec_covers _ _))
      (specOutputs (uint32Spec (fun a : {n // n < bound} × UInt32 =>
          [.tagged a.1.1, .scalar (.uint32 a.2)]) fun a => powN a.1.1 a.2)
        (uint32Spec_distinguishes _ _ fun _ _ => True))
      fun a => powN a.1.1 a.2 :=
  .ofEraseRC
    (uint32_partialCorrect_of_semCall progPowN_guard _ _ fun a => powN_semCall a.1.1 a.1.2 a.2)

/-- The recorded program of `evenM` and `oddM`. -/
noncomputable def progEvenM : Program := ⟨[evenM.impure, oddM.impure], [``Nat.decEq, ``Nat.sub]⟩

theorem progEvenM_guard : Guard.check progEvenM.eraseRC = true := by decide

theorem progEvenM_rcScoped : progEvenM.rcScopedDecls = true := by decide

theorem evenM_oddM_semCall :
    (∀ n, n < bound → ∀ s : rt.State,
      semCall (closedCall progEvenM.eraseRC.decls prim enter leave) ``evenM [.tagged n] s =
        some (s, boolVal (evenM n))) ∧
    (∀ n, n < bound → ∀ s : rt.State,
      semCall (closedCall progEvenM.eraseRC.decls prim enter leave) ``oddM [.tagged n] s =
        some (s, boolVal (oddM n))) := by
  certilean_eq_induct progEvenM_guard using evenM.mutual_induct [evenM, oddM]

/-- Partial correctness at the source for the default-pipeline `evenM` on tagged (small) `Nat`s. -/
theorem evenM_partialCorrect :
    PartialCorrect (sourceRunRC progEvenM ``evenM)
      (specInputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => evenM n.1) (valueSpec_covers _ _ _))
      (specOutputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => evenM n.1) (valueSpec_distinguishes _ (fun _ _ => boolVal_inj) _ fun _ _ => True))
      fun n => evenM n.1 :=
  .ofEraseRC
    (value_partialCorrect_of_semCall progEvenM_guard _ (fun _ _ => boolVal_inj) _ fun n s =>
      evenM_oddM_semCall.1 n.1 n.2 s)

/-- Partial correctness at the source for the default-pipeline `oddM` on tagged (small) `Nat`s. -/
theorem oddM_partialCorrect :
    PartialCorrect (sourceRunRC progEvenM ``oddM)
      (specInputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => oddM n.1) (valueSpec_covers _ _ _))
      (specOutputs (valueSpec (fun n : {n // n < bound} => [.tagged n.1]) boolVal
        fun n => oddM n.1) (valueSpec_distinguishes _ (fun _ _ => boolVal_inj) _ fun _ _ => True))
      fun n => oddM n.1 :=
  .ofEraseRC
    (value_partialCorrect_of_semCall progEvenM_guard _ (fun _ _ => boolVal_inj) _ fun n s =>
      evenM_oddM_semCall.2 n.1 n.2 s)

/-! ## The validator on the erasure -/

/-- `powN 3 2 = 8` by kernel evaluation of the erasure, moved to the default-pipeline program. -/
example : ∃ s', closedCall (rt := ghostRC rt) progPowN.decls prim enter leave ``powN
    [.tagged 3, .scalar (.uint32 2)] State.empty s' (.scalar (.uint32 8)) := by
  obtain ⟨_, s', h, rfl⟩ := validate_root (P := progPowN.eraseRC) (f := ``powN)
    (vs := [.tagged 3, .scalar (.uint32 2)]) (r := .scalar (.uint32 8)) (n := 4) (by decide)
  exact ⟨s', closedCall_ghost_of_eraseRC (Program.rcScopedDecls_sound progPowN_rcScoped) h⟩

/-- `evenM 7 = false` by kernel evaluation of the erasure, moved to the default-pipeline program. -/
example : ∃ s', closedCall (rt := ghostRC rt) progEvenM.decls prim enter leave ``evenM
    [.tagged 7] State.empty s' (boolVal false) := by
  obtain ⟨_, s', h, rfl⟩ := validate_root (P := progEvenM.eraseRC) (f := ``evenM)
    (vs := [.tagged 7]) (r := boolVal false) (n := 8) (by decide)
  exact ⟨s', closedCall_ghost_of_eraseRC (Program.rcScopedDecls_sound progEvenM_rcScoped) h⟩

end CertiLeanTest.Readback.EraseRC
