/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Option.Store

/-!
# Executing the complete optional lookup

A heap index immediately yields the `none` tag. A tagged index runs
the decoder. The sentinel decides, exactly, whether to allocate.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open Utf8Position Utf8Get Utf8Get.Mode
open ObjectBody (object size t1 t2 t3)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {m body now : Memory.State} {v : Reader} {t : TempEnvironment (clightModel p rt)}
    {l : LocalEnvironment (clightModel p rt)} {r : Option Char}
    {s : _root_.String} {n : Nat} {b : Block}

theorem decide_register (r : Option Char) :
    decide (register r = 0xffffffff) = r.isNone := by
  cases r with
  | none => rfl
  | some c =>
    have bad : c.val ≠ 0xffffffff := by
      intro eq
      have h := c.valid
      rw [eq] at h
      exact absurd h (by decide)
    exact decide_eq_false bad

theorem test (read : t t2 = some (.int (register r))) :
    HasValue p rt m v t (.binary .equal (temp t2) (.constInt 0xffffffff uint32Type)
      signedIntType) (Scalar.valueOfBool r.isNone) := by
  have same := (ObjectBody.equal_decide UInt32.toBitVec_inj.mp (register r) 0xffffffff).trans
    (decide_register r)
  exact .binary (.temporary read) (.int _ _)
    (fun _ => congrArg (fun b => some (Scalar.valueOfBool b)) same)

theorem probeBody_run (within : code.In p) (layer : ConstructorRuntimeLayer.Includes rt p ids)
    (entered : m.PreservesExistingBlocks body) (live : m.validBlock b)
    (holds : stringObjectRep.holds m s (.pointer b Offset.zero)) (small : n < Source.Model.bound) :
    BodyRuns p rt code.function l (fun block => body.nextBlock.toNat ≤ block.toNat)
      (fun exit value => ∀ final, Leaves m body exit final →
        answer ids m (String.Pos.Raw.get? s ⟨n⟩) final value)
      true probeBody [] body (vars b n) t := by
  obtain ⟨now, prior, others, call⟩ :=
    (probe_run (rt := rt) (probe_in within) live holds small).run body entered
  have kept : body.PreservesExistingBlocks now := by
    refine ⟨others.frontierMonotone, fun block valid => ?_⟩
    by_cases old : m.validBlock block
    · exact (entered.agrees _ old).symm.trans (prior.agrees _ old)
    · exact others.agrees block valid old
  have sent : HasValues p rt body (vars b n) t [source, position] [object, object] (args b n) :=
    .cons source_value (fun _ => rfl) (.cons position_value (fun _ => rfl) .nil)
  refine .sequence <| .call
    ⟨within.nodup, within.callee (.tail _ (.head _)),
      show cName probe.symbol ∉ [cName "s", cName "i0"] by decide +kernel⟩
    (sent body (.refl _)) (kept.outside _) call <| .next ?_
  generalize String.Pos.Raw.get? s ⟨n⟩ = r
  refine .ifThenElse (decision := r.isNone)
    ((test (r := r) temporary_self) now (.refl _)) ?_ ?_
  · cases r <;> rfl
  cases r with
  | none => exact .return (u := .long 1) rfl rfl (fun _ _ => rfl)
  | some c => exact store_run within layer entered kept temporary_self

/-- A branch of the real scalar test. -/
inductive Index (s : _root_.String) (n : Nat) : Value → Prop
  | immediate (small : n < Source.Model.bound) : Index s n (.long (taggedWord n))
  | heap (block : Block) (past : s.utf8ByteSize ≤ n) : Index s n (.pointer block Offset.zero)

theorem returned {i : Value} (within : code.In p) (data : DataRuntimeIncludes rt p ids)
    (live : m.validBlock b) (holds : stringObjectRep.holds m s (.pointer b Offset.zero))
    (index : Index s n i) :
    Returned p rt code.function [.pointer b Offset.zero, i] m
      (answer ids m (String.Pos.Raw.get? s ⟨n⟩)) := by
  cases index with
  | immediate small =>
    refine returned_of_bodyRuns (show (params.map Prod.fst).Nodup by decide +kernel)
      (byValue_parameters rfl) rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩
      fun {locals temps bodyMemory} entered _ => ?_
    have sent : HasValues p rt bodyMemory (vars b n) temps [position] [object]
        [.long (taggedWord n)] := .cons position_value (fun _ => rfl) .nil
    exact .sequence <| .external
      ⟨within.nodup, within.callee (.head _),
        show Inline.isScalar.1 ∉ [cName "s", cName "i0"] by decide +kernel⟩
      (sent bodyMemory (.refl _)) (.refl _ _)
      (data.isScalar.call (.tagged (MpzGhost.taggedWord_odd small))) <| .next <|
      .ifThenElse (u := .int 0) (decision := false) rfl rfl
        (probeBody_run within data.constructor entered live holds small)
  | heap block past =>
    rw [spec.2 (fun h => Nat.not_lt_of_ge past h.2)]
    refine returned_of_bodyRuns (show (params.map Prod.fst).Nodup by decide +kernel)
      (byValue_parameters rfl) rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩
      fun {locals temps bodyMemory} entered _ => ?_
    have sent : HasValues p rt bodyMemory
        (declaredParameterValue? params [.pointer b Offset.zero, .pointer block Offset.zero])
        temps [position] [object] [.pointer block Offset.zero] :=
      .cons (.second (by decide +kernel) ObjectBody.object_same) (fun _ => rfl) .nil
    exact .sequence <| .external
      ⟨within.nodup, within.callee (.head _),
        show Inline.isScalar.1 ∉ [cName "s", cName "i0"] by decide +kernel⟩
      (sent bodyMemory (.refl _)) (.refl _ _)
      (data.isScalar.call (.heap (by decide))) <| .next <|
      .ifThenElse (u := .int 1) (decision := true) rfl rfl <|
      .return (u := .long 1) rfl rfl (fun _ _ => rfl)

end CertiLean.Tactic.Header.Inline.Utf8Option
