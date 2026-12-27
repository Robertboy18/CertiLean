/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Task.Frame
public import CertiLean.Contract.Rows.Inline.TaskBody
public import CertiLean.Contract.Rows.Inline.TaskSource

/-!
# The priority conversion shared by the three task wrappers

Lean 4.37.0 `lean.h` lines 1617–1622 test the tag before unboxing. The
largest unsigned integer is reserved. The slow path releases its argument
even when the overflow came from a tagged natural.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Priority

open ScalarClight (uint8Type uint32Type signedIntType boolType)
open ObjectBody (object size object_same var t1 t2 t3 t4 release returned testScalar Called)
open CertiLean.Source.Model (Answer ForeignParam)
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The C constant `UINT_MAX` on LP64. -/
def limit : Nat := 4294967295

/-- The priority passed to the scheduler, including the overflow case. -/
def word (n : Nat) : UInt32 := if n < limit then UInt32.ofNat n else 4294967294

/-- Every priority up to the largest usable word passes unchanged,
including the request for a dedicated worker. -/
theorem word_value (n : Nat) : (word n).toNat = min n (limit - 1) := by
  unfold word
  split
  · rename_i h
    rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide)), Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]
    rfl

/-- Only the reference-count effect of `lean_dec` on the priority is needed. -/
def drop : Contract.Entry where
  spec := ⟨"lean_dec", [object], .void⟩
  rule _ args m v out := ∃ x, args = [x] ∧ v = .undefined ∧ Contract.DecrementWord m x out

/-- The decrement of a given argument is deterministic. -/
instance drop_exact : drop.Exact := .of_one fun first second => by
  obtain ⟨_, rfl, rfl, left⟩ := first
  obtain ⟨_, eq, rfl, right⟩ := second
  cases eq
  exact ⟨rfl, left.functional right⟩

/-- The short-circuit test and the two returns of `lean_task_prio_of_nat`. -/
def code : Code where
  symbol := "lean_task_prio_of_nat"
  function := {
    returnType := uint32Type
    callingConvention := Clight.defaultCallingConvention
    parameters := [(cName "prio", object)]
    variables := []
    temporaries := [(t4, size), (t3, size), (t2, uint8Type), (t1, signedIntType)]
    body :=
      let p := var "prio" object
      let max := Clight.Expr.constInt 4294967295 uint32Type
      .sequence (.sequence (Clight.Statement.makeSeq [
          testScalar t2 p,
          .ifThenElse (.tempVariable t2 uint8Type)
            (Clight.Statement.makeSeq [
              (Called.mk t3 Inline.unbox.1 ObjectBody.unbox [p]).statement,
              .setTemp t1 (.cast (.binary .less (.tempVariable t3 size)
                max signedIntType) boolType)])
            (.setTemp t1 ScalarClight.zero)])
        (.ifThenElse (.tempVariable t1 signedIntType)
          (returned [⟨t4, Inline.unbox.1, ObjectBody.unbox, [p]⟩]
            (.cast (.tempVariable t4 size) uint32Type)) .skip)) <|
      .sequence (release p) <|
      returned [] (.binary .sub max ScalarClight.one uint32Type) }
  callees := [Inline.isScalar, Inline.unbox, coldFunction drop]
  contracts := [drop]

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {m : Memory.State} {n : Nat}

/-- For a tagged input the slow path still calls `lean_dec`, which leaves
memory alone. For a small input the fast path unboxes a second time. -/
theorem tagged (within : code.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf code.contracts runtime ghost)
    (small : n < Source.Model.bound) :
    Reads program runtime m code.function [.long (taggedWord n)] (.int (word n)) := by
  have compares (memory : Memory.State) : (clightModel program runtime).binary .less
      (.long (UInt64.ofNat n)) size (.int 4294967295) uint32Type memory =
        some (Scalar.valueOfBool (decide (n < limit))) :=
    ObjectBody.less_words (n := limit) (Nat.lt_trans small (by decide)) (by decide) memory
  have test (b : Bool) (memory : Memory.State) : (clightModel program runtime).boolValue
      (Scalar.valueOfBool b) signedIntType memory = some b := by cases b <;> rfl
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .sequence <| .sequence <| .next <|
    .external ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil)
      (fun _ _ => ⟨_, layer.call (.tagged (MpzGhost.taggedWord_odd small))⟩) <| .next <|
    .ifThenElse true (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) (ObjectBody.unbox_reads small) <| .next <|
    .setTemp (.cast (.binary (.temporary (ite_eq_left rfl)) (.int 4294967295 _) compares)
      (v := Scalar.valueOfBool (decide (n < limit))) fun _ => by
        cases decide (n < limit) <;> rfl) <| .next <|
    .ifThenElse (decide (n < limit)) (.temporary (ite_eq_left rfl)) (test _) ?_
  by_cases h : n < limit
  · rw [ite_eq_left (decide_eq_true h), word, ite_eq_left h]
    exact .sequence <| .sequence <| .next <|
      .call ⟨within.nodup, within.callee (.tail _ (.head _)), by decide +kernel⟩
        (.cons (.first object_same) (fun _ => rfl) .nil) (ObjectBody.unbox_reads small) <| .next <|
      .return (.cast (.temporary (ite_eq_left rfl)) (v := .int (UInt32.ofNat n))
        fun _ => congrArg (some ∘ Value.int) (UInt64.toUInt32_ofNat (n := n))) fun _ => rfl
  · rw [ite_eq_right (by simpa using h), word, ite_eq_right h]
    exact .next <| .sequence <| .sequence <| .next <|
      .externalUpdates ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
        (.cons (.first object_same) (fun _ => rfl) .nil)
        (.of_keeps fun _ _ => ⟨_, contracts.exact (entry := drop) (.head _)
          ⟨_, rfl, rfl, .tagged _ _⟩⟩) <| .next <|
      .sequence <| .next <|
      .return (.binary (.int 4294967295 _) (.int 1 _) (v := .int 4294967294)
        fun _ => rfl) fun _ => rfl

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {w : BlockAllocation} {s u : CertiLean.Runtime.State} {p : SourceValue} {v : Value}

/-- On a heap natural the conjunction short-circuits before unboxing. The
decrement may release the MPZ block, preserving both the caller and this frame. -/
private theorem heap {a : SourceAddress}
    (within : code.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf code.contracts runtime ghost)
    (jump : KeepsJumpUp good) (releases : ReleasesObjects good)
    (relation : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (valid : ∀ b, reserved b → m.validBlock b) (related : w.ValueRelation (.heap a) v)
    (release : CertiLean.Runtime.SynchronousRelease [.heap a] s [] u) :
    ∃ out later, StepsTo good ids reserved w m later u out ∧
      CallReturns program runtime code.function [v] m out (.int 4294967294) := by
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  obtain ⟨_, out, later, steps, rfl, ran⟩ := CallFrame.run
    (fn := code.function) (args := [.pointer (w.embedding a) Offset.zero])
    (program := program) (runtime := runtime)
    (post := fun _ result => result = .int 4294967294) (t := u) jump relation held valid
    (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ (by
      intro locals temps inner start Q ext rel tied _ done
      obtain ⟨after, dec, step⟩ := releases.exists_decrementWord rel tied
        (.transport ext related) trivial release
      exact .sequence <| .sequence <| .sequence <| .sequence <| .next <|
        .external ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
          rfl (.refl _ _) (layer.call (.heap (by decide))) <| .next <|
        .ifThenElse (decision := false) rfl rfl <| .setTemp rfl <| .next <|
        .ifThenElse (decision := false) rfl rfl <| .next <|
        .sequence <| .sequence <| .next <|
        .external ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
          rfl (CallFrame.outside step.frame)
          (contracts.exact (entry := drop) (.head _) ⟨_, rfl, rfl, dec⟩) <| .next <|
        .sequence <| .next <| .return rfl rfl (done _ _ ⟨_, step, rfl⟩))
  exact ⟨out, later, steps, ran⟩

/-- All natural inputs, including the boundary and arbitrarily large MPZs. -/
theorem run (within : code.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf code.contracts runtime ghost)
    (jump : KeepsJumpUp good) (releases : ReleasesObjects good)
    (relation : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (valid : ∀ b, reserved b → m.validBlock b) (related : w.ValueRelation p v)
    (nat : (Answer.natural n).At s p)
    (release : CertiLean.Runtime.SynchronousRelease [p] s [] u) :
    ∃ out later, StepsTo good ids reserved w m later u out ∧
      CallReturns program runtime code.function [v] m out (.int (word n)) := by
  rw [Answer.At] at nat
  split at nat
  · subst p
    obtain ⟨small, rfl⟩ := related.bound_of_tagged
    obtain rfl := Start.release_tagged release
    obtain ⟨out, kept, _, ran⟩ := (tagged within layer contracts small).run m (.refl _)
    obtain ⟨later, ext, _, rel⟩ := relation.preserveTarget kept
    exact ⟨out, later, ⟨ext, kept.preservesReservedBlocks valid, rel,
      jump.keepsPreserveTarget relation ext kept held⟩, ran⟩
  · rename_i big
    obtain ⟨_, _, rfl, -⟩ := nat
    rw [word, ite_eq_right (fun small => big (Nat.lt_trans small (by decide)))]
    exact heap within layer contracts jump releases relation held valid related release

end Task.Priority
end CertiLean.Tactic.Header.Inline
