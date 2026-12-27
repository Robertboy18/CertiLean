/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.PushCall

/-! # A two-read persistent array builder at the source machine -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim
open Contract

/-- The first read provides the element, the second the array. Both reads return
published values. The reference-count instructions are the persistent variant. -/
inductive Builder (item array : Name) : Code .impure → Prop where
  | make (first second ret : LetDecl .impure) {n m : Nat} {check₁ check₂ : Bool}
      (load₁ : first.value = .fap item #[]) (load₂ : second.value = .fap array #[])
      (value : ret.value = .fap ``Array.push #[.erased, .fvar second.fvarId, .fvar first.fvarId])
      (apart : first.fvarId.name ≠ second.fvarId.name) :
      Builder item array (.let first (.let second (.inc first.fvarId n check₁ true
        (.inc second.fvarId m check₂ true (.let ret (.return ret.fvarId))))))

/-- Execute both stored reads, the persistent increments and the fresh push. -/
theorem Builder.run {item array : Name} {code : Code .impure} (builder : Builder item array code)
    {stored : Name → Option SourceValue} {a cap vs} {v : SourceValue}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {mem : Memory.State}
    (itemOther : item ≠ ``Array.push) (arrayOther : array ≠ ``Array.push)
    (itemRead : stored item = some v) (arrayRead : stored array = some (.heap a))
    (image : Image w s mem a cap vs)
    (all : ∀ b o, s.heap b = some o → o.header.references = .uncounted)
    (object : CertiLean.Runtime.Value.IsObject v) (live : s.Persistent v)
    (fits : arrayDataOffset + 8 * pushCapacity vs.length cap < UInt64.size) :
    ∃ last, Exec (CertiLean.Runtime.model (primitives stored a cap vs))
      JoinEnv.empty (CertiLean.Source.Model.enter s) code (.returned (.heap s.next) last) ∧
      CertiLean.Source.Model.leave s last = pushed s cap vs v := by
  cases builder with
  | make first second ret load₁ load₂ value apart =>
    let start := CertiLean.Source.Model.enter s
    let one := start.write first.fvarId v
    let two := one.write second.fvarId (.heap a)
    let later := pushed two cap vs v
    have prior : two.read first.fvarId = some v := by
      simp [two, one, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write, apart]
    have last : two.read second.fvarId = some (.heap a) := by
      simp [two, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]
    have persistent : s.Persistent (.heap a) := by
      intro b eq
      cases eq
      exact ⟨_, image.source, rfl⟩
    refine ⟨later.write ret.fvarId (.heap s.next), ?_, rfl⟩
    refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨start, v, ?_, ?_⟩
    · rw [load₁]
      exact .fullApply .nil (Step.read itemOther itemRead live)
    refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨one, .heap a, ?_, ?_⟩
    · rw [load₂]
      exact .fullApply .nil (Step.read (s := one) arrayOther arrayRead persistent)
    refine .increment prior (CertiLean.Runtime.Increment.persistent _ _ _ _) ?_
    refine .increment last (CertiLean.Runtime.Increment.persistent _ _ _ _) ?_
    refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨later, .heap s.next, ?_, ?_⟩
    · rw [value]
      exact .fullApply (.cons .erased (.cons (.fvar last) (.cons (.fvar prior) .nil)))
        (Step.push (s := two) image.source all image.children object live fits)
    have final : (later.write ret.fvarId (.heap s.next)).read ret.fvarId = some (.heap s.next) := by
      simp [CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]
    exact .return final

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
