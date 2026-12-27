/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.Rows.Inline.Exclusive
public import CertiLean.Contract.StepsTo

/-!
# Ownership tests in counted programs

An external occurrence of `lean_is_exclusive_obj` has the same behavior as
its inline definition (`ExclusiveCall.reads`). It uses only the existing count
invariant. The caller can have any additional memory invariants.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.OwnerCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (OwnerOp)
open CertiLean.Tactic.Header.Inline

/-- The object is borrowed and its exclusiveness is returned as an unboxed Boolean. -/
def entry : Contract.Entry where
  spec := ⟨OwnerOp.exclusive.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    ScalarClight.uint8Type⟩
  rule _ := ExclusiveCall

/-- The count of the object, or the tag bit of its word, tells the result. -/
theorem det_exclusiveCall : Contract.Det ExclusiveCall := by
  intro args m v v' out out' first second
  cases first with
  | tagged odd =>
    cases second
    exact ⟨rfl, rfl⟩
  | heap valid load =>
    cases second with
    | heap valid' load' =>
      cases Option.some.inj (load.symm.trans load')
      exact ⟨rfl, rfl⟩

instance entry_exact : entry.Exact := .of_one fun first second => det_exclusiveCall first second

def callee (_ : OwnerOp) : Clight.Fundef :=
  entry.fundef

/-- The required external prototype, checked against the generated C declarations. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : OwnerOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- The load changes neither the state nor its memory. The table's full erasure
mask presents the same argument as the short mask of the inline body. -/
theorem refines {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : OwnerOp} {vs s t r} (step : op.Step vs s t r) :
    RuleRefines (WithCounts 0 good) ids ExclusiveCall (presentBy op.dropped vs) s t r := by
  cases (OwnerOp.Step.result step).1
  intro _ _ _ _ relation tied _ related
  have mask : presentBy isExclusiveObj.dropped vs = presentBy op.dropped vs := by
    cases vs with
    | nil => rfl
    | cons _ tail => cases tail <;> rfl
  rw [← mask] at related
  obtain ⟨word, call, held⟩ := exclusive_result step relation tied.1 related
  exact ⟨word, _, _, call, .refl relation tied, held⟩

end CertiLean.Tactic.Certify.OwnerCall
