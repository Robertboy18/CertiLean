/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.SetBang
public import CertiLean.Contract.Rows.Inline.Calls
public import CertiLean.Source.Claim.OwnedExtension
public import CertiLean.Tactic.Certify.Calls.Owner
public import CertiLean.Tactic.Certify.Route.Arrays

/-! # Checked array stores at the ordinary counted tie

The target contract covers a release of any old element and a write on any
array that the counted array rules can update, including copies. These use
the same heap permissions as the counted `Array.set` rule. No new header
invariant is needed.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.OwnedCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayOp OwnedOp)
open CertiLean.Tactic.Header CertiLean.Tactic.Header.Inline

/-- The counted step computes the value of the Lean function, including when
the runtime allocates a copy and when it releases a heap element. -/
theorem within : Step.Within OwnedOp.SetBang (.calls @_root_.Array.set!.{0}) := by
  rintro _ _ _ _ wf ⟨α, a, i, v, rfl, step⟩
  rcases ArrayOp.countedSet_iff.mp step with ⟨store, rfl⟩ | ⟨_, _, copy, store, rfl⟩
  · obtain ⟨_, _, c, xs, _, _, found, -, payload, -, -, -, -, -, rfl⟩ := store
    obtain ⟨length, array⟩ := exists_array wf found payload
    refine ⟨α, _, rfl, xs.toArray, _, _, rfl, array, i, _, _, rfl, .inl rfl, v, _, _, rfl, rfl,
      rfl, .of_replace ⟨c, ?_⟩⟩
    simp [_root_.Array.set!, length]
  · obtain ⟨_, c, xs, found, payload, new⟩ := copy.lookup
    obtain ⟨_, _, _, _, _, _, now, -, held, -, -, -, -, -, rfl⟩ := store
    cases Option.some.inj (now.symm.trans new)
    cases held
    obtain ⟨-, array⟩ := exists_array wf found payload
    refine ⟨α, _, rfl, xs.toArray, _, _, rfl, array, i, _, _, rfl, .inl rfl, v, _, _, rfl, rfl,
      rfl, .of_replace ⟨Contract.CopyRule.write.capacity xs.length c, ?_⟩⟩
    simp [_root_.Array.set!]

def callee : OwnedOp → Clight.Fundef
  | .exclusive => OwnerCall.callee .exclusive
  | .setBang => Contract.arraySetBangEntry.fundef

def parameters : OwnedOp → List Clight.CType
  | .exclusive => OwnerCall.entry.spec.arguments
  | .setBang => Contract.arraySetBangEntry.spec.arguments

/-- Each entry found in the emitted program must have the exact external prototype. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : OwnedOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Only modules with a checked store ask the caller for this additional contract. -/
def entries : List Contract.Entry := [Contract.arraySetBangEntry]

/-- The two erasure masks yield exactly the same argument words. The source
step and target rule both check the original index before any copying.
The existing laws construct the release, the slot store and any copy. -/
theorem refines {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {first : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
    (framed : ghost.Framed) [ghost.headed.Route first] (enabled : need.hasArrayCall .set = true)
    {vs s t r} (step : OwnedOp.SetBang vs s t r) :
    RuleRefines (WithCounts 0 (RouteTie need code strings ghost.headed first)) ids
      (Contract.arraySetBangEntry.rule ghost.headed)
      (presentBy OwnedOp.setBang.dropped vs) s t r := by
  obtain ⟨arrays, drops, writes⟩ : need.arrays = true ∧ need.drops = true ∧ need.writes = true := by
    simpa [RouteNeeds.hasArrayCall, show ArrayOp.set.givesArray = true from rfl] using enabled
  have laws := RouteTie.arrayLaws (code := code) (strings := strings) (entry := first)
    framed.headed drops arrays writes
  obtain ⟨_, _, _, _, rfl, store⟩ := step
  exact laws.refines_of_writes (op := .set) rfl rfl (by simp)
    (laws.toArrayWriteLaws.set (RouteTie.releasesObjects framed drops)) store

end CertiLean.Tactic.Certify.OwnedCall
