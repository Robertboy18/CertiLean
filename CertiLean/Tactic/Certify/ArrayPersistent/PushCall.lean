/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Contract.Exact.Array
public import CertiLean.Tactic.Certify.ArrayPersistent.PushFrame

/-!
# The persistent push primitive

The source push allocates a new array without changing the old array or the counts of
its persistent elements. This relation is separate from ArrayOp.Step.push, which requires
an exclusive array with a free slot. Both use the external name lean_array_push.
-/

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

/-- The source calls used by the builder, including the fresh copy of a persistent array. -/
inductive Step (stored : Name → Option SourceValue) (a : SourceAddress) (cap : Nat)
    (vs : List SourceValue) : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop where
  | read {name : Name} {s : CertiLean.Runtime.State} {v : SourceValue}
      (other : name ≠ ``Array.push) (value : stored name = some v) (live : s.Persistent v) :
      Step stored a cap vs name [] s s v
  | push {s : CertiLean.Runtime.State} {v : SourceValue}
      (found : s.heap a =
        some ((CertiLean.Source.Model.arrayObject cap vs).withReferences .uncounted))
      (all : ∀ b o, s.heap b = some o → o.header.references = .uncounted)
      (children : ∀ y ∈ vs, s.Persistent y) (object : CertiLean.Runtime.Value.IsObject v)
      (live : s.Persistent v)
      (fits : arrayDataOffset + 8 * pushCapacity vs.length cap < UInt64.size) :
      Step stored a cap vs ``Array.push [.erased, .heap a, v] s
        (pushed s cap vs v) (.heap s.next)

/-- Use the standard source operations with the builder’s calls. -/
def primitives (stored : Name → Option SourceValue) (a : SourceAddress) (cap : Nat)
    (vs : List SourceValue) :=
  { CertiLean.Source.Model.prims with call := Step stored a cap vs }

variable {stored : Name → Option SourceValue} {a : SourceAddress} {cap : Nat} {vs : List SourceValue}
  {name : Name} {args : List SourceValue} {s t : CertiLean.Runtime.State} {r : SourceValue}
  {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {e : Entry}

/-- A stored read returns its designated value and leaves the source state unchanged. -/
theorem Step.reads (step : Step stored a cap vs name args s t r)
    (other : name ≠ ``Array.push) {v : SourceValue} (value : stored name = some v) :
    t = s ∧ r = v := by
  cases step with
  | read _ found _ => exact ⟨rfl, Option.some.inj (found.symm.trans value)⟩
  | push => exact (other rfl).elim

/-- A successful push returns a heap pointer of the declared object type. -/
theorem Step.result (step : Step stored a cap vs ``Array.push args s t r)
    {ty : Expr} (type : Direct.ofImpureType ty = .ok .leanObjectPointer) :
    GeneratedValueType r ty := by
  cases step with
  | read other => exact (other rfl).elim
  | push => exact .heap _ _ type

/-- The contracted external actually returns to the calling frame and establishes the
array traversal facts. All reserved blocks are preserved. -/
theorem Step.call (includes : ContractLayer.IncludesOf [arrayPushCopyEntry] runtime ghost)
    (step : Step stored a cap vs ``Array.push args s t r)
    {P : List (Decl .impure)} (outside : ∀ d ∈ P, d.name ≠ ``Array.push)
    {types : List Clight.CType} :
    (∀ i, t.read i = s.read i) ∧
    FundefCallRunWith (Before e a cap vs) (After e) program runtime ids
      (ArrayCall.callee .push) types (ModuleResultTyped P ``Array.push)
      (presentBy [true, false, false] args) s t r := by
  cases step with
  | read other => exact (other rfl).elim
  | @push s v _ all _ object _ fits =>
    refine ⟨fun _ => rfl, ?_⟩
    intro reserved w m words caller locals temps k dst relation before valid related casted
    obtain ⟨p, x, rfl, pointer, word⟩ : ∃ p x, words = [p, x] ∧ w.ValueRelation (.heap a) p ∧
        w.ValueRelation v x := by
      change w.ArgumentsRelation [.heap a, v] words at related
      cases related with
      | cons first tail =>
        cases tail with
        | cons second last => cases last; exact ⟨_, _, rfl, first, second⟩
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain ⟨n, next, run, ext, frame, _, post, value⟩ :=
      (before.image relation).push relation before.counts valid all object word fits
    have external := includes.exact (List.mem_singleton_self _) run
    exact ⟨_, n, next, _, .cons (.externalFunction external) (.single .returnState), ext,
      frame.preservesReservedBlocks valid, post.relation,
      ⟨post.counts, post.kinds, before.kept.push relation ext frame⟩, value,
      fun ⟨d, member, same⟩ => absurd same (outside d member)⟩

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
