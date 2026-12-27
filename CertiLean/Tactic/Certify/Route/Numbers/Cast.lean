/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.Tactic.Certify.Route.Numbers.Source
public import CertiLean.Tactic.Certify.Route.Tables

/-! # Calls converting cached numbers to signed words

The inline C helper reads a tagged word or borrows a persistent MPZ. The
second branch needs only the contract of the corresponding big conversion.
The call preserves all old blocks, the reference counts and the heap relation.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Cast

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.OfNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open Contract.OfNat (clightKind IntSlice OfIntSlice)
open CertiLean.Source

local notation "scalarToInt" => LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name

/-- The tagged branch sign-extends an integer and unboxes a natural. -/
def inner (q : Cast) : OfNatClight.Inner :=
  if q.integer then OfNatClight.ofIntInner (clightKind q.kind) scalarToInt
  else OfNatClight.unboxInner (names q.kind)

/-- The helper body selected by the extern name. -/
def function (q : Cast) : Clight.Function :=
  OfNatClight.clight1IntOfNatFunction (clightKind q.kind) objectPointer (names q.kind) q.inner

/-- The declarations the program needs for both branches. -/
structure Header (q : Cast) (program : CheckedProgram) : Prop where
  small : if q.integer then OfIntSlice program (names q.kind) scalarToInt
    else IntSlice program (names q.kind)
  big : code.big q.kind ∈ program.input.definitions

variable {q : Cast} {program : CheckedProgram} {runtime : Runtime.Interface}
  {ghost : MpzGhost} {entry : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
  {state : CertiLean.Runtime.State} {i : Int} {typed : SourceValue → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- Both slices of the LP64 header use the same adapted scalar test. -/
private theorem Header.common (h : q.Header program) :
    (program.input.definitions.map Prod.fst).Nodup ∧ isScalar ∈ program.input.definitions := by
  have small := h.small
  split at small <;> exact ⟨small.namesNodup, small.isScalarMember⟩

/-- A tagged value uses the small path of the existing signed-word rules. -/
private theorem tagged {n : Nat}
    (header : q.Header program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.Includes runtime ghost)
    (laws : TableKeeps ghost entry good)
    (reads : q.Reads state (.tagged n) i) (ok : typed (q.result i)) :
    ClightCallRunAt (WithCounts 0 good) program runtime ids q.function typed [.tagged n]
      state state (q.result i) := by
  have small := header.small
  unfold Reads at reads
  unfold function inner
  split at reads <;> rename_i h <;> simp only [h, ↓reduceIte] at small ⊢
  · rcases reads with ⟨bound, equal⟩ | ⟨-, _, _, impossible, -⟩
    · cases equal
      exact Contract.OfNat.ofIntCallRunAt small layer contracts
        (fun _ _ _ _ _ rel => laws.withCounts_keeps rel) (kind := q.kind) rfl
        (.intOfInt rfl bound) ok
    · cases impossible
  · obtain ⟨m, rep, rfl⟩ := reads
    rcases rep with ⟨bound, equal⟩ | ⟨-, _, _, impossible, -⟩
    · cases equal
      have fits : Model.bound = 2 ^ 63 := rfl
      have same : q.result (Int.ofNat n) = .scalar (q.kind.scalar (q.kind.ofNatWord n)) := by
        have residue : ((n : Int) % 2 ^ 64).toNat = n := by omega
        exact congrArg (fun x => CertiLean.Runtime.Value.scalar
          (q.kind.scalar (q.kind.ofNatWord x))) residue
      rw [same] at ok ⊢
      exact Contract.OfNat.clightCallRunAt (signed := true) (ids := names q.kind) small layer
        contracts (fun _ _ _ _ _ rel => laws.withCounts_keeps rel) (kind := q.kind) rfl
        (.uintOfNat rfl bound) ok
    · cases impossible

/-- A heap representation of a natural lies above the tag range, so the
same payload is an untagged integer for the common big-number call. -/
private theorem heap {a : CertiLean.Runtime.Address} (reads : q.Reads state (.heap a) i) :
    Source.Model.IntRep state i (.heap a) := by
  unfold Reads at reads
  split at reads
  · exact reads
  obtain ⟨n, rep, rfl⟩ := reads
  rcases rep with ⟨-, impossible⟩ | ⟨large, o⟩
  · cases impossible
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have big : ¬ Source.Model.IntSmall (n : Int) := by
    unfold Source.Model.IntSmall
    omega
  exact .inr ⟨big, o⟩

/-- A conversion borrows its argument. The call never needs to modify any
block held by the caller and every scalar result has its width's value relation. -/
theorem run {arg : SourceValue}
    (header : q.Header program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.Includes runtime ghost)
    (big : ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] runtime ghost)
    (laws : TableKeeps ghost entry good) (framed : ghost.Framed)
    (reads : q.Reads state arg i) (ok : typed (q.result i)) :
    ClightCallRunAt (WithCounts 0 good) program runtime ids q.function typed [arg]
      state state (q.result i) := by
  cases arg with
  | scalar =>
    unfold Reads at reads
    split at reads
    · rcases reads with ⟨-, h⟩ | ⟨-, _, _, h, -⟩ <;> cases h
    · obtain ⟨n, rep, -⟩ := reads
      rcases rep with ⟨-, h⟩ | ⟨-, _, _, h, -⟩ <;> cases h
  | tagged => exact tagged header layer contracts laws reads ok
  | heap a =>
    intro reserved w memory args caller locals temps k tmp rel held valid related _
    obtain ⟨x, rfl, hx⟩ : ∃ x, args = [x] ∧ w.ValueRelation (.heap a) x := by
      cases related with
      | cons head tail => cases tail; exact ⟨_, rfl, head⟩
    have rep := hx.1
    cases rep
    have tied := laws.tie held.2
    obtain ⟨_, m, kept, rfl, returns⟩ :=
      signed_mpz_returned (inner := q.inner) (memory := memory) (i := i)
        header.common.1 layer header.common.2 header.big big
        (fun _ survives => MpzGhost.intOf_of_intRep
          (MpzTied.of_preservesExistingBlocks framed rel tied (.refl w) survives).2
          (heap reads) hx)
    obtain ⟨traces, steps⟩ := returns caller tmp locals temps k
    obtain ⟨later, grows, _, relation⟩ := rel.preserveTarget kept
    exact ⟨_, m, later, traces, steps, grows, kept.preservesReservedBlocks valid, relation,
      laws.withCounts_keeps rel held grows kept, Contract.OfNat.resultValue_related later q.kind _,
      ok⟩

end CertiLean.EndToEnd.NumberInit.Cast
