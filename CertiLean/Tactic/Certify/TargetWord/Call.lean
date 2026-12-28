/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Header
public import CertiLean.Tactic.Certify.Route.Functions
import all CertiLean.Tactic.Certify.TargetWord.Header
import all CertiLean.EndToEnd.Closing.Route.CellWord
public import CertiLean.Simulation.Contract.Call
public import CertiLean.Simulation.Concrete.Heap.TableKeeping

/-! # Calls on 64-bit words at startup

The target rule extends the source relation only by steps whose C body
computes the indicated result on a 64-bit target. On a 64-bit Lean host
this is exactly the original primitive relation.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime (Primitives State Heap)

/-- Keep every ordinary step. A target word operation needs no heap. -/
def Step (f : Name) (vs : List SourceValue) (s t : State) (v : SourceValue) : Prop :=
  Source.Model.Prim f vs s t v ∨ (call f vs = some v ∧ t = s)

/-- The extension stays inside the same table of externs. -/
theorem Step.named ⦃f vs s t v⦄ (ok : Step f vs s t v) : f ∈ Source.primNames := by
  rcases ok with ordinary | ⟨word, _⟩
  · exact ordinary.mem_primNames
  obtain ⟨row, found, _⟩ := runs word
  exact List.mem_append_right _ <| List.mem_cons_of_mem _ <|
    Source.rowOf?_mem (Header.rowOf?_of_rowBodyOf? found)

/-- On LP64 the target rule is already a case of the portable one. -/
theorem step_same (bits : System.Platform.numBits = 64) : Step = Source.Model.Prim := by
  funext f vs s t v
  apply propext
  exact ⟨fun h => by
    rcases h with ordinary | ⟨word, rfl⟩
    · exact ordinary
    · exact .row (call_sound bits word), Or.inl⟩

/-- Change only calls. Allocation, tags, reference counting and literals
retain the source semantics. -/
def prims : Primitives := { Source.Model.prims with call := Step }

/-- Heap invariants are unchanged because a word step returns its input state. -/
theorem keeps : prims.KeepsInPlace := by
  have old := Source.Model.prims_keepsInPlace
  refine ⟨{ old.counted with call := ?_ }, { old.constructors with call := ?_ }⟩
  · rintro f vs s t v (h | ⟨_, rfl⟩)
    · exact old.counted.call h
    · exact .refl _
  · rintro f vs s t v (h | ⟨_, rfl⟩)
    · exact old.constructors.call h
    · exact State.keepsConstructors_law.refl _

/-- All ordinary calls remain available alongside direct LP64 steps. -/
def basis : Basis := ⟨Step, fun _ _ _ _ _ h => Or.inl h⟩

/-- A recorded size-word step invokes a target primitive only at an
unfilled name. Otherwise use the original execution including cell reads. -/
theorem step_sound {σ : Type} [Stored σ] {u : CellUnit} {g : GlobalInfo}
    {stored : Name → Option SourceValue} :
    basis.Sound u g stored (step (σ := σ) u.externs.on stored) := by
  intro f vs s t v h
  unfold step at h
  split at h
  · rename_i result missing word
    cases h
    rw [Stored.view_adopt (Local.refl ..)]
    apply Source.closedCall_prim
    unfold Basis.layer
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other missing]
    exact CertiLean.Runtime.Primitives.withTablesIf_of_call
      (p := prims.withSmallTags u.smallTags) u.externs (.inr ⟨word, rfl⟩)
  · exact basis.wider u g stored _ _ _ _ _ (primitiveAt_sound h)

/-- A startup evaluator with cached heap and small-operation acceleration. -/
noncomputable def target : CellBuilder.Leaf Cached where
  basis := basis
  eval := smallSteps step
  sound _ _ _ := basis.small step_sound

/-- The target evaluator reuses the existing LP64 replay check. -/
theorem target_check (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (fuel : Nat) (units : List CellUnit)
    (arities : CellUnit → GlobalInfo) :
    target.check plan items names fuel units arities =
      builders plan items names fuel units arities := by
  unfold CellBuilder.Leaf.check builders target
  rfl

/-- Every mapped word operation is an actual body from the target header. -/
def Linked (functions : Name → Option Clight.Function) : Prop :=
  ∀ f ∈ wordNames, ∀ fn, functions f = some fn → Header.HeaderLink f fn

/-- Reuse the ordinary table proof for every source primitive. A target
word step has a direct computation proof for the linked header body. -/
theorem refines {need : RouteConfig} {externs : Bool} {program : CheckedProgram}
    {base : MpzGhost → Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Compiler.LCNF.Decl .impure)} {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs program base ids P functions)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) (linked : Linked functions)
    (codes : Name → Value) (entry : BlockAllocation) (entryHeap : Heap) :
    CallsRefineAt
      (WithCounts 0 (RouteTie need codes (RouteStrings program)
        (MpzGhost.withMalloc entry entryHeap).headed entry))
      program (base (MpzGhost.withMalloc entry entryHeap).headed) ids P functions Step := by
  intro f vs s t v ⟨typed, step⟩ fn found
  have named := Step.named step
  rcases step with ordinary | ⟨word, rfl⟩
  · exact map.refines codes entry entryHeap f vs s t v ⟨typed, ordinary⟩ fn found
  obtain ⟨row, i, h, inj, rfl⟩ := linked f (mem_wordNames word) fn found
  obtain ⟨other, ok, _, real⟩ := runs word
  obtain rfl := Option.some.inj (h.symm.trans ok)
  refine ⟨fun _ => rfl, ClightCallRunAt.of_computes ?_ (real _ _ i inj) ?_⟩
  · intro state reserved a b m n relation held extension preserved
    exact (RouteTie.tableKeeps (MpzGhost.withMalloc_framed entry entryHeap)).withCounts_keeps
      relation held extension preserved
  · rintro ⟨d, mem, rfl⟩
    exact absurd named (undeclared d mem)

end CertiLean.EndToEnd.CellReplay.SizeWord
