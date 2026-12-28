/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Root
public import CertiLean.Contract.Counted.TableProfile
public import CertiLean.Tactic.Certify.Route.Externs

/-!
# Linking an allocated or empty directory read

The checked program supplies the extern declaration with its exact type. The
extra table has one operation, with a boxed result in every branch. The slot
is fixed at entry and is absent from the C argument list.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead

/-- The exact extern declaration and a non-scalar result. -/
def bindings : CheckedTable.Bindings Unit where
  fundef _ := some (ForeignCalls.callee row)
  resultScalar _ := none

/-- The array slot is the entry image of the address used by the source. -/
def Placed (root : SourceAddress) (slot : Block) (initial : BlockAllocation) : Prop :=
  root < initial.sourceNext ∧ slot = initial.embedding root

/-- The entry embedding supplies a placement for every earlier address. -/
theorem placed {root : SourceAddress} {initial : BlockAllocation} (below : root < initial.sourceNext) :
    Placed root (initial.embedding root) initial := ⟨below, rfl⟩

/-- The program must supply the prototype and the ordinary string and array invariants. -/
structure Linked (program : CheckedProgram) (need : RouteConfig) : Prop where
  member : declaration ∈ program.input.definitions
  arrays : need.arrays = true
  strings : RouteStrings program

variable {root : SourceAddress} {slot : Block} {gives : Source.Model.ForeignAnswers}
  {initial : BlockAllocation} {need : RouteConfig} {code : Name → Value}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- A live empty array in a related heap gives a fixed, valid placement. -/
theorem placed_of_root {reserved : Block → Prop} {s : CertiLean.Runtime.State} {m : Memory.State}
    (relation : AllocationStateRelation ids reserved initial s m) (found : Root s root) :
    Placed root (initial.embedding root) initial := placed (relation.heapAddressBelow found)

/-- Exactly the directory steps are added to the original application model at this name. -/
theorem full_call_iff {externs : Source.Model.Externs} {smallTags : Bool}
    {args : List SourceValue} {state later : CertiLean.Runtime.State} {result : SourceValue} :
    ((Source.Model.routePrims externs smallTags).withTable (full root gives)).call
      row.name args state later result ↔ Step root gives args state later result :=
  Source.Model.CallTable.call_withTable_of_stuck (full root gives) () (stuck externs smallTags)

/-- Both branches preserve the facts that justify in-place updates. -/
theorem keepsInPlace (safe : primitives.KeepsInPlace) (root : SourceAddress)
    (gives : Source.Model.ForeignAnswers) :
    (primitives.withTable (full root gives)).KeepsInPlace :=
  CheckedTable.keepsInPlace safe fun _ _ _ _ _ step => (Step.frame step).2

/-- Every permitted path and answer is simulated by the corresponding extern call,
including the return of a shared empty array. -/
theorem full_calls (framed : ghost.Framed) [ghost.headed.Route initial]
    (held : Placed root slot initial) (linked : Linked program need)
    (contracts : ContractLayer.IncludesOf [complete slot gives] runtime ghost.headed)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (full root gives)).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt (full root gives)
      (WithCounts 0 (RouteTie need code (RouteStrings program) ghost.headed initial))
      program runtime ids P primitives context caller R (definitions := [declaration]) := by
  obtain ⟨below, rfl⟩ := held
  refine TableCallsRefineAt.of_runs (q := primitives) (fun _ => ForeignCalls.callee row)
    (fun _ => (entry gives).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => (Step.frame step).1)
    (fun _ _ _ _ _ => id) ?_ closed ?_
  · intro _ _ _ _ member
    exact Clight.GlobDef.function.inj (Prod.mk.inj (List.mem_singleton.mp member)).2
  · intro _ _ _ _ _ _ _ _ _ _ step typed
    exact ((complete_refines framed below linked.arrays linked.strings step).externalCallRunAt
      contracts (.head _) typed).fundefCallRunAt _ _

/-- Proof obligations for a directory call in any member of a counted module. -/
theorem bindings_refine {callee : JoinedCallee program runtime}
    (framed : ghost.Framed) [ghost.headed.Route initial]
    (held : Placed root slot initial) (linked : Linked program need)
    (contracts : ContractLayer.IncludesOf [complete slot gives] runtime ghost.headed)
    (absent : ∀ args s t v, ¬ primitives.call row.name args s t v)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) :
    CheckedTable.Refines bindings (full root gives) program runtime ids P primitives gives callee
      (RouteTie need code (RouteStrings program) ghost.headed initial) [declaration] where
  nodup := nodup
  member := by
    intro _ _ found
    cases found
    exact linked.member
  listed := by
    intro _ _ found
    cases found
    exact .head _
  typed := by
    intro _ _ typed _ _ _ v step
    have object := Step.isObject step
    cases v with
    | heap => exact .heap _ _ typed
    | tagged => exact .tagged _ _ typed
    | scalar => exact object.elim
  absent := fun _ _ _ _ _ called =>
    absent _ _ _ _ (CertiLean.Runtime.Primitives.call_of_notMem_tableNames outside.2 called)
  calls := fun _ closed => full_calls framed held linked contracts closed

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
