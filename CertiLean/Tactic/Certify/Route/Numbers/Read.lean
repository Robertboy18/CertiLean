/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.EndToEnd.Closing.Line
public import CertiLean.Tactic.Certify.Route.Numbers.Body

/-! # Reading an earlier number and casting it

The first let of a conversion initializer reads a cell already filled by
the preceding steps. Its type, value, slot and initialization state all
come from the same once table used for the source replay.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Cast

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement

variable {q : Cast} {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}

variable {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
  {functions : Name → Option Clight.Function} {table : BodyModule program functions}
  {callee : GeneratedCallee program runtime} {state : CertiLean.Runtime.State} {v : SourceValue}

/-- The cached read returns the same result as the replay, with the heap unchanged. -/
private theorem read {a : Name × Expr × Clight.Ident × Clight.Ident}
    (member : a ∈ cells) {args : List SourceValue} {s t : CertiLean.Runtime.State}
    (h : (q.prims (Closing.tablesStored pointers cells value)).call a.1 args s t v) :
    t = s ∧ v = value a.1 := by
  have found := Closing.tablesStored_of_cell (pointers := pointers) (value := value) member
  rw [prims, CertiLean.Runtime.Primitives.withWarmCells_call_stored found] at h
  cases h with
  | read stored _ => exact ⟨rfl, Option.some.inj (stored.symm.trans found)⟩

/-- A checked call of the exact initializer on an empty argument list,
from a memory in which the preceding cells hold their replayed values. -/
theorem call {a b : LetDecl .impure} {h : Program.HeaderBoundary} {last : CertiLean.Runtime.State}
    (header : q.Header program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.Includes runtime ghost.headed)
    (big : ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] runtime ghost.headed)
    (framed : ghost.Framed) (mapped : functions q.name = some q.function)
    (parameters : callee.declaration.params.toList = [])
    (code : callee.code = .let a (.let b (.return b.fvarId)))
    (fetch : a.value = .fap q.cell #[])
    (convert : b.value = .fap q.name #[.fvar a.fvarId]) (ty : b.type = q.type)
    (subset : table.cells ⊆ cells)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (readAt : table.checkOnceRead callee.toJoinedCallee 0 a = true)
    (castAt : table.checkCall (profile program runtime ids h) [] callee.toJoinedCallee 0 b
      (.return b.fvarId) = true)
    (typed : ∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1)
    (execution : Exec (CertiLean.Runtime.model (q.prims (Closing.tablesStored pointers cells value)))
      .empty (Source.Model.enter state) callee.code (.returned v last)) :
    ClightCallRunAtWarm (WithCounts 0 (RouteTie need codes strings ghost.headed entry))
      (OnceStatics.Warm program.input (cellTable cells value))
      program runtime ids callee.lowered.function (GeneratedValueType · callee.declaration.type)
      [] state state v := by
  let stored := Closing.tablesStored pointers cells value
  let tie := RouteTie need codes strings ghost.headed entry
  have keeps : KeepsRouteStep need.scalars ids codes tie := RouteTie.step framed.headed
  obtain ⟨leave, fresh⟩ := returns ⟨a, b, code, fetch, convert⟩ execution
  have bound : bindParams (CertiLean.Runtime.model (q.prims stored))
      callee.declaration.params.toList [] (Source.Model.enter state) =
        some (Source.Model.enter state) := by rw [parameters]; rfl
  intro reserved w m args caller ls ts k tmp relation good valid warmed related casted
  have run := ClightCallRunAt.of_locatedRecursiveOn_warm callee (invariant := none)
    (primitives := q.prims stored) (good := WithCounts 0 tie) (pre := WithCounts 0 tie)
    (premise := WithCounts 0 tie) (projectionIds := ids)
    (warm := fun r world mem =>
      OnceStatics.Warm program.input (cellTable cells value) r world mem ∧
        ∀ b, r b → mem.validBlock b)
    (by
      intro r world mem _ warm locals _ root growth
      obtain ⟨target, _, found, shape, type, current, info, mode, ref, params, slot, cell,
        init, absent⟩ := BodyModule.checkOnceReadAt_elim readAt
      have member : target.entry ∈ cells :=
        subset (List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found))
      obtain ⟨_, symbol⟩ := Global.ofDefinitions_findSymbol_of_name_mem
        program.input.publicNames program.input.definitions _ target.initDefined
      have held := warm.1.transport growth (.refl _ _)
      have filled : RootFrame.OnceFilled (some ⟨r, mem, callee.declaration.type⟩) program.input
          root (value target.name) target.slot target.cell target.init :=
        RootFrame.OnceFilled.of_warm held
        (List.mem_map_of_mem (f := fun x => (x.1, x.2.2)) member) warm.2 symbol
      have returns := callee.returnTypesReady
      rw [code] at returns ⊢
      refine LocatedRecursiveWith.onceReadLet_entryPremise (invariant := none)
        (premise := WithCounts 0 tie) (projectionIds := ids)
        (ids := target.ids) shape (by rw [type]; exact typed _ member)
        (by rw [type]; exact target.surfaceEmission) target.slotLowering
        (by rw [type]; exact target.readName) current info mode ref params
        target.onceResolution target.cellIdentifiers slot cell init absent nodup
        target.onceMember target.separated target.stateOffset filled
        (fun called => read (q := q) (pointers := pointers) (value := value) member called)
        trivial (nextPremise := WithCounts 0 tie)
        (fun _ _ _ _ _ rel ext kept count => keeps.tieSteps.preserveCounts count rel.runtime ext kept)
        (fun _ _ _ _ _ outcome count => keeps.tieSteps.writeCounts count outcome.finalRelation
          outcome.destinationLookup outcome.assignment)
        (convertReturn header layer contracts big framed fresh mapped convert ty castAt
          returns.letDecl_next.letDecl_next.returned))
    bound (SourceStateTyped.enter _ state) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ rel counts grow preserved =>
      let c := keeps.tieSteps.preserveCounts counts rel grow preserved
      ⟨c.1, keeps.heap c.2 rfl⟩)
    execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩)
    reserved w m args caller ls ts k tmp relation good valid ⟨warmed, valid⟩
    (by rw [parameters]; exact related) casted
  rw [leave] at run
  exact run

end CertiLean.EndToEnd.NumberInit.Cast
