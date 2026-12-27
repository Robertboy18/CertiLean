/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.WordCall

/-! # A word literal as one initializer in the dependency order -/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Literal

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline CertiLean.Tactic.Header.Inline.ToNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

open CertiLean.CompCert.V318.Concrete.Laws
local notation "ctx" => LP64ClightContext.context
local notation "obj" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry world : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {s : CertiLean.Runtime.State} {memory : Memory.State}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}

/-- The callee and its exported initializer symbol occur in the actual
program. It is a single declaration and does not inspect any other cell. -/
def Ready (program : CheckedProgram) (inits : List (Name × Clight.Ident)) (u : CellUnit) : Prop :=
  ∃ (input : Closing.Input) (init : Clight.Ident), input.program = program ∧
    (u.cell.1, init) ∈ inits ∧
    (init, Clight.GlobDef.function (.internal input.function)) ∈ input.program.input.definitions ∧
    input.LineCalleeReady ∧ input.DefinesWords ∧
    (input.function.parameters = [] ∧ input.declaration.params.toList = []) ∧
    input.declaration.type = u.cell.2.1 ∧ input.code = u.code ∧
    u.calls = [input.declaration] ∧ accepts input.code = true

/-- Check the two indices in the initializer and program tables. -/
theorem checked (input : Closing.Input) (inits : List (Name × Clight.Ident))
    (u : CellUnit) (init : Clight.Ident) (pos index : Nat)
    (listed : inits[pos]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? =
      some (init, .function (.internal input.function)))
    (ready : input.LineCalleeReady) (words : input.DefinesWords)
    (parameters : input.function.parameters = [] ∧ input.declaration.params.toList = [])
    (same : input.declaration.name = u.cell.1 ∧ input.declaration.type = u.cell.2.1 ∧
      input.code = u.code ∧ u.calls = [input.declaration])
    (check : accepts input.code = true) : Ready input.program inits u :=
  ⟨input, init, rfl, List.mem_of_getElem? listed,
    input.mem_program (List.mem_of_getElem? defined)
      (.internal (Program.isModuleInitializer_of_parameters_eq_nil parameters.1)),
    ready, words, parameters, same.2.1, same.2.2.1, same.2.2.2, check⟩

/-- The allocated result is represented before marking and remains live
while its slot and state bit are installed. Earlier cells stay persistent. -/
theorem Ready.step {inits pointers : List (Name × Clight.Ident)} {u : CellUnit}
    {members : List Closing.Input} {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {reserved : Block → Prop} {a : BlockAllocation} {m : Memory.State}
    {value : Name → SourceValue} {last : CertiLean.Runtime.State}
    (ready : Ready program inits u) (framed : ghost.Framed) [ghost.headed.Route entry]
    (all : need.MarksAll) (data : DataRuntimeIncludes runtime program ids)
    (big : ContractLayer.IncludesOf Contract.BigWord.bigUInt64.entries runtime ghost.headed)
    (globals : ∀ id b, (Global.ofProgram program.input).findSymbol id = some b →
      b.toNat < entry.targetNext.toNat)
    (source : Exec (CertiLean.Runtime.model (((Source.Model.routePrims u.externs u.smallTags).withWarmCells
         (Closing.tablesStored u.pointers u.cells value)).closeCalls u.calls))
      .empty (Source.Model.enter s) u.code (.returned (value u.cell.1) last)) :
    CellStep need noCode strings ghost entry entry program runtime ids
      inits members pointers value filled u s (Source.Model.leave s last) reserved a m := by
  obtain ⟨input, init, rfl, listed, defined, line, words, params, ty, code, calls, ok⟩ := ready
  intro extension old held valid _ _
  let prim := ((Source.Model.routePrims u.externs u.smallTags).withWarmCells
    (Closing.tablesStored u.pointers u.cells value)).closeCalls u.calls
  have execution : Exec (CertiLean.Runtime.model prim) .empty (Source.Model.enter s) input.code
      (.returned (value u.cell.1) last) := by rw [code]; exact source
  obtain ⟨target, middle, world, traces, returns, grown, kept, rel, ⟨counts, tie⟩, related, typed⟩ :=
    call (need := need) (codes := noCode) (strings := strings) (entry := entry)
      line words framed data big (fun _ _ _ _ h => h) params.2 ok execution
      reserved a m [] input.function (ClightSemantics.emptyLocalEnvironment _)
      (ClightSemantics.emptyTempEnvironment _) .stop .one held.relation
      ⟨held.counts, held.tied⟩ valid trivial .nil (by rw [params.1]; exact .nil)
  have initial : TieHeld ids reserved 0 (RouteTie need noCode strings ghost.headed entry)
      world (Source.Model.leave s last) middle := ⟨rel, counts, tie⟩
  obtain ⟨d, _, body, _⟩ := shape ok
  have free : DelFree u.code := by rw [← code, body]; constructor; constructor
  have closed : ∀ other ∈ u.calls, ∀ c, other.value = .code c → DelFree c := by
    rw [calls]
    intro other h c eq
    obtain rfl := List.mem_singleton.mp h
    rw [line.value] at eq
    cases eq
    exact code.symm ▸ free
  have stays : ∀ n, n < entry.sourceNext → (Source.Model.leave s last).Persistent (.heap n) :=
    fun n below => Exec.persistent
      ((((Source.Model.prims_keepsUncounted.withSmallTags _).withTablesIf _).withWarmCells
        _).withPartialApply _ |>.closedCall closed)
      source free JoinEnv.empty_delFree
      (fun _ _ found => held.relation.sourceNext_eq ▸ held.relation.heapAddressBelow found)
      (old n below)
  rw [ty] at typed
  exact ⟨init, input.function, target, middle, world, traces, listed, defined, returns,
    grown, kept, initial, related, typed,
    RouteTie.markReady initial all (extension.trans grown) stays globals _, stays⟩

end CertiLean.EndToEnd.NumberInit.Literal
