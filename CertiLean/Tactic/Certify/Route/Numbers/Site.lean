/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.Read
public import CertiLean.Tactic.Certify.Route.Numbers.Replay

/-! # Checked numeric initializer sites

The proof for one conversion records the exact identifier of its generated
function and the body checked at that identifier. Its read can only use an
earlier entry of the table.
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

/-- A conversion initializer has just one named call target. -/
def functions (q : Cast) (f : Name) : Option Clight.Function :=
  if f = q.name then some q.function else none

/-- Table for validation of the read and conversion. -/
def table (q : Cast) (input : Closing.Input) (cell : OnceTarget input.program)
    (symbol : Clight.Ident)
    (found : (symbol, Clight.GlobDef.function (.internal q.function)) ∈
      input.program.input.definitions) : BodyModule input.program q.functions where
  targets := [⟨q.name, symbol, q.function, by simp [functions], found,
    input.programCertificate.definitionNamesNodup⟩]
  onces := [cell]

/-- The checked two lets have the result type, once site and conversion site
of the generated function. -/
def Sites (q : Cast) (input : Closing.Input) (m : BodyModule input.program q.functions)
    (ids : ProjectionHeaderClight.Identifiers) : Code .impure → Prop
  | .let a (.let b (.return _)) => b.type = q.type ∧
      m.checkOnceReadAt input.directContext input.function 0 a = true ∧
      ∀ rt, BodyModule.checkCallAt (profile input.program rt ids input.header) m []
        input.directContext input.function 0 b (.return b.fvarId) = true
  | _ => False

/-- A proved initializer runs under the contracts for the header it uses,
from any state in which the dependencies have been installed. -/
def Ready (q : Cast) (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (u : CellUnit) : Prop :=
  ∃ init fn, (u.cell.1, init) ∈ inits ∧
    (init, Clight.GlobDef.function (.internal fn)) ∈ program.input.definitions ∧
    fn.parameters = [] ∧
    ∀ (rt : Runtime.Interface) (need : RouteConfig) (strings : Prop)
        (ghost : MpzGhost) (entry : BlockAllocation) (value : Name → SourceValue)
        (s last : CertiLean.Runtime.State),
      IsScalarRuntimeLayer.Includes rt →
      ContractLayer.Includes rt ghost.headed →
      ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] rt ghost.headed →
      ghost.Framed →
      (∀ c ∈ u.cells, GeneratedValueType (value c.1) c.2.1) →
      Exec (CertiLean.Runtime.model (q.prims (Closing.tablesStored u.pointers u.cells value)))
        .empty (Source.Model.enter s) u.code (.returned (value u.cell.1) last) →
      ClightCallRunAtWarm (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
        (OnceStatics.Warm program.input (cellTable u.cells value))
        program rt ids fn (GeneratedValueType · u.cell.2.1)
        [] s (Source.Model.leave s last) (value u.cell.1)

/-- Checking the emitted definition by position and both call sites is
sufficient to obtain a call proof for every run of this initializer. -/
theorem checked (q : Cast) (input : Closing.Input)
    (ids : ProjectionHeaderClight.Identifiers) (inits : List (Name × Clight.Ident))
    (u : CellUnit) (init : Clight.Ident) (pos index : Nat)
    (listed : inits[pos]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? =
      some (init, .function (.internal input.function)))
    (ready : input.LineCalleeReady)
    (parameters : input.function.parameters = [] ∧ input.declaration.params.toList = [])
    (same : input.declaration.name = u.cell.1 ∧ input.declaration.type = u.cell.2.1 ∧
      input.code = u.code)
    (header : q.Header input.program)
    (cell : OnceTarget input.program) (present : u.cells[0]? = some cell.entry)
    (symbol : Clight.Ident)
    (found : (symbol, Clight.GlobDef.function (.internal q.function)) ∈
      input.program.input.definitions)
    (shape : cast? u.code = some q)
    (sites : q.Sites input (q.table input cell symbol found) ids u.code) :
    q.Ready input.program ids inits u := by
  have nodup : (input.program.input.definitions.map Prod.fst).Nodup :=
    input.programCertificate.definitionNamesNodup
  refine ⟨init, input.function, List.mem_of_getElem? listed,
    input.mem_program (List.mem_of_getElem? defined)
      (.internal (Program.isModuleInitializer_of_parameters_eq_nil parameters.1)), parameters.1, ?_⟩
  intro rt need strings g w value s last layer contracts big framed typed run
  let callee := ready.callee input.program rt
  have body := cast?_sound shape
  have leaves := (returns body run).1
  obtain ⟨a, b, script, fetch, convert⟩ := body
  let m := q.table input cell symbol found
  have subset : m.cells ⊆ u.cells := by
    intro c member
    have eq : c = cell.entry := List.mem_singleton.mp member
    exact eq.symm ▸ List.mem_of_getElem? present
  rw [script, Sites] at sites
  have execution : Exec (CertiLean.Runtime.model
      (q.prims (Closing.tablesStored u.pointers u.cells value))) .empty
      (Source.Model.enter s) callee.code (.returned (value u.cell.1) last) := by
    change Exec _ _ _ input.code _
    rw [same.2.2]
    exact run
  rw [leaves, ← same.2.1]
  exact call (callee := callee) (table := m) (h := input.header)
    header layer contracts big framed (by simp [functions]) parameters.2
    (same.2.2.trans script) fetch convert sites.1 subset nodup sites.2.1 (sites.2.2 rt)
    typed execution

end CertiLean.EndToEnd.NumberInit.Cast
