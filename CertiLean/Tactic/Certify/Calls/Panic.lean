/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Objects
public import CertiLean.Contract.Panic
public import CertiLean.Source.Claim.PanicCall
public import CertiLean.Tactic.Certify.Array.WriteCall
public import CertiLean.Tactic.Certify.Calls.Name
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# The calls of `panicCore`

`lean_panic_fn_borrowed` takes a new reference to the default value and gives up the reference to the
message, which it frees when that was the last one (`Contract.PanicReturns`).

* `PanicCall.refines`: **the rule of the contract refines every step of `panicCore`**
  (`Source.Model.PanicOp.Step`), under the counts and every tie that survives an increment, at which
  the runtime can release every object, and that has the strings of the heap.
* `PanicCall.callsRefineAt`: so the calls of `panicCore` refine at such a tie, in every program whose
  definition of the C function is the external function of the contract (`Externals`).

The results hold for every related world, source state and memory, every default value, every message
(one that is shared, one that is never counted, and one that the call frees) and every reading of the
strings (`ObjectReading`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (PanicOp)
open CertiLean.Tactic.Certify.StringCall (StringTie)

namespace CertiLean.Tactic.Certify.PanicCall

/-- The contract of each function. -/
def entry : PanicOp → Contract.Entry
  | .core => Contract.panicEntry

instance entry_exact {op : PanicOp} : (entry op).Exact := by
  cases op
  exact (inferInstance : Contract.panicEntry.Exact)

/-- The contracts of the table. -/
def entries : List Contract.Entry := PanicOp.all.map entry

/-- The contract of each function is in the list. -/
theorem entry_mem (op : PanicOp) : entry op ∈ entries :=
  List.mem_map_of_mem (PanicOp.mem_all op)

/-- The C declaration of a function, from the signature of its contract. -/
def callee (op : PanicOp) : Clight.Fundef :=
  (entry op).fundef

/-- Every function of the table that the program defines is the external function of its contract. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : PanicOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **The rule of the contract refines every step of the operation**, under the counts and a tie
`good` that survives an increment (`increment`), at which the runtime can release every object
(`releases`), and that has the strings of the heap (`strings`): the default value gets its reference,
the message loses one or is freed, and the call returns the word of the default value. -/
theorem refines [ObjectReading] {op : PanicOp} {arguments : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (increment : KeepsIncrementZero good) (releases : ReleasesObjects (WithCounts 0 good))
    (strings : ∀ {allocation memory}, good allocation state memory →
      StringTie allocation state memory)
    (step : op.Step arguments state later result) :
    RuleRefines (WithCounts 0 good) ids ((entry op).rule ghost) (presentBy op.dropped arguments)
      state later result := by
  intro _ allocation memory _ relation tied _ related
  cases op
  obtain ⟨_, message, text, _, rfl, string, taken, release⟩ := step
  rcases related with _ | ⟨kept, _ | ⟨given, _ | _⟩⟩
  obtain ⟨middleMemory, first, incremented⟩ :=
    StepsTo.exists_increment increment relation tied kept taken
  obtain ⟨laterMemory, decremented, second⟩ :=
    releases.exists_decrementWord first.relation first.tied given
      (by obtain ⟨_, _, _, _, _, rfl, -⟩ := string; trivial) release
  exact ⟨_, allocation, laterMemory,
    ⟨_, text, middleMemory, rfl, string.holds (strings tied.2) given, incremented.runs, decremented⟩,
    first.trans second, kept⟩

/-- **The calls of `panicCore` refine**, under the counts and every tie `good` with the three laws of
`refines`, in every program and every runtime with the contract (`available`), for the calls of the C
functions of a `unit` with distinct definition names whose definition of the C function is the
external function of the contract (`externals`). The strings are asked for only when `unit` declares
the function. -/
theorem callsRefineAt [reading : ObjectReading] {unit program : CheckedProgram}
    {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : Externals unit)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (increment : KeepsIncrementZero good) (releases : ReleasesObjects (WithCounts 0 good))
    (strings :
      ∀ (op : PanicOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions →
            ∀ {allocation state memory}, good allocation state memory →
              StringTie allocation state memory)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable PanicOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt PanicOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee (fun op => (entry op).spec.arguments)
    (fun _ => ⟨_, _, rfl⟩) (fun op _ _ _ _ step => PanicOp.Step.reads (op := op) step)
    (fun _ _ _ _ _ => id) (EndToEnd.tableDefines .panics callee nodup externals) closed ?_
  intro op identifier fundef named member _ _ _ _ _ step typed
  exact ((refines increment releases (strings op _ _ named member) step).externalCallRunAt available
    (entry_mem op) typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.PanicCall
