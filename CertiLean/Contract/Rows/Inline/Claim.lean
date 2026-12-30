/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Contract.Rows.Inline.Callees
public import CertiLean.Program.Assemble
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# The claim of an extern whose C function is `static inline` in `lean.h`

An `@[extern]` function has no compiled body, but when its C function is `static inline`, `lean.h`
has the body and every C file that calls it compiles a copy. This module states what it means that
such a body implements the extern:

* `Code`: the C function (its name and Clight body), the functions that the body reaches, the
  contracts of those that have no body in `lean.h`, the structure fields and the sizes of structures
  that it uses and the Lean arguments that it does not take.
* `Code.In`: a program defines all of that.
* `Refines step tie code`: in every such program, at every runtime with the contracts, a call of the
  body on values that represent the arguments of a source step returns a value that represents its
  result, in a memory that represents its final state. The claim includes two facts that keep it
  from being empty: no contract is about the C function itself, and `Covers step tie code`.
* `Covers step tie code`: one call that the claim covers. All premises of the claim hold together at
  one program, one source step and one memory, among them the tie.
* `Refines.table`: the claim at the runtime of the module claims (`EndToEnd.tableRuntime`), and
  `Refines.returns`: some call that the claim covers returns there.
* `Refines.mono`: the claim for a step with fewer calls.
* `Refines.alias`: the claim for another constant with the same C function.

The claim is compiler IR → C refinement: the C call has a run with the result of the source step. The rows are
registered by the attributes of `CertiLean.Tactic.Header.Inline.Row`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The calls of an extern in the source model: the arguments, the state before the call, the state
after it and the result. -/
abbrev Step : Type :=
  List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
    CertiLean.Runtime.Value → Prop

/-- What a caller keeps true between the source heap and the memory, for each ghost and entry
world: the invariants of the module claims, such as `MpzTied`. -/
abbrev Tie : Type :=
  MpzGhost → BlockAllocation → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop

/-- The tie of the big numbers with the reference counts of all objects, for a call that may return
one of its arguments with one more reference. -/
def Counted : Tie :=
  fun ghost entry => WithCounts 0 (MpzTied ghost entry)

/-- The C code of a `static inline` function of `lean.h`. -/
structure Code where
  /-- The C name. -/
  symbol : String
  /-- The Clight body. -/
  function : Clight.Function
  /-- The functions that a covered call reaches: those of `lean.h` with their bodies, and the others
  as external functions. A function that the body names on another branch need not be here
  (`Code.undefined`). -/
  callees : List (Clight.Ident × Clight.GlobDef) := []
  /-- The contracts of the external functions. -/
  contracts : List Contract.Entry := []
  /-- The structure fields that the body reads and writes. -/
  fields : List Field := []
  /-- The structures whose size the body takes, with their sizes. -/
  sizes : List (Clight.Ident × Nat) := []
  /-- The Lean arguments that the C function does not take, in order. -/
  dropped : List Bool := []

namespace Code

/-- The definitions of the function and of what its body reaches, at the names of the generated
C. -/
def definitions (code : Code) : List (Clight.Ident × Clight.GlobDef) :=
  (LP64ClightContext.sourceIdentifier code.symbol, .function (.internal code.function)) ::
    code.callees

/-- The program defines the function and what its body reaches as `lean.h` does. -/
structure In (code : Code) (program : CheckedProgram) : Prop where
  /-- No name is defined twice. -/
  nodup : (program.input.definitions.map Prod.fst).Nodup
  /-- The definitions of the code are definitions of the program. -/
  defines : code.definitions ⊆ program.input.definitions
  /-- The structures of the program have the fields of the code at their places. -/
  offsets : ∀ field ∈ code.fields, field.At program.composites
  /-- The structures of the program have the sizes of the code. -/
  sizes : ∀ entry ∈ code.sizes,
    Concrete.sizeOf program.composites (.struct entry.1 Clight.noAttr) = entry.2

/-- A function that the body reaches is a definition of the program. -/
theorem In.callee {code : Code} {program : CheckedProgram} (within : code.In program)
    {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ code.callees) :
    definition ∈ program.input.definitions :=
  within.defines (List.mem_cons_of_mem _ member)

/-- The C unit that has the definitions of the code, the structures `composites` and nothing
else. -/
def unit (code : Code) (composites : List Clight.CompositeDefinition)
    (environment : CompositeEnvironment)
    (built : buildCompositeEnvironment composites = .ok environment) : CheckedProgram where
  input :=
    { compositeTypes := composites
      definitions := code.definitions
      publicNames := []
      main := LP64ClightContext.sourceIdentifier code.symbol }
  composites := environment
  compositeCheck := built

/-- Whether the structures of `lean.h` (`ToClight.Objects.composites`) have the fields of the code at
their places and the sizes of the code. -/
def placed (code : Code) : Bool :=
  match buildCompositeEnvironment
      (ToClight.Objects.composites LP64ClightContext.sourceIdentifier) with
  | .ok environment =>
    (code.fields.all fun field => field.At environment) &&
      code.sizes.all fun entry => Concrete.sizeOf environment (.struct entry.1 Clight.noAttr) == entry.2
  | .error _ => false

/-- A code with distinct names whose fields and sizes are those of the structures of `lean.h` is the
code of a program. -/
theorem exists_in {code : Code} (names : (code.definitions.map Prod.fst).Nodup)
    (placed : code.placed = true) : ∃ program, code.In program := by
  unfold Code.placed at placed
  split at placed
  · next environment built =>
    rw [Bool.and_eq_true] at placed
    exact ⟨code.unit _ environment built, names, fun _ => id,
      fun field member => of_decide_eq_true (List.all_eq_true.mp placed.1 field member),
      fun entry member => beq_iff_eq.mp (List.all_eq_true.mp placed.2 entry member)⟩
  · cases placed

/-- Whether the body, and the body of each function of the code, calls every function by its name. A
call through another expression, such as a cast of the name, is not in `Code.reached`. -/
def callsNames (code : Code) : Bool :=
  code.definitions.all fun
    | (_, .function (.internal function)) =>
      function.body.callsWithin fun | .variable _ _ => true | _ => false
    | _ => true

/-- The names that the body calls, directly or through the functions of the code. -/
def reached (code : Code) : List Clight.Ident :=
  code.callees.foldl
    (fun found _ =>
      found ++ Program.definitionCallees (code.callees.filter (found.contains ·.1)))
    (Program.directCallees code.function.body)

/-- The C names of the external functions of the code that the body reaches. -/
def externals (code : Code) : List String :=
  (code.callees.filter (code.reached.contains ·.1)).filterMap fun
    | (_, .function (.external (.external name _) _ _ _)) => some name
    | (_, .function (.external (.runtime name _) _ _ _)) => some name
    | _ => none

/-- Whether the claim has a contract of the external function `name`: one of the code, or one of the
data layers (`DataRuntimeIncludes`). The bodies use the scalar test, the reference increment,
and the two operations of `ConstructorRuntimeLayer`. -/
def specifies (code : Code) (name : String) : Bool :=
  ["lean_is_scalar", "lean_inc", "lean_alloc_ctor", "lean_ctor_set"].contains name ||
    code.contracts.any (·.spec.name == name)

/-- The names that the body reaches and the code does not define. The claim holds in a program that
defines the code and nothing else, where a call of such a name has no step, so no call that the claim
covers reaches one. -/
def undefined (code : Code) : List Clight.Ident :=
  (code.reached.filter fun name => !(code.definitions.map Prod.fst).contains name).eraseDups

end Code

/-- **One call that a claim covers.** A program has the code, a ghost is one of the route, and a
source step starts in a state that a memory represents in which the tie holds, on arguments whose
values the C function takes as they are. So the premises of `Refines.run` on the call hold together,
at one memory. -/
def Covers (step : Step) (tie : Tie) (code : Code) : Prop :=
  ∃ (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost)
    (entry : BlockAllocation) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
    (values : List Value),
    code.In program ∧ ghost.Route entry ∧ step arguments state finalState result ∧
      AllocationStateRelation ids reserved allocation state memory ∧
      tie ghost entry allocation state memory ∧
      (∀ block, reserved block → memory.validBlock block) ∧
      allocation.ArgumentsRelation (presentBy code.dropped arguments) values ∧
      ∀ runtime, ArgumentsCasted program runtime memory (code.function.parameters.map Prod.snd)
        values

/-- **The body of a `static inline` function implements the source step of its extern.** -/
structure Refines (step : Step) (tie : Tie) (code : Code) : Prop where
  /-- In every program with the code, at every ghost of the route and every runtime that has the
  data layers and the contracts of the code, every source step is a call of the body: from a memory
  that represents the state, on values that represent the arguments the C function takes, it returns
  a value that represents the result in a memory that represents the final state. -/
  run : ∀ ⦃program : CheckedProgram⦄, code.In program →
    ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃runtime : Runtime.Interface⦄
      ⦃ghost : MpzGhost⦄ ⦃entry : BlockAllocation⦄, ghost.Route entry →
      DataRuntimeIncludes runtime program ids →
      ContractLayer.IncludesOf code.contracts runtime ghost →
      ∀ ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state finalState : CertiLean.Runtime.State⦄
        ⦃result : CertiLean.Runtime.Value⦄, step arguments state finalState result →
        ClightCallRunAt (tie ghost entry) program runtime ids code.function (fun _ => True)
          (presentBy code.dropped arguments) state finalState result
  /-- No contract is about the function itself, so the claim does not restate one. -/
  foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol
  /-- The claim covers a call. -/
  covered : Covers step tie code

variable {step : Step} {tie : Tie} {code : Code}

/-- The claim at the runtime of the module claims: the dispatcher with the contracts of the code
(`EndToEnd.tableRuntime`), which has the data layers and those contracts. -/
theorem Refines.table (claim : Refines step tie code) {program : CheckedProgram}
    (within : code.In program) {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} (route : ghost.Route entry)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (taken : step arguments state finalState result) :
    ClightCallRunAt (tie ghost entry) program
      (EndToEnd.tableRuntime code.contracts program ghost ids) ids code.function (fun _ => True)
      (presentBy code.dropped arguments) state finalState result :=
  claim.run within route
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program ids).lift _)
    (ContractLayer.includesOf_union code.contracts _ ghost) taken

/-- **Some call returns.** In a program with the code, at the runtime of the module claims, the
call of the body from one memory on one list of values returns to every caller. -/
theorem Refines.returns (claim : Refines step tie code) :
    ∃ (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost)
      (memory : Memory.State) (values : List Value), code.In program ∧
        ∀ caller locals temps continuation temporary, ∃ v final traces,
          ClightSemantics.Steps
            (clightModel program (EndToEnd.tableRuntime code.contracts program ghost ids))
            (Laws.Clight1FunctionEntry program _)
            (.calling (.internal code.function) values
              (.call (some temporary) caller locals temps continuation) memory)
            traces (.executing caller .skip continuation locals (temps.set temporary v) final) := by
  obtain ⟨program, ids, ghost, entry, reserved, allocation, memory, arguments, state, finalState,
    result, values, within, route, taken, relation, holds, valid, related, casted⟩ := claim.covered
  refine ⟨program, ids, ghost, memory, values, within,
    fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨v, final, _, traces, steps, _⟩ := claim.table within (ids := ids) route taken reserved
    allocation memory values caller locals temps continuation temporary relation holds valid related
    (casted _)
  exact ⟨v, final, traces, steps⟩

/-- The claim at a step that has only calls of the first one, and one that it covers. -/
theorem Refines.mono {part : Step} (claim : Refines step tie code)
    (sub : ∀ {arguments state finalState result}, part arguments state finalState result →
      step arguments state finalState result) (covered : Covers part tie code) :
    Refines part tie code where
  run _ within _ _ _ _ route data contracts _ _ _ _ taken :=
    claim.run within route data contracts (sub taken)
  foreign := claim.foreign
  covered := covered

/-- The claim for a constant with the C function of a standard extern: its source step is the step
of that extern (`Source.Model.Prim.toCanonical`). -/
theorem Refines.alias {name standard : Lean.Name} (same : Source.canonical name = standard)
    (claim : Refines (Source.Model.Prim standard) tie code) :
    Refines (Source.Model.Prim name) tie code where
  run _ within _ _ _ _ route data contracts _ _ _ _ taken :=
    claim.run within route data contracts (same ▸ taken.toCanonical)
  foreign := claim.foreign
  covered := by
    obtain ⟨program, ids, ghost, entry, reserved, allocation, memory, arguments, state, finalState,
      result, values, within, route, taken, rest⟩ := claim.covered
    refine ⟨program, ids, ghost, entry, reserved, allocation, memory, arguments, state, finalState,
      result, values, within, route, ?_, rest⟩
    by_cases equal : name = standard
    · exact equal ▸ taken
    · exact .cAlias same equal taken

end CertiLean.Tactic.Header.Inline
