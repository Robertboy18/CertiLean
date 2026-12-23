/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Call.AllTables
import CertiLean.Simulation.Concrete.Heap.TableKeeping
import CertiLean.Tactic.Certify.ByteArrayClosing
import CertiLean.Tactic.Certify.ByteWriteClosing
import CertiLean.Tactic.Certify.NameCalls
import CertiLean.Tactic.Certify.PanicCalls
import CertiLean.Tactic.Certify.RouteArrays
import CertiLean.Tactic.Certify.RouteNumbers
import CertiLean.Tactic.Certify.RouteTables
import CertiLean.Tactic.Certify.ScalarExportClosing
import CertiLean.Tactic.Header.DivExactCheck
import CertiLean.Tactic.Header.NatIntArithTables

/-!
# The calls of the tables of standard externs on the counted route

A body on the counted route may call the operations of the tables of standard externs
(`Primitives.withTables`). `RouteTie.tablesRefineAt` proves that all of them refine at the tie of the
route, from one theorem for each table:

| operations | asked of `need` | theorem |
|---|---|---|
| the `Array` table | `RouteNeeds.hasArrayCall` | `RouteTie.arrayCallsRefineAt` |
| the exported `Nat` functions | none | `NatExternal.natCallsRefineAtWith` |
| the exact quotients of `Nat` and `Int` | none | `TableKeeps.exactCallsRefineAt` |
| a runtime table `kind` | `(routeTable kind).has` | `(routeTable kind).refines` |

* `RouteTable kind`: what the route has for a runtime table: the operations whose calls refine, their
  contracts, what it checks of a program, and the theorem. `routeTable` gives it for every table, so
  **a new table adds one case there** and nothing else of this module changes. `RouteTable.none` is
  the case of a table without a refinement, `RouteTable.bytes` the one of the reads of byte arrays,
  `RouteTable.numbers` the one of the number table, `RouteTable.scalars` the one of the exported
  functions on floats, `RouteTable.names` the one of the comparison of names and the hash of
  strings, and `RouteTable.panics` the one of `panicCore`.
* `RouteStrings program`: the program defines a C function that reads strings, one of the `Array` table
  or one of a runtime table (`RouteTable.readsStrings`). It is the condition under which the tie of the
  route has the strings and thunks. In a program that defines no such function of a runtime table it
  gives `StringsDefined` (`RouteStrings.stringsDefined`).
* `RouteNeeds.missing`: the C names of the operations without a refinement. A program with calls of
  the tables must not define a C function of one of these names (`definesAny`), so it has no call of
  them.
* `TablesDefined need program`: what the calls ask of the program: its definitions at the C names of
  the operations are the ones that the contracts describe. `TablesDefined.of_checks` gives it from
  evaluations of the kernel, one for each table that the program does not define at all.
* `routeTableEntries`: the contracts of the tables besides those of `contractArrayRuntimeOver`, and
  the one of the slow path of `lean_int_to_nat`, for the calls of `Int.natAbs`.
  `externBase externs base` adds them to a base runtime when `externs = true`.
* `ExternsReady need program base inputs`: what a module with calls of the tables gives to its claim:
  the contracts, `TablesDefined`, and no declaration with the name of an operation (`declaresTable`).
  Then the function map of the module has no operation
  (`contractModuleTableFunctionsNatInt_tableNames`).

All results hold for every program, world and ghost of the route.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Tactic.Header
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp ByteArrayOp ByteWriteOp RuntimeTable
  RuntimeOp)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries)

/-! ## One runtime table -/

/-- **What the counted route has for the calls of one runtime table.** The theorem `refines` is about
every program, ghost of the route and call relation, at the tie of the route with any switches
`need`. A proof at every tie with the laws `TableKeeps` gives it through `RouteTie.tableKeeps`. -/
structure RouteTable (kind : RuntimeTable) where
  /-- Whether the calls of an operation refine at the switches `need`. A program with calls of the
  tables defines no C function of another operation (`RouteNeeds.missing`). -/
  has : RouteNeeds → kind.Op → Bool
  /-- Whether the calls of an operation read string objects. In a program that defines such an
  operation the tie of the route has the strings (`RouteStrings`). -/
  readsStrings : kind.Op → Bool := fun _ => false
  /-- The contracts of the operations, besides those of the registry. -/
  entries : List Contract.Entry
  /-- What the kernel checks of the definitions at the C names of the operations, in a program that has
  one of them. -/
  Defined : CheckedProgram → Prop
  /-- **The calls of the table refine at the tie of the route.** Let `program` have distinct
  definition names (`nodup`), definitions that pass the check (`defined`) and none of an operation
  outside `has` (`others`), at a runtime with the adapted `lean_is_scalar`, the contracts of the
  registry and those of `entries`, and let the tie have its strings when the program defines an
  operation that reads them (`used`). Then the calls refine at every call relation `R` within the
  closed calls over the primitives with this table alone. -/
  refines :
    ∀ {need : RouteNeeds} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
      {entry : BlockAllocation} (_framed : ghost.Framed) [_route : ghost.headed.Route entry]
      {program : CheckedProgram}
      (_nodup : (program.input.definitions.map Prod.fst).Nodup) (_defined : Defined program)
      (_others :
        ∀ op, has need op = false → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
          LP64ClightContext.context.identifier (kind.table.symbol op) = some identifier →
            (identifier, .function fundef) ∉ program.input.definitions)
      (_used :
        ∀ op, readsStrings op = true → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
          LP64ClightContext.context.identifier (kind.table.symbol op) = some identifier →
            (identifier, .function fundef) ∈ program.input.definitions → strings)
      {runtime : Runtime.Interface} (_isScalar : IsScalarRuntimeLayer.Includes runtime)
      (_layer : ContractLayer.Includes runtime ghost.headed)
      (_contracts : ContractLayer.IncludesOf entries runtime ghost.headed)
      {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
      {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
      {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
      (_closed :
        ∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable kind.table).call Source.Model.enter Source.Model.leave name
            arguments state finalState result),
      TableCallsRefineAt kind.table (WithCounts 0 (RouteTie need code strings ghost.headed entry))
        program runtime projectionIds P primitives directContext caller R

/-- A table without a refinement: a program with calls of the tables defines no C function of it. -/
def RouteTable.none (kind : RuntimeTable) : RouteTable kind where
  has _ _ := false
  entries := []
  Defined _ := True
  refines := by
    intro _ _ _ _ _ _ _ _ _ _ others _ _ _ _ _ _ _ _ _ _ _ _
    exact .of_undefined fun op => others op rfl

/-- The reads of byte arrays, which need the byte array tie of the switch `bytes`. -/
def RouteTable.bytes : RouteTable .bytes where
  has need _ := need.bytes
  entries := ByteArrayCall.entries
  Defined := ByteArrayCall.Externals
  refines := by
    intro need _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ _ _ _ _ closed
    cases on : need.bytes with
    | false => exact .of_undefined fun op => others op on
    | true =>
      exact ByteArrayCall.byteArrayCallsRefineAt (fun held => held.2.byteArrays on)
        (fun op _ _ _ _ => contracts.mono fun _ found => by
          cases List.mem_singleton.mp found
          exact ByteArrayCall.entry_mem op)
        (ByteArrayCall.defines_of_externals nodup defined) (fun _ _ _ _ _ => id) closed

/-- The table of the writes of byte arrays: its reads, which are those of `RouteTable.bytes`, and no
write. -/
def RouteTable.writes : RouteTable .writes where
  has need
    | .read _ => need.bytes
    | .push | .copySlice => false
  entries := ByteArrayCall.entries
  Defined := ByteWrite.Externals
  refines := by
    intro _ _ _ _ _ framed _ _ nodup defined others _ _ isScalar layer contracts _ _ _ _ _ _ closed
      _ call op named symbol outside stuck accepted values state finalState result typed
    cases op with
    | read op =>
      exact TableCallsRefineAt.of_alone (T := ByteArrayOp.table)
        (fun op _ _ _ _ call => RuntimeOp.alone_of_withTables ⟨.bytes, op⟩
          (call.elim CertiLean.Runtime.Primitives.withTables_of_call
            fun step => .inr ⟨.writes, step⟩))
        closed
        (fun _ closed => RouteTable.bytes.refines framed nodup (fun op => defined (.read op))
          (fun op off => others (.read op) off) nofun isScalar layer contracts closed)
        call op named symbol outside stuck accepted values state finalState result typed
    | push | copySlice =>
      exact absurd call.member
        (others _ rfl call.identifier call.fundef (symbol ▸ call.identifierResolution))

/-- The number table: every operation refines at every `need`, since the tie of the route survives a
decrement, an erasure and a new big number (`TableKeeps.numberCallsRefineAt`). -/
def RouteTable.numbers : RouteTable .numbers where
  has _ _ := true
  entries := Number.contracts
  Defined := Number.Checks
  refines := by
    intro need code strings _ entry framed _ _ nodup defined _ _ _ isScalar layer contracts
      projectionIds _ _ _ _ _ closed
    have step := RouteTie.step (need := need) (code := code) (strings := strings) (entry := entry)
      (projectionIds := projectionIds) framed.headed
    exact (RouteTie.tableKeeps framed).numberCallsRefineAt step.decrement step.erase nodup defined
      isScalar layer contracts closed

/-- The exported functions on scalars, which touch no object: every operation refines at every tie
(`ScalarExport.calls`). -/
def RouteTable.scalars : RouteTable .scalars where
  has _ _ := true
  entries := Contract.ScalarExport.entries
  Defined := ScalarExport.Externals
  refines := by
    intro _ _ _ _ _ _ _ _ nodup defined _ _ _ _ _ contracts _ _ _ _ _ _ closed
    exact ScalarExport.calls nodup defined contracts _ closed _ _

/-- The comparison of names and the hash of strings. Both read strings, which the read tie of the
switch `arrays` has. The comparison also reads the hash words of the names, which are scalar fields,
so it needs the switch `scalars` too (`NameCall.Held`). -/
def RouteTable.names : RouteTable .names where
  has need
    | .beq => need.arrays && need.scalars
    | .hash => need.arrays
  readsStrings _ := true
  entries := NameCall.entries
  Defined := NameCall.Externals
  refines := by
    intro need _ _ _ _ _ _ _ nodup defined others used _ _ _ contracts _ _ _ _ _ _ closed
    refine NameCall.callsRefineAt (reading := .constant) nodup defined contracts
      (fun op identifier fundef named member _ _ _ held => ?_) closed
    have strings := used op rfl identifier fundef named member
    have on := Bool.of_not_eq_false fun off => others op off identifier fundef named member
    cases op with
    | beq =>
      obtain ⟨arrays, scalars⟩ := Bool.and_eq_true_iff.mp on
      exact ⟨((held.2.reads arrays).2 strings).1, fun _ => ⟨held.2.scalarHeap scalars, held.2.mpz.2⟩⟩
    | hash => exact ⟨((held.2.reads on).2 strings).1, nofun⟩

/-- `panicCore`, which goes on with a default value. The call gives up its reference to the message, a
string object, and frees it when that was the last one: so it needs the switch `drops`, at which the
runtime can release every object, and `arrays`, which has the strings. -/
def RouteTable.panics : RouteTable .panics where
  has need _ := need.drops && need.arrays
  readsStrings _ := true
  entries := PanicCall.entries
  Defined := PanicCall.Externals
  refines := by
    intro need code strings _ entry framed _ _ nodup defined others used _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    cases on : need.drops && need.arrays with
    | false => exact .of_undefined fun op => others op on
    | true =>
      obtain ⟨drops, arrays⟩ := Bool.and_eq_true_iff.mp on
      exact PanicCall.callsRefineAt (reading := _) nodup defined contracts
        (by
          intro ids
          exact (RouteTie.step (projectionIds := ids) framed.headed).increment (ids := ids))
        (RouteTie.releasesObjects framed drops)
        (fun op identifier fundef named member _ _ _ held =>
          ((held.reads arrays).2 (used op rfl identifier fundef named member)).1) closed

/-- **What the route has for every runtime table.** A new table adds one case here. -/
def routeTable : (kind : RuntimeTable) → RouteTable kind
  | .bytes => .bytes
  | .writes => .writes
  | .floats => .none .floats
  | .numbers => .numbers
  | .ip => .none .ip
  | .scalars => .scalars
  | .names => .names
  | .panics => .panics

/-- **The program defines a C function that reads strings**: an operation on strings or thunks of the
`Array` table (`StringsDefined`), or an operation of a runtime table that reads string objects
(`RouteTable.readsStrings`). Under this condition the tie of the counted route has the strings and
thunks of the heap; without it a claim of the route asks nothing about them. -/
def RouteStrings (program : CheckedProgram) : Prop :=
  StringsDefined program ∨ ∃ (kind : RuntimeTable) (op : kind.Op),
    (routeTable kind).readsStrings op = true ∧ ∃ identifier fundef,
      LP64ClightContext.context.identifier (kind.table.symbol op) = some identifier ∧
        (identifier, .function fundef) ∈ program.input.definitions

/-! ## The definitions of a program -/

/-- The C names of the operations of the tables that the counted route has no refinement for at the
switches `need`: those of the `Array` table whose switches are not set (`RouteNeeds.hasArrayCall`),
and those of a runtime table that `(routeTable kind).has need` leaves out. -/
def RouteNeeds.missing (need : RouteNeeds) : List String :=
  (ArrayOp.all.filter fun op => !need.hasArrayCall op).map ArrayOp.symbol ++
    RuntimeTable.kinds.flatMap fun kind =>
      (kind.all.filter fun op => !(routeTable kind).has need op).map kind.table.symbol

/-- The C name of an operation of the `Array` table without its switches is in
`RouteNeeds.missing`. -/
theorem RouteNeeds.mem_missing_array {need : RouteNeeds} {op : ArrayOp}
    (other : need.hasArrayCall op = false) : op.symbol ∈ need.missing :=
  List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨ArrayOp.mem_all op, by rw [other]; rfl⟩))

/-- The C name of an operation of a runtime table without a refinement is in
`RouteNeeds.missing`. -/
theorem RouteNeeds.mem_missing {need : RouteNeeds} {kind : RuntimeTable} {op : kind.Op}
    (other : (routeTable kind).has need op = false) : kind.table.symbol op ∈ need.missing :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨kind.mem_all op, by rw [other]; rfl⟩)⟩)

/-- **What the calls of the tables ask of a program** at the switches `need`: distinct definition
names, its definition at the C name of an operation of the `Array` table or of an exported `Nat`
function is the external function of its contract (`arrays`, `nats`), its definitions of the exact
quotients have their slices (`exacts`), it defines nothing of a runtime table or passes the check of
the table (`runtimeCalls`), and it defines no operation of `need.missing` (`missing`). -/
structure TablesDefined (need : RouteNeeds) (program : CheckedProgram) : Prop where
  nodup : (program.input.definitions.map Prod.fst).Nodup
  arrays :
    ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ program.input.definitions →
          fundef = ArrayCall.callee op
  nats :
    ∀ (op : NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ program.input.definitions →
          ∃ parameterTypes resultType convention,
            fundef = .external (Contract.NatCall.family.entry op).external parameterTypes
              resultType convention
  exacts : DivExact.Slices program
  runtimeCalls :
    ∀ kind : RuntimeTable, definesAny (kind.all.map kind.table.symbol) program = false ∨
      (routeTable kind).Defined program
  missing : definesAny need.missing program = false

/-- A program without a definition at the C names of the operations `all` of a table meets every
condition on these definitions. -/
private theorem of_undefined {Op : Type} {all : List Op} (complete : ∀ op, op ∈ all)
    {symbol : Op → String} {program : CheckedProgram}
    {holds : Op → Clight.Ident → Clight.Fundef → Prop}
    (none : definesAny (all.map symbol) program = false) (op : Op) (identifier : Clight.Ident)
    (fundef : Clight.Fundef)
    (named : LP64ClightContext.context.identifier (symbol op) = some identifier)
    (member : (identifier, .function fundef) ∈ program.input.definitions) :
    holds op identifier fundef :=
  absurd member (not_mem_of_definesAny none (List.mem_map_of_mem (complete op)) named)

/-- **The definitions of a program from evaluations of the kernel.** In a program with distinct
definition names, let each table have no definition at all or pass its own check of every definition,
and let no operation of `need.missing` be defined. Then `TablesDefined need program`. -/
theorem TablesDefined.of_checks {need : RouteNeeds} {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (arrays : definesAny (ArrayOp.all.map ArrayOp.symbol) program = false ∨
      (ArrayCallees.ofNodup program nodup).Externals)
    (nats : definesAny (NatCallOp.all.map NatCallOp.symbol) program = false ∨
      NatExternal.Externals program)
    (exacts : definesAny (ExactOp.all.map ExactOp.symbol) program = false ∨
      DivExact.Checks program)
    (runtimeCalls :
      ∀ kind : RuntimeTable, definesAny (kind.all.map kind.table.symbol) program = false ∨
        (routeTable kind).Defined program)
    (missing : definesAny need.missing program = false) : TablesDefined need program where
  nodup := nodup
  arrays := arrays.elim (of_undefined ArrayOp.mem_all) (·.defines)
  nats := nats.elim (of_undefined NatCallOp.mem_all) (NatExternal.defines_of_externals nodup)
  exacts := exacts.elim (of_undefined ExactOp.mem_all) (·.slices nodup)
  runtimeCalls := runtimeCalls
  missing := missing

/-- **A program that defines no operation of a runtime table that reads strings has `RouteStrings`
only by `StringsDefined`**, the condition of the routes without runtime tables. -/
theorem RouteStrings.stringsDefined {program : CheckedProgram} (reads : RouteStrings program)
    (none :
      ∀ kind : RuntimeTable, definesAny
        ((kind.all.filter (routeTable kind).readsStrings).map kind.table.symbol) program = false) :
    StringsDefined program := by
  refine reads.resolve_right ?_
  rintro ⟨kind, op, read, identifier, fundef, named, member⟩
  exact not_mem_of_definesAny (none kind)
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨kind.mem_all op, read⟩)) named member

/-! ## All tables -/

/-- The contracts of the tables of standard externs besides those of `contractArrayRuntimeOver`: the
exported `Nat` functions, the exact quotients, the writes of arrays with any number of references
(`Contract.arrayWriteEntries`) and the runtime tables. With them the contract of the slow path of
`lean_int_to_nat`, which the calls of `Int.natAbs` need (`RouteFunctions.natAbs`). -/
def routeTableEntries : List Contract.Entry :=
  Contract.NatCall.family.entries ++ (Contract.NatDivExact.family.entries ++
    (Contract.IntDivExact.callEntries ++ (Contract.NatAbs.family.entries ++
      (Contract.arrayWriteEntries ++
        RuntimeTable.kinds.flatMap fun kind => (routeTable kind).entries))))

/-- The contract of the slow path of `lean_int_to_nat` is in `routeTableEntries`. -/
theorem natAbs_mem_routeTableEntries {contract : Contract.Entry}
    (found : contract ∈ Contract.NatAbs.family.entries) : contract ∈ routeTableEntries :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ found)))

/-- **The calls of all tables refine at the tie of the counted route**, at every framed ghost with
the headers and every `need`. For a program with `TablesDefined need program`, at a runtime with the
adapted `lean_is_scalar`, the contracts of the registry, those of the `Array` table and
`routeTableEntries`, and at every call relation `R` within the closed calls over a call relation
`calls` within the primitives with all tables: each table refines by its own theorem
(`TablesRefineAt.of_alone`), and an operation of `need.missing` has no call. -/
theorem RouteTie.tablesRefineAt {need : RouteNeeds} {code : Name → Value} {ghost : MpzGhost}
    {entry : BlockAllocation} (framed : ghost.Framed) [route : ghost.headed.Route entry]
    {program : CheckedProgram} (defined : TablesDefined need program) {runtime : Runtime.Interface}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost.headed)
    (arrayContracts : ContractLayer.IncludesOf arrayEntries runtime ghost.headed)
    (tableContracts : ContractLayer.IncludesOf routeTableEntries runtime ghost.headed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        primitives.withTables.call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    TablesRefineAt
      (WithCounts 0 (RouteTie need code (RouteStrings program) ghost.headed entry)) program
      runtime projectionIds P primitives directContext caller R := by
  have laws : TableKeeps ghost.headed entry
      (RouteTie need code (RouteStrings program) ghost.headed entry) := RouteTie.tableKeeps framed
  have undefined : ∀ {symbol : String}, symbol ∈ need.missing →
      ∀ {identifier : Clight.Ident} {fundef : Clight.Fundef},
        LP64ClightContext.context.identifier symbol = some identifier →
          (identifier, .function fundef) ∉ program.input.definitions :=
    fun listed _ _ named => not_mem_of_definesAny defined.missing listed named
  exact .of_alone within closed
    (fun R closed => RouteTie.arrayCallsRefineAt framed arrayContracts
      (fun _ => tableContracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))))
      defined.arrays (fun _ other _ _ => undefined (RouteNeeds.mem_missing_array other)) .inl closed)
    (fun R closed => NatExternal.natCallsRefineAtWith (laws.callInvariant projectionIds)
      (tableContracts.mono fun _ found => List.mem_append_left _ found) defined.nats closed)
    (fun R closed => laws.exactCallsRefineAt defined.exacts isScalar layer
      (tableContracts.mono fun _ found =>
        List.mem_append_right _ (List.mem_append_left _ found))
      (tableContracts.mono fun _ found =>
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))
      (fun _ _ _ _ _ => id) closed)
    (fun kind R closed => (defined.runtimeCalls kind).elim
      (fun none => .of_undefined fun op _ _ named =>
        not_mem_of_definesAny none (List.mem_map_of_mem (kind.mem_all op)) named)
      fun passed => (routeTable kind).refines framed defined.nodup passed
        (fun _ other _ _ => undefined (RouteNeeds.mem_missing other))
        (fun op read identifier fundef named member =>
          .inr ⟨kind, op, read, identifier, fundef, named, member⟩) isScalar layer
        (tableContracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, found⟩)))))) closed)

/-- The runtimes `base` with the contracts `routeTableEntries` at each ghost when `externs = true`. -/
def externBase (externs : Bool) (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    Runtime.Interface :=
  match externs with
  | true => externalUnion (base ghost) (ContractLayer.Call routeTableEntries ghost (base ghost))
  | false => base ghost

/-- What `base` has at every ghost and further external calls keep, `externBase externs base` has. -/
theorem externBase_of_lift {externs : Bool} {base : MpzGhost → Runtime.Interface}
    {holds : MpzGhost → Runtime.Interface → Prop}
    (lift :
      ∀ {ghost : MpzGhost} {runtime : Runtime.Interface}
        (added :
          Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
            Memory.State → Prop), holds ghost runtime → holds ghost (externalUnion runtime added))
    (atBase : ∀ ghost, holds ghost (base ghost)) (ghost : MpzGhost) :
    holds ghost (externBase externs base ghost) := by
  cases externs
  · exact atBase ghost
  · exact lift _ (atBase ghost)

/-- `externBase true base` has the contracts of the tables. -/
theorem externBase_contracts (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf routeTableEntries (externBase true base ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- `externBase externs base` has one trace when `base` does. -/
theorem externBase_silent {externs : Bool} {base : MpzGhost → Runtime.Interface}
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    (ghost : MpzGhost) (trace : (externBase externs base ghost).Trace) :
    trace = (externBase externs base ghost).emptyTrace := by
  cases externs
  · exact silent ghost trace
  · exact silent ghost trace

/-- The calls over stored values and the tables, when they are there, are calls of all tables over
the primitives with the stored values. -/
theorem withTables_of_withWarmCells {primitives : CertiLean.Runtime.Primitives}
    {stored : Name → Option CertiLean.Runtime.Value} {externs : Bool} {name : Name}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call :
      ((primitives.withTablesIf externs).withWarmCells stored).call name arguments state finalState
        result) :
    (primitives.withWarmCells stored).withTables.call name arguments state finalState result := by
  cases read : stored name with
  | some value =>
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored read] at call
    exact CertiLean.Runtime.Primitives.withTables_of_call
      (by rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored read]; exact call)
  | none =>
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other read] at call
    have lift :
        primitives.call name arguments state finalState result →
          (primitives.withWarmCells stored).call name arguments state finalState result := by
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other read]
      exact id
    cases externs with
    | false => exact CertiLean.Runtime.Primitives.withTables_of_call (lift call)
    | true => exact CertiLean.Runtime.Primitives.withTables_mono lift call

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing.Input

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header

section Names

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq EmitC.Utf8.Name.bytesBEq

/-- Whether an input of the list declares the name of an operation of a table of standard externs. The
names are compared by their UTF-8 bytes, so that the kernel can evaluate it. -/
def declaresTable (inputs : List Input) : Bool :=
  inputs.any fun member =>
    CertiLean.Runtime.Primitives.tableNames.any fun name => name == member.declaration.name

/-- No declaration of a list that fails `declaresTable` has the name of an operation. -/
theorem notMem_tableNames_of_declaresTable {inputs : List Input}
    (none : declaresTable inputs = false) {member : Input} (found : member ∈ inputs) :
    member.declaration.name ∉ CertiLean.Runtime.Primitives.tableNames := fun listed =>
  Bool.false_ne_true (none.symm.trans (List.any_eq_true.mpr
    ⟨member, found, List.any_eq_true.mpr ⟨_, listed, beq_self_eq_true _⟩⟩))

/-- No operation of a table is the source of a contract of the registry, of a conversion or of
`Int.ofNat`: one kernel evaluation over the names of all tables. -/
private theorem tableNames_sources :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      ((Contract.NatComparison.ofSource? name).isNone &&
        (Contract.OfNat.ofSource? name).isNone && (Contract.OfNat.intOfSource? name).isNone &&
        (Contract.OfNat.ofIntSource? name).isNone &&
        (Contract.OfBitVec.ofBitVecSource? name).isNone) = true ∧
      Source.canonical name ≠ ``Int.ofNat := by
  decide +kernel

/-- No operation of a table is the source of a kind of the Nat arithmetic. -/
private theorem tableNames_natKind (kind : NatArithClight.Kind) :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      Source.canonical name ≠ (NatArithRun.kindOp kind).source := by
  cases kind <;> decide +kernel

/-- No operation of a table is the source of a kind of the `Int` arithmetic. -/
private theorem tableNames_intKind (kind : IntArithClight.Kind) :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      Source.canonical name ≠ (IntArithRun.intOp kind).name := by
  rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel

end Names

/-- The functions of a selection of kinds of the `Int` arithmetic map no name whose canonical name is
the source of no kind. -/
private theorem intSelected_eq_none {name : Name}
    (notKind : ∀ kind, Source.canonical name ≠ (IntArithRun.intOp kind).name)
    (selected : List IntArithClight.Kind) : IntArithRun.selectedFunctions selected name = none := by
  induction selected with
  | nil => rfl
  | cons kind rest ih =>
    change (IntArithRun.functions (IntArithRun.intOp kind) (IntArithRun.lp64Function kind)
      name).or (IntArithRun.selectedFunctions rest name) = none
    rw [ih]
    simp only [IntArithRun.functions, notKind kind, ↓reduceIte, Option.or_none]

/-- **The function map of a module has no operation of a table of standard externs** when neither the
input nor a member declares one (`none`) and the links are links of modeled externs (`linked`), for
every selection of contracts and kinds and all tables of closed terms. -/
theorem contractModuleTableFunctionsNatInt_tableNames {input : Input} {members : List Input}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (none : declaresTable (input :: members) = false) {selection : ContractSelection}
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind} {arithSelected : List IntArithClight.Kind}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {name : Name}
    (listed : name ∈ CertiLean.Runtime.Primitives.tableNames) :
    input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
      arithSelected pointers cells name = .none := by
  have outside : ∀ {member : Input}, member ∈ input :: members → member.declaration.name ≠ name :=
    fun found same => notMem_tableNames_of_declaresTable none found (same ▸ listed)
  have unlinked : links.lookup name = .none := by
    rw [List.lookup_eq_none_iff]
    intro link found
    refine bne_iff_ne.mpr fun same =>
      CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed ?_
    rw [same]
    exact (linked link found).mem_primNames
  unfold contractModuleTableFunctionsNatInt
  split
  · rfl
  · split
    · rfl
    · have sources := tableNames_sources name listed
      rw [contractModuleFunctionsNat_eq_none
          (Bool.and_eq_true_iff.mpr ⟨sources.1, decide_eq_true sources.2⟩)
          (fun same => outside (.head _) same.symm) (fun _ found => outside (.tail _ found)) unlinked
          (NatArithRun.selectedFunctions_eq_none
            (fun kind => tableNames_natKind kind name listed) natSelected),
        intSelected_eq_none (fun kind => tableNames_intKind kind name listed)]
      rfl

end CertiLean.EndToEnd.Closing.Input

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- **What a module with calls of the tables of standard externs gives to its claim** over the base
runtimes `base`: they have the contracts of the tables at every ghost (`contracts`), the definitions
of the program at the C names of the operations are the ones that the contracts describe
(`defined`), and no input of `inputs` declares the name of an operation (`outside`). -/
structure ExternsReady (need : RouteNeeds) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (inputs : List EndToEnd.Closing.Input) : Prop where
  contracts : ∀ ghost, ContractLayer.IncludesOf routeTableEntries (base ghost) ghost
  defined : TablesDefined need program
  outside : EndToEnd.Closing.Input.declaresTable inputs = false

/-- A module without calls of the tables gives nothing. -/
theorem ExternsReady.none {need : RouteNeeds} {program : CheckedProgram}
    {base : MpzGhost → Runtime.Interface} {inputs : List EndToEnd.Closing.Input} :
    false = true → ExternsReady need program base inputs := nofun

end CertiLean.CompCert.V318.Concrete.Runtime
