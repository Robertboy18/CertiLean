/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Scalar.Unbox
import CertiLean.Simulation.Concrete.Call.AllTables
import CertiLean.Simulation.Concrete.Heap.TableKeeping
import CertiLean.Tactic.Certify.Closing.Float
import CertiLean.Tactic.Certify.Byte.ArrayClosing
import CertiLean.Tactic.Certify.Route.ByteEdit
import CertiLean.Tactic.Certify.Counted.IP
import CertiLean.Tactic.Certify.Fresh.Foreign
import CertiLean.Tactic.Certify.Calls.Name
import CertiLean.Tactic.Certify.Calls.Panic
import CertiLean.Tactic.Certify.Array.MarkCalls
import CertiLean.Tactic.Certify.Calls.Ref
import CertiLean.Tactic.Certify.Route.StringWrites
import CertiLean.Tactic.Certify.String.WriteCalls
import CertiLean.Tactic.Certify.Fresh.BytesRoute
import CertiLean.Tactic.Certify.String.Tests
import CertiLean.Tactic.Certify.Route.Arrays
import CertiLean.Tactic.Certify.Route.Numbers
import CertiLean.Tactic.Certify.Route.Tables
import CertiLean.Tactic.Certify.Scalar.ExportClosing
import CertiLean.Contract.Rows.DivExactCheck
import CertiLean.Contract.Rows.Nat.IntArithTables

/-!
# The calls of the tables of standard externs on the counted route

A body on the counted route may call the operations of the tables of standard externs
(`Primitives.withTables`). `RouteTie.tablesRefineAt` proves that all of them refine at the tie of the
route, from one theorem for each table:

| operations | asked of `need` | theorem |
|---|---|---|
| the `Array` table | `RouteNeeds.hasArrayCall` | `RouteTie.arrayCallsRefineAt` |
| the exported `Nat` functions | none | `NatExternal.natCallsRefineAt` |
| the exact quotients of `Nat` and `Int` | none | `TableKeeps.exactCallsRefineAt` |
| a runtime table `kind` | `(routeTable kind).has` | `(routeTable kind).refines` |

* `RouteTable kind`: what the route has for a runtime table: the operations whose calls refine, their
  contracts, what it checks of a program, and the theorem. `routeTable` gives it for every table, so
  **a new table adds one case there** and nothing else of this module changes. `RouteTable.none` is
  the case of a table without a refinement, `RouteTable.bytes` the one of the reads of byte arrays,
  `RouteTable.numbers` the one of the number table, `RouteTable.scalars` the one of the exported
  functions on floats, `RouteTable.names` the one of the comparison of names and the hash of
  strings, and `RouteTable.panics` the one of `panicCore`. `RouteTable.freshBytes` covers string
  construction and conversion, and `RouteTable.stringTests` covers comparisons and position tests.
* `RouteStrings program`: the program defines a C function that reads strings, one of the `Array` table
  or one of a runtime table (`RouteTable.readsStrings`). It is the condition under which the tie of the
  route has the strings and thunks. In a program that defines no such function of a runtime table it
  gives `StringsDefined` (`RouteStrings.stringsDefined`).
* `RouteConfig.missing`: the C names of the operations without a refinement. A program with calls of
  the tables must not define a C function of one of these names (`definesAny`), so it has no call of
  them.
* `TablesDefined need program`: what the calls ask of the program: its definitions at the C names of
  the operations are the ones that the contracts describe. `TablesDefined.of_checks` gives it from
  evaluations of the kernel, one for each table that the program does not define at all.
* `routeTableEntries`: the contracts of the tables besides those of `contractArrayRuntimeOver`, and
  the one of the slow path of `lean_int_to_nat`, for the calls of `Int.natAbs`.
  `externBase externs base` adds them to a base runtime at `externs = .tables gives`.
* `includesOf_routeTableEntries_ownAnswers`: every runtime meets the contracts of the foreign calls at the
  relation `Contract.ownAnswers`, so a claim for all `gives` asks nothing of the runtime about them.
* `ExternsReady gives need program base inputs`: what a module with calls of the tables gives to its claim:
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
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp CallFamily)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries)

/-! ## One runtime table -/

/-- **What the counted route has for the calls of one runtime table.** The theorem `refines` is about
every program, ghost of the route and call relation, at the tie of the route with any switches
`need`. A proof at every tie with the laws `TableKeeps` gives it through `RouteTie.tableKeeps`. -/
structure RouteTable (kind : CallFamily) where
  /-- Whether the calls of an operation refine at the switches `need`. A program with calls of the
  tables defines no C function of another operation (`RouteConfig.missing`). -/
  has : RouteConfig → kind.Op → Bool
  /-- Whether the calls of an operation read string objects. In a program that defines such an
  operation the tie of the route has the strings (`RouteStrings`). -/
  readsStrings : kind.Op → Bool := fun _ => false
  /-- The contracts of the operations, besides those of the registry. Only those of the foreign calls
  depend on the answers `gives`. -/
  entries : Source.Model.ForeignAnswers → List Contract.Entry
  /-- What the kernel checks of the definitions at the C names of the operations, in a program that has
  one of them. -/
  Defined : CheckedProgram → Prop
  /-- **The calls of the table refine at the tie of the route.** Let `unit` have distinct
  definition names (`nodup`), definitions that pass the check (`defined`) and none of an operation
  outside `has` (`others`), let `program` contain it (`contains`), at a runtime with the adapted
  `lean_is_scalar`, the contracts of the registry and those of `entries`, and let the tie have its
  strings when `unit` defines an operation that reads them (`used`). Then the calls of the C functions
  of `unit` refine in `program` at every call relation `R` within the closed calls over the primitives
  with this table alone. The contracts and the source steps have the same answers `gives` of the foreign
  calls, any relation. -/
  refines :
    ∀ {gives : Source.Model.ForeignAnswers} {need : RouteConfig} {code : Name → Value}
      {strings : Prop} {ghost : MpzGhost} {entry : BlockAllocation} (_framed : ghost.Framed) [_route : ghost.headed.Route entry]
      {unit program : CheckedProgram} (_contains : program.input.Contains unit.input)
      (_nodup : (unit.input.definitions.map Prod.fst).Nodup) (_defined : Defined unit)
      (_others :
        ∀ op, has need op = false → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
          LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
            (identifier, .function fundef) ∉ unit.input.definitions)
      (_used :
        ∀ op, readsStrings op = true → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
          LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
            (identifier, .function fundef) ∈ unit.input.definitions → strings)
      {runtime : Runtime.Interface} (_isScalar : IsScalarRuntimeLayer.Includes runtime)
      (_layer : ContractLayer.Includes runtime ghost.headed)
      (_contracts : ContractLayer.IncludesOf (entries gives) runtime ghost.headed)
      {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
      {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
      {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
      (_closed :
        ∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable (kind.table gives)).call Source.Model.enter Source.Model.leave name
            arguments state finalState result),
      TableCallsRefineAt (kind.table gives)
        (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime projectionIds P
        primitives directContext caller R (definitions := unit.input.definitions)

/-- A table without a refinement: a program with calls of the tables defines no C function of it. -/
def RouteTable.none (kind : CallFamily) : RouteTable kind where
  has _ _ := false
  entries _ := []
  Defined _ := True
  refines := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ others _ _ _ _ _ _ _ _ _ _ _ _
    exact .of_undefined fun op => others op rfl

/-- Binary64 arrays supply the size and the loads of both accessors. -/
def RouteTable.floats : RouteTable (.fixed .floats) where
  has need _ := need.floats
  entries _ := FloatCall.entries
  Defined := FloatCall.Externals
  refines := by
    intro _ need _ _ _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ _ _ _ _ closed
    cases on : need.floats with
    | false => exact .of_undefined fun op => others op on
    | true =>
      exact FloatCall.callsRefineAt nodup defined _ contracts (fun held => held.2.floatArrays on)
        closed

/-- The reads of byte arrays, which need the byte array tie of the switch `bytes`. -/
def RouteTable.bytes : RouteTable (.fixed .bytes) where
  has need _ := need.bytes
  entries _ := ByteArrayCall.entries
  Defined := ByteArrayCall.Externals
  refines := by
    intro _ need _ _ _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ _ _ _ _ closed
    cases on : need.bytes with
    | false => exact .of_undefined fun op => others op on
    | true =>
      exact ByteArrayCall.byteArrayCallsRefineAt (fun held => held.2.byteArrays on)
        (fun op _ _ _ _ => contracts.mono fun _ found => by
          cases List.mem_singleton.mp found
          exact ByteArrayCall.entry_mem op)
        (ByteArrayCall.defines_of_externals nodup defined) (fun _ _ _ _ _ => id) closed

/-- Read-only clients keep the payload tie. A writer also needs the storage invariant. -/
def RouteTable.writes : RouteTable (.fixed .writes) where
  has need
    | .read _ | .getBang => need.bytes
    | .empty => true
    | .push | .copySlice => need.bytes && need.byteWrites
  entries _ := ByteWrite.entries
  Defined := ByteWrite.Externals
  refines := by
    intro _ need _ _ _ _ framed _ _ _ _ nodup defined others _ _ _ _ contracts _ _ _ _ _ _ closed
    cases on : need.bytes && need.byteWrites with
    | true =>
      have ⟨reads, writes⟩ := Bool.and_eq_true_iff.mp on
      exact ByteWrite.callsEdit nodup defined (ByteWrite.routeRule framed.headed reads writes)
        contracts _ closed _ _
    | false =>
      refine ByteWrite.callsRefineAt (ByteWrite.keepsBuffer framed.headed) nodup defined
        (contracts.mono ByteWrite.routeSubset)
        ?_ closed
      intro op id fd eq member
      have absent := others op
      cases op with
      | read _ | getBang =>
        intro a s m held
        cases on : need.bytes with
        | true => exact held.2.byteArrays on
        | false => exact absurd member (absent on id fd eq)
      | empty => trivial
      | push | copySlice => exact absurd member (absent on id fd eq)

/-- The number table: every operation refines at every `need`, since the tie of the route survives a
decrement, an erasure and a new big number (`TableKeeps.numberCallsRefineAt`). -/
def RouteTable.numbers : RouteTable (.fixed .numbers) where
  has _ _ := true
  entries _ := Number.contracts
  Defined := Number.Checks
  refines := by
    intro _ need code strings _ entry framed _ _ _ contains nodup defined _ _ _ isScalar layer
      contracts projectionIds _ _ _ _ _ closed
    have step := RouteTie.step (need := need) (code := code) (strings := strings) (entry := entry)
      (projectionIds := projectionIds) framed.headed
    exact (RouteTie.tableKeeps framed).numberCallsRefineAt step.decrement step.erase contains nodup
      defined isScalar layer contracts closed

/-- The exported functions on scalars, which touch no object: every operation refines at every tie
(`ScalarExport.calls`). -/
def RouteTable.scalars : RouteTable (.fixed .scalars) where
  has _ _ := true
  entries _ := Contract.ScalarExport.entries
  Defined := ScalarExport.Externals
  refines := by
    intro _ _ _ _ _ _ _ _ _ _ _ nodup defined _ _ _ _ _ contracts _ _ _ _ _ _ closed
    exact ScalarExport.calls nodup defined contracts _ closed _ _

/-- The comparison of names and the hash of strings. Both read strings, which the read tie of the
switch `arrays` has. The comparison also reads the hash words of the names, which are scalar fields,
so it needs the switch `scalars` too (`NameCall.Held`). -/
def RouteTable.names : RouteTable (.fixed .names) where
  has need
    | .beq => need.arrays && need.scalars
    | .hash => need.arrays
  readsStrings _ := true
  entries _ := NameCall.entries
  Defined := NameCall.Externals
  refines := by
    intro _ need _ _ _ _ _ _ _ _ _ nodup defined others used _ _ _ contracts _ _ _ _ _ _ closed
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
def RouteTable.panics : RouteTable (.fixed .panics) where
  has need _ := need.drops && need.arrays
  readsStrings _ := true
  entries _ := PanicCall.entries
  Defined := PanicCall.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts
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

/-- Thunk, reference and finished task allocation, and the reads and writes of single-threaded
references. The writes need the switch `cells`: every counted reference can be written. -/
def RouteTable.refs : RouteTable (.fixed .refs) where
  has := RefCall.has
  entries _ := RefCall.entries
  Defined := RefCall.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others _ _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    exact RefCall.callsRefineAt (EndToEnd.tableDefines .refs RefCall.callee nodup defined)
      contracts (RouteTie.keepsAllocationWith framed.headed true)
      (by
        intro ids
        exact (RouteTie.step (projectionIds := ids) framed.headed).increment (ids := ids))
      (RouteTie.keepsReplacement framed.headed true)
      (fun op identifier fundef named member =>
        RefCall.supports (Bool.of_not_eq_false fun off => others op off identifier fundef named member))
      closed
/-- Append, push and replacement can release the input and allocate a copy. -/
def RouteTable.stringWrites : RouteTable (.fixed .stringWrites) where
  has need _ := need.drops && need.arrays && need.stringWrites
  readsStrings _ := true
  entries _ := Source.Model.StringWriteOp.entries
  Defined := Source.Model.StringWriteOp.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    cases on : need.drops && need.arrays && need.stringWrites with
    | false => exact .of_undefined fun op => others op on
    | true =>
      simp only [Bool.and_eq_true] at on
      obtain ⟨⟨drops, arrays⟩, writing⟩ := on
      exact Source.Model.StringWriteOp.callsRefineAt
        (fun op identifier fundef named member =>
          RouteTie.stringWriteLaws framed.headed drops arrays writing
            (used op rfl identifier fundef named member))
        (EndToEnd.tableDefines .stringWrites Source.Model.StringWriteOp.callee nodup defined)
        contracts closed

/-- The address conversions borrow an array or a string. Only parsing reads strings. -/
def RouteTable.ip : RouteTable (.fixed .ip) where
  has need _ := need.arrays
  readsStrings
    | .parse _ => true
    | .render _ => false
  entries _ := CountedIP.entries
  Defined := IPCall.Externals
  refines := by
    intro _ need _ _ _ _ framed _ _ _ _ nodup defined others used _ _ _ contracts _ _ _ _ _ _ closed
    refine CountedIP.callsRefineAt (CountedIP.laws framed.headed) nodup defined contracts
      (fun op identifier fundef named member _ _ _ held => ?_) closed
    have on := Bool.of_not_eq_false fun off => others op off identifier fundef named member
    refine fun {_ _} found {_} read => CountedIP.input (held.reads on).1 op ?_ found read
    cases op with
    | parse p => exact fun _ => ((held.reads on).2 (used (.parse p) rfl _ _ named member)).1
    | render => exact nofun

/-- A foreign call reads arguments of its declared types and allocates any answer of the result type. -/
def RouteTable.foreign (op : Source.Model.ForeignOp) : RouteTable (.foreign op) where
  has need _ := ForeignCalls.supports need op.1
  readsStrings _ := op.1.reads Source.Model.Shape.isText
  entries gives := [Contract.foreignEntry gives op.1]
  Defined := ForeignCalls.Externals op.1
  refines := by
    intro _ need _ _ _ _ framed _ _ _ _ nodup defined others used _ _ _ contracts _ _ _ _ _ _ closed
    cases on : ForeignCalls.supports need op.1 with
    | false => exact .of_undefined fun _ => others () on
    | true =>
      exact ForeignCalls.callsRefineAt (ForeignCalls.laws framed)
        (EndToEnd.familyDefines (.foreign op) (fun _ => ForeignCalls.callee op.1) nodup fun _ => defined)
        contracts (fun identifier fundef named member =>
          ForeignCalls.access framed on fun reads => used () reads identifier fundef named member) closed

/-- String construction and UTF-8 conversion, with the switches of each operation. -/
def RouteTable.freshBytes : RouteTable (.fixed .freshBytes) where
  has := RouteTie.hasFreshBytes
  readsStrings (op : Source.Model.FreshBytesOp) := op == .encode
  entries _ := FreshBytes.entries
  Defined := FreshBytes.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    refine FreshBytes.callsRefineAt contracts ?_ closed
    intro op i f named member
    refine ⟨EndToEnd.tableDefines .freshBytes FreshBytes.callee nodup defined op i f named member,
      RouteTie.freshBytesLaws framed ?_ (fun eq => used op (by rw [eq]; rfl) i f named member)⟩
    cases h : RouteTie.hasFreshBytes need op
    · exact (others op h i f named member).elim
    · rfl

/-- String comparisons and position tests read the string objects of the heap. -/
def RouteTable.stringTests : RouteTable (.fixed .stringTests) where
  has need _ := need.arrays
  readsStrings _ := true
  entries _ := StringTests.entries
  Defined := StringTests.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    letI : ObjectReading := .constant
    refine StringTests.callsRefineAt contracts ?_ closed
    intro op i f named member
    refine ⟨EndToEnd.tableDefines .stringTests StringTests.callee nodup defined op i f named member,
      ?_⟩
    cases h : need.arrays
    · exact (others op h i f named member).elim
    · exact fun held => ((held.2.reads h).2 (used op rfl i f named member)).1

/-- Propagation on the array table's ordinary layout. The carrier of each
array is clear, so the direct return preserves the tie and all ownership. -/
def RouteTable.arrayMarks : RouteTable (.fixed .arrayMarks) where
  has need _ := need.arrays
  entries _ := [Contract.ArrayMark.entry]
  Defined := ArrayMarkCall.Externals
  refines := by
    intro _ need _ _ _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ primitives _ _ _
      closed
    refine TableCallsRefineAt.of_runs (q := primitives) ArrayMarkCall.callee
      (fun _ => Contract.ArrayMark.entry.spec.arguments) (fun _ => ⟨_, _, rfl⟩) ?_
      (fun _ _ _ _ _ => id)
      (EndToEnd.tableDefines .arrayMarks ArrayMarkCall.callee nodup defined) closed ?_
    · rintro _ _ _ _ _ ⟨_, _, _, _, -, -, -, rfl, -⟩ _
      rfl
    intro op identifier fundef named member _ _ _ _ _ step typed
    have on : need.arrays = true := Bool.of_not_eq_false fun off =>
      others op off identifier fundef named member
    exact ((ArrayMarkCall.refines (op := op) on step).externalCallRunAt contracts
      (.head _) typed).fundefCallRunAt _ _

/-- **What the route has for every runtime table.** A new table adds one case here. -/
def routeTable : (kind : CallFamily) → RouteTable kind
  | .fixed .bytes => .bytes
  | .fixed .writes => .writes
  | .fixed .floats => .floats
  | .fixed .numbers => .numbers
  | .fixed .ip => .ip
  | .fixed .scalars => .scalars
  | .fixed .names => .names
  | .fixed .panics => .panics
  | .fixed .refs => .refs
  | .fixed .stringWrites => .stringWrites
  | .fixed .freshBytes => .freshBytes
  | .fixed .stringTests => .stringTests
  | .fixed .arrayMarks => .arrayMarks
  | .foreign op => .foreign op

/-- **The program defines a C function that reads strings**: an operation on strings or thunks of the
`Array` table (`StringsDefined`), or an operation of a runtime table that reads string objects
(`RouteTable.readsStrings`). Under this condition the tie of the counted route has the strings and
thunks of the heap; without it a claim of the route asks nothing about them. -/
def RouteStrings (program : CheckedProgram) : Prop :=
  StringsDefined program ∨ ∃ (kind : CallFamily) (op : kind.Op),
    (routeTable kind).readsStrings op = true ∧ ∃ identifier fundef,
      LP64ClightContext.context.identifier (kind.symbol op) = some identifier ∧
        (identifier, .function fundef) ∈ program.input.definitions

/-! ## The definitions of a program -/

section

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- A family can be left out only when the counted body check excludes every
one of its Lean names. Unrelated C declarations can then remain in the program. The names are compared
by their bytes, since the kernel evaluates this for each foreign call. -/
def excludedFamily (excluded : List Name) (kind : CallFamily) : Bool :=
  !excluded.isEmpty && kind.all.all fun op => excluded.contains (kind.name op)

/-- Every name of a family that is left out is excluded. -/
theorem mem_of_excludedFamily {excluded : List Name} {kind : CallFamily}
    (active : excludedFamily excluded kind = true) (op : kind.Op) : kind.name op ∈ excluded :=
  List.contains_iff_mem.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp active).2 op (kind.mem_all op))

end

/-- The C names of the operations of the tables that the counted route has no refinement for at the
switches `need`: those of the `Array` table whose switches are not set (`RouteNeeds.hasArrayCall`),
and those of an active runtime table that `(routeTable kind).has need` leaves out. -/
def RouteConfig.missing (need : RouteConfig) (excluded : List Name := []) : List String :=
  (ArrayOp.all.filter fun op => !need.hasArrayCall op).map ArrayOp.symbol ++
    CallFamily.kinds.flatMap fun kind =>
      if excludedFamily excluded kind then [] else
      (kind.all.filter fun op => !(routeTable kind).has need op).map kind.symbol

/-- The original switches leave both byte writes disabled. -/
def RouteNeeds.missing (need : RouteNeeds) (excluded : List Name := []) : List String :=
  RouteConfig.missing need excluded

/-- The C name of an operation of the `Array` table without its switches is in
`RouteConfig.missing`. -/
theorem RouteNeeds.mem_missing_array {excluded : List Name} {need : RouteConfig} {op : ArrayOp}
    (other : need.hasArrayCall op = false) : op.symbol ∈ need.missing excluded :=
  List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨ArrayOp.mem_all op, by rw [other]; rfl⟩))

/-- The C name of an operation of a runtime table without a refinement is in
`RouteConfig.missing`. -/
theorem RouteNeeds.mem_missing {excluded : List Name} {need : RouteConfig} {kind : CallFamily} {op : kind.Op}
    (active : excludedFamily excluded kind = false)
    (other : (routeTable kind).has need op = false) : kind.symbol op ∈ need.missing excluded := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, ?_⟩)
  rw [active]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨kind.mem_all op, by rw [other]; rfl⟩)

/-- **What the calls of the tables ask of a program** at the switches `need`: distinct definition
names, its definition at the C name of an operation of the `Array` table or of an exported `Nat`
function is the external function of its contract (`arrays`, `nats`), its definitions of the exact
quotients have their slices (`exacts`), it defines nothing of a runtime table or passes the check of
the table (`runtimeCalls`), and it defines no operation of `need.missing` (`missing`). -/
structure TablesDefined (need : RouteConfig) (program : CheckedProgram)
    (excluded : List Name := []) : Prop where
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
    ∀ kind : CallFamily, definesAny (kind.all.map kind.symbol) program = false ∨
      (routeTable kind).Defined program
  missing : definesAny (need.missing excluded) program = false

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
theorem TablesDefined.of_checks {need : RouteConfig} {program : CheckedProgram} {excluded : List Name}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (arrays : definesAny (ArrayOp.all.map ArrayOp.symbol) program = false ∨
      (ArrayCallees.ofNodup program nodup).Externals)
    (nats : definesAny (NatCallOp.all.map NatCallOp.symbol) program = false ∨
      NatExternal.Externals program)
    (exacts : definesAny (ExactOp.all.map ExactOp.symbol) program = false ∨
      DivExact.Checks program)
    (runtimeCalls :
      ∀ kind : CallFamily, definesAny (kind.all.map kind.symbol) program = false ∨
        (routeTable kind).Defined program)
    (missing : definesAny (need.missing excluded) program = false) : TablesDefined need program excluded where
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
      ∀ kind : CallFamily, definesAny
        ((kind.all.filter (routeTable kind).readsStrings).map kind.symbol) program = false) :
    StringsDefined program := by
  refine reads.resolve_right ?_
  rintro ⟨kind, op, read, identifier, fundef, named, member⟩
  exact not_mem_of_definesAny (none kind)
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨kind.mem_all op, read⟩)) named member

/-- **The table calls of one C file of a program**: `program` contains a program `unit` whose
definitions meet `TablesDefined need unit`, and the C function of every call of an operation of the
tables by a function over the function table `functionInfo` is one of them. A program that meets
`TablesDefined` itself is its own `unit` (`TablesDefined.unit`); a generated C file is one in every
program that contains it (`TablesDefined.within`). -/
def TablesUnit (need : RouteConfig) (program : CheckedProgram)
    (functionInfo : Name → Option Direct.FunctionInfo) (excluded : List Name := []) : Prop :=
  ∃ unit : CheckedProgram, program.input.Contains unit.input ∧ TablesDefined need unit excluded ∧
    ∀ ⦃directContext : Direct.Context⦄, directContext.functionInfo = functionInfo →
      ∀ ⦃caller : Clight.Function⦄ ⦃declaration : LetDecl .impure⦄
        (call : ErasedExternCallLet program directContext caller declaration),
          call.cName ∈ CertiLean.Runtime.Primitives.tableSymbols →
            (call.identifier, .function call.fundef) ∈ unit.input.definitions

/-- A program whose definitions meet the conditions of the tables is its own C file. -/
theorem TablesDefined.unit {need : RouteConfig} {program : CheckedProgram} {excluded : List Name}
    (defined : TablesDefined need program excluded)
    (functionInfo : Name → Option Direct.FunctionInfo) :
    TablesUnit need program functionInfo excluded :=
  ⟨program, .refl defined.nodup, defined, fun _ _ _ _ call _ => call.member⟩

/-- **The program `unit` declares the standard externs of a function table**: at the identifier of the
C name of each it has a definition. -/
def DeclaresExterns (unit : CheckedProgram) (functionInfo : Name → Option Direct.FunctionInfo) :
    Prop :=
  ∀ ⦃name : Name⦄ ⦃info : Direct.FunctionInfo⦄ ⦃cName : String⦄ ⦃identifier : Clight.Ident⦄,
    functionInfo name = some info → info.callMode = .standardExtern cName →
      LP64ClightContext.context.identifier cName = some identifier →
        ∃ definition, (identifier, definition) ∈ unit.input.definitions

/-- **A C file that meets the conditions of the tables serves every program that contains it**, when
it declares the standard externs of its function table: a call of an operation names the definition
of the program at its C name, which is the one of the file (`ProgramInput.Contains.eq_of_mem`). -/
theorem TablesDefined.within {need : RouteConfig} {program unit : CheckedProgram}
    {excluded : List Name} (defined : TablesDefined need unit excluded)
    (contains : program.input.Contains unit.input)
    {functionInfo : Name → Option Direct.FunctionInfo}
    (declares : DeclaresExterns unit functionInfo) :
    TablesUnit need program functionInfo excluded := by
  refine ⟨unit, contains, defined, fun directContext same caller declaration call listed => ?_⟩
  obtain ⟨info, found, required⟩ : ∃ info, functionInfo call.name = some info ∧ call.info = info := by
    have required := call.infoRequired
    unfold Direct.requireFunction at required
    rw [same] at required
    cases found : functionInfo call.name with
    | none => rw [found] at required; cases required
    | some info =>
      rw [found] at required
      dsimp only at required
      split at required
      · exact ⟨info, rfl, (Except.ok.inj required).symm⟩
      · cases required
  obtain ⟨definition, inner⟩ :=
    declares found (required ▸ call.callMode) call.identifierResolution
  exact contains.eq_of_mem call.member inner (.table listed call.identifierResolution) ▸ inner

/-- A program that contains one that defines a C function that reads strings defines it as well. -/
theorem RouteStrings.within {program unit : CheckedProgram}
    (contains : program.input.Contains unit.input) (reads : RouteStrings unit) :
    RouteStrings program :=
  reads.imp
    (fun ⟨op, string, identifier, fundef, named, member⟩ =>
      ⟨op, string, identifier, fundef, named,
        contains.mem member (.table op.symbol_mem_tableSymbols named)⟩)
    (fun ⟨kind, op, read, identifier, fundef, named, member⟩ =>
      ⟨kind, op, read, identifier, fundef, named,
        contains.mem member (.table (kind.symbol_mem_tableSymbols op) named)⟩)

/-! ## All tables -/

/-- The contracts of the tables of standard externs besides those of `contractArrayRuntimeOver`: the
exported `Nat` functions, the exact quotients, the writes of arrays with any number of references
(`Contract.arrayWriteEntries`), the heap unboxes and the runtime tables. With them the contract of the
slow path of
`lean_int_to_nat`, which the calls of `Int.natAbs` need (`RouteFunctions.natAbs`). The foreign calls have
the answers `gives`. -/
def routeTableEntries (gives : Source.Model.ForeignAnswers) : List Contract.Entry :=
  Contract.NatCall.family.entries ++ (Contract.NatDivExact.family.entries ++
    (Contract.IntDivExact.callEntries ++ (Contract.NatAbs.family.entries ++
      (Contract.arrayWriteEntries ++
        (Contract.objectUnboxEntries ++
          CallFamily.kinds.flatMap fun kind => (routeTable kind).entries gives)))))

/-- The four heap reads are available with the external tables, at the same ghost. -/
theorem objectUnbox_mem_routeTableEntries {gives : Source.Model.ForeignAnswers}
    {contract : Contract.Entry} (found : contract ∈ Contract.objectUnboxEntries) :
    contract ∈ routeTableEntries gives :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))))

/-- The contract of the slow path of `lean_int_to_nat` is in `routeTableEntries`. -/
theorem natAbs_mem_routeTableEntries {gives : Source.Model.ForeignAnswers}
    {contract : Contract.Entry} (found : contract ∈ Contract.NatAbs.family.entries) :
    contract ∈ routeTableEntries gives :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ found)))

/-- The C functions of the contracts do not depend on the answers of the foreign calls. -/
theorem map_external_routeTableEntries (gives : Source.Model.ForeignAnswers) :
    (routeTableEntries gives).map (·.external) = (routeTableEntries .none).map (·.external) := by
  have same : ∀ kind : CallFamily, ((routeTable kind).entries gives).map (·.external) =
      ((routeTable kind).entries .none).map (·.external) := fun kind => by
    cases kind with
    | fixed kind => cases kind <;> rfl
    | foreign op => rfl
  simp only [routeTableEntries, List.map_append, List.map_flatMap, same]

/-- A contract of the tables is that of a foreign call, or it is one at all answers. -/
theorem mem_routeTableEntries_cases {gives : Source.Model.ForeignAnswers} {contract : Contract.Entry}
    (member : contract ∈ routeTableEntries gives) :
    contract ∈ Source.Model.foreignCalls.map (Contract.foreignEntry gives) ∨
      ∀ other, contract ∈ routeTableEntries other := by
  simp only [routeTableEntries, List.mem_append, List.mem_flatMap] at member ⊢
  rcases member with found | found | found | found | found | found | ⟨kind, listed, found⟩
  · exact .inr fun _ => .inl found
  · exact .inr fun _ => .inr (.inl found)
  · exact .inr fun _ => .inr (.inr (.inl found))
  · exact .inr fun _ => .inr (.inr (.inr (.inl found)))
  · exact .inr fun _ => .inr (.inr (.inr (.inr (.inl found))))
  · exact .inr fun _ => .inr (.inr (.inr (.inr (.inr (.inl found)))))
  · cases kind with
    | fixed kind =>
      exact .inr fun _ => .inr (.inr (.inr (.inr (.inr (.inr ⟨_, listed, by cases kind <;> exact found⟩)))))
    | foreign op =>
      obtain rfl := List.mem_singleton.mp found
      exact .inl (List.mem_map_of_mem op.2)

/-- **The contracts of the tables are those of the foreign calls and the others.** At `ForeignAnswers.none`
the contract of a foreign call has no call, so the first part is about the other tables. -/
theorem includesOf_routeTableEntries {gives : Source.Model.ForeignAnswers} {runtime : Runtime.Interface}
    {ghost : MpzGhost} : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost ↔
      ContractLayer.IncludesOf (routeTableEntries .none) runtime ghost ∧
        ContractLayer.IncludesOf (Source.Model.foreignCalls.map (Contract.foreignEntry gives)) runtime
          ghost := by
  constructor
  · refine fun includes => ⟨⟨?_⟩, ⟨?_⟩⟩ <;> intro external args m trace v out call <;> cases call with
    | entry member external_eq trace_eq rule =>
      first
      | rcases mem_routeTableEntries_cases member with foreign | fixed
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp foreign
          obtain ⟨_, _, _, none, _⟩ := rule
          exact none.elim
        · exact includes.call (.entry (fixed gives) external_eq trace_eq rule)
      | obtain ⟨c, inside, rfl⟩ := List.mem_map.mp member
        refine includes.call (.entry ?_ external_eq trace_eq rule)
        simp only [routeTableEntries, List.mem_append, List.mem_flatMap]
        exact .inr (.inr (.inr (.inr (.inr (.inr
          ⟨_, (CallFamily.foreign ⟨c, inside⟩).mem_kinds, List.mem_singleton.mpr rfl⟩)))))
  · refine fun ⟨fixed, foreign⟩ => ⟨?_⟩
    intro external args m trace v out call
    cases call with
    | entry member external_eq trace_eq rule =>
      rcases mem_routeTableEntries_cases member with found | found
      · exact foreign.call (.entry found external_eq trace_eq rule)
      · exact fixed.call (.entry (found .none) external_eq trace_eq rule)

/-- **The premise of a claim about the foreign calls, in terms of the runtime alone**, at a ghost with the
frame law. Let `has` be the answers of the foreign calls. The runtime meets the contracts of the tables for
some choice of the calls exactly when it has the contracts of the other tables and it can give each answer of
`has`: from every memory where the model has a call with the inputs and the answer (`Contract.Called`), the C
function has some call that returns the answer. The calls of the runtime itself are such a choice
(`Contract.runsOf`). -/
theorem includesOf_routeTableEntries_iff {runtime : Runtime.Interface} {ghost : MpzGhost}
    (framed : ghost.Framed)
    {has : Source.Model.ForeignCall → List Source.Model.Answer → Source.Model.Answer → Prop} :
    (∃ runs, ContractLayer.IncludesOf (routeTableEntries ⟨has, runs⟩) runtime ghost) ↔
      ContractLayer.IncludesOf (routeTableEntries .none) runtime ghost ∧
        ∀ c ∈ Source.Model.foreignCalls, ∀ inputs x, has c inputs x →
          Contract.CanGive runtime ghost c inputs x := by
  rw [← Contract.includesOf_foreign_iff framed]
  exact ⟨fun ⟨_, all⟩ => ⟨(includesOf_routeTableEntries.mp all).1, _, (includesOf_routeTableEntries.mp all).2⟩,
    fun ⟨fixed, _, foreign⟩ => ⟨_, includesOf_routeTableEntries.mpr ⟨fixed, foreign⟩⟩⟩

/-- **Every runtime meets the contracts of the foreign calls at the relation `Contract.ownAnswers`**, when it has
the contracts of the other tables. So a claim that holds for all `gives` asks nothing of the
runtime about the foreign calls. -/
theorem includesOf_routeTableEntries_ownAnswers {runtime : Runtime.Interface} {ghost : MpzGhost}
    (fixed : ContractLayer.IncludesOf (routeTableEntries .none) runtime ghost) :
    ContractLayer.IncludesOf (routeTableEntries (Contract.ownAnswers runtime ghost)) runtime ghost :=
  includesOf_routeTableEntries.mpr ⟨fixed, Contract.includesOf_ownAnswers runtime ghost _⟩

/-- **The calls of all tables refine at the tie of the counted route**, at every framed ghost with
the headers and every `need`. For the callers over the function table of a C file of the program that
meets the conditions of the tables (`TablesUnit need program directContext.functionInfo`), at a
runtime with the adapted `lean_is_scalar`, the contracts of the registry, those of the `Array` table and
`routeTableEntries`, and at every call relation `R` within the closed calls over a call relation
`calls` within the primitives with all tables: each table refines by its own theorem
(`TablesRefineAt.of_alone`), and an operation of `need.missing` has no call. -/
theorem RouteTie.tablesRefineAt {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {code : Name → Value} {ghost : MpzGhost}
    {entry : BlockAllocation} (framed : ghost.Framed) [route : ghost.headed.Route entry]
    {program : CheckedProgram} {excluded : List Name} {directContext : Direct.Context}
    (unitDefined : TablesUnit need program directContext.functionInfo excluded)
    {runtime : Runtime.Interface}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost.headed)
    (arrayContracts : ContractLayer.IncludesOf arrayEntries runtime ghost.headed)
    (tableContracts : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost.headed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withTables gives).call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    TablesRefineAt gives
      (WithCounts 0 (RouteTie need code (RouteStrings program) ghost.headed entry)) program
      runtime projectionIds P primitives directContext caller R excluded := by
  obtain ⟨unit, contains, defined, own⟩ := unitDefined
  have laws : TableKeeps ghost.headed entry
      (RouteTie need code (RouteStrings program) ghost.headed entry) := RouteTie.tableKeeps framed
  have undefined : ∀ {symbol : String}, symbol ∈ need.missing excluded →
      ∀ {identifier : Clight.Ident} {fundef : Clight.Fundef},
        LP64ClightContext.context.identifier symbol = some identifier →
          (identifier, .function fundef) ∉ unit.input.definitions :=
    fun listed _ _ named => not_mem_of_definesAny defined.missing listed named
  exact .of_alone (fun _ call listed => own rfl call listed) within closed
    (fun R closed => RouteTie.arrayCallsRefineAt framed arrayContracts
      (fun _ => tableContracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))))
      defined.arrays (fun _ other _ _ => undefined (RouteNeeds.mem_missing_array other))
      (fun reads => .within contains (.inl reads)) closed)
    (fun R closed => NatExternal.natCallsRefineAt (laws.callInvariant projectionIds)
      (tableContracts.mono fun _ found => List.mem_append_left _ found) defined.nats closed)
    (fun R closed => laws.exactCallsRefineAt contains defined.exacts isScalar layer
      (tableContracts.mono fun _ found =>
        List.mem_append_right _ (List.mem_append_left _ found))
      (tableContracts.mono fun _ found =>
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))
      (fun _ _ _ _ _ => id) closed)
    (fun kind R closed => by
      intro decl call op named symbol outside stuck checked member
      cases active : excludedFamily excluded kind with
      | true => exact (checked.2 (mem_of_excludedFamily active op)).elim
      | false =>
        rcases defined.runtimeCalls kind with none | passed
        · exact (not_mem_of_definesAny none (List.mem_map_of_mem (kind.mem_all op))
            ((congrArg LP64ClightContext.context.identifier symbol).symm.trans
              call.identifierResolution) member).elim
        exact (routeTable kind).refines framed contains defined.nodup passed
          (fun _ other _ _ => undefined (RouteNeeds.mem_missing active other))
          (fun op read identifier fundef named member =>
            .within contains (.inr ⟨kind, op, read, identifier, fundef, named, member⟩)) isScalar
          layer
          (tableContracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, found⟩))))))) closed
          call op named symbol outside stuck checked.1 member)

/-- The runtimes `base`, at `externs = .tables gives` with the contracts `routeTableEntries gives` at each
ghost. -/
def externBase (externs : Source.Model.Externs) (base : MpzGhost → Runtime.Interface)
    (ghost : MpzGhost) : Runtime.Interface :=
  match externs with
  | .tables gives =>
      externalUnion (base ghost) (ContractLayer.Call (routeTableEntries gives) ghost (base ghost))
  | .none => base ghost

/-- What `base` has at every ghost and further external calls keep, `externBase externs base` has. -/
theorem externBase_of_lift {externs : Source.Model.Externs} {base : MpzGhost → Runtime.Interface}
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

/-- `externBase (.tables gives) base` has the contracts of the tables at the answers `gives`. -/
theorem externBase_contracts (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
    (ghost : MpzGhost) :
    ContractLayer.IncludesOf (routeTableEntries gives) (externBase (.tables gives) base ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- With calls of the tables the base runtime has the contracts of the heap unboxes. -/
theorem externBase_unboxes {externs : Source.Model.Externs} (on : externs.on = true)
    (base : MpzGhost → Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.objectUnboxEntries (externBase externs base ghost) ghost := by
  cases externs with
  | none => exact absurd on Bool.false_ne_true
  | tables gives =>
    exact (externBase_contracts gives base ghost).mono fun _ => objectUnbox_mem_routeTableEntries

/-- `externBase externs base` has one trace when `base` does. -/
theorem externBase_silent {externs : Source.Model.Externs} {base : MpzGhost → Runtime.Interface}
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    (ghost : MpzGhost) (trace : (externBase externs base ghost).Trace) :
    trace = (externBase externs base ghost).emptyTrace := by
  cases externs
  · exact silent ghost trace
  · exact silent ghost trace

/-- The calls over stored values and the tables, when they are there, are calls of all tables over
the primitives with the stored values. -/
theorem withTables_of_withWarmCells {primitives : CertiLean.Runtime.Primitives}
    {stored : Name → Option CertiLean.Runtime.Value} {externs : Source.Model.Externs} {name : Name}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call :
      ((primitives.withTablesIf externs).withWarmCells stored).call name arguments state finalState
        result) :
    ((primitives.withWarmCells stored).withTables externs.gives).call name arguments state finalState
      result := by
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
    | none => exact CertiLean.Runtime.Primitives.withTables_of_call (lift call)
    | tables => exact CertiLean.Runtime.Primitives.withTables_mono lift call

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
runtimes `base`: they have the contracts of the tables at every ghost (`contracts`), where the foreign
calls have the answers `gives`, the definitions
of the program at the C names of the operations are the ones that the contracts describe
(`defined`), and no input of `inputs` declares the name of an operation (`outside`). -/
structure ExternsReady (gives : Source.Model.ForeignAnswers) (need : RouteConfig)
    (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (inputs : List EndToEnd.Closing.Input)
    (excluded : List Lean.Name := []) : Prop where
  contracts : ∀ ghost, ContractLayer.IncludesOf (routeTableEntries gives) (base ghost) ghost
  defined : TablesDefined need program excluded
  outside : EndToEnd.Closing.Input.declaresTable inputs = false

/-- **What the claims of a module with calls of the tables ask of its program**: the facts of
`ExternsReady`, where the definitions at the C names of the operations are those of one C file of the
program, which declares the functions that the function table of `input` names (`TablesUnit`).
`ExternsReady` gives them (`ExternsReady.unit`), and those of a C file give them in every program that
contains it (`TablesDefined.within`). -/
structure ExternsUnit (gives : Source.Model.ForeignAnswers) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (input : EndToEnd.Closing.Input)
    (members : List EndToEnd.Closing.Input) (excluded : List Lean.Name := []) : Prop where
  contracts : ∀ ghost, ContractLayer.IncludesOf (routeTableEntries gives) (base ghost) ghost
  defined :
    TablesUnit need input.program (input.resolved.context input.runtime).functionInfo excluded
  outside : EndToEnd.Closing.Input.declaresTable (input :: members) = false

/-- A module without calls of the tables gives nothing. -/
theorem ExternsUnit.none {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {input : EndToEnd.Closing.Input} {members : List EndToEnd.Closing.Input}
    {excluded : List Lean.Name} : Source.Model.Externs.none.on = true →
      ExternsUnit Source.Model.Externs.none.gives need base input members excluded :=
  fun on => absurd on Bool.false_ne_true

/-- A program with `ExternsReady` is its own C file. -/
theorem ExternsReady.unit {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface}
    {input : EndToEnd.Closing.Input} {members : List EndToEnd.Closing.Input}
    {excluded : List Lean.Name}
    (ready : ExternsReady gives need input.program base (input :: members) excluded) :
    ExternsUnit gives need base input members excluded :=
  ⟨ready.contracts, ready.defined.unit _, ready.outside⟩

end CertiLean.CompCert.V318.Concrete.Runtime
