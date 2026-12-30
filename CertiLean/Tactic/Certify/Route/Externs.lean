/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Promises
public import CertiLean.Contract.Exact.Waits
public import CertiLean.Contract.Rows.DivExactCheck
public import CertiLean.Contract.Rows.Nat.IntArithTables
public import CertiLean.Contract.Scalar.Unbox
public import CertiLean.Simulation.Concrete.Call.AllTables
public import CertiLean.Simulation.Concrete.Heap.TableKeeping
public import CertiLean.Tactic.Certify.AllocationCall
public import CertiLean.Tactic.Certify.Array.Linear
public import CertiLean.Tactic.Certify.Array.MarkCalls
public import CertiLean.Tactic.Certify.Array.SetBang
public import CertiLean.Tactic.Certify.Byte.ArrayClosing
public import CertiLean.Tactic.Certify.Calls.Name
public import CertiLean.Tactic.Certify.Calls.Owner
public import CertiLean.Tactic.Certify.Calls.Panic
public import CertiLean.Tactic.Certify.Calls.Promise
public import CertiLean.Tactic.Certify.Calls.Ref
public import CertiLean.Tactic.Certify.Calls.Wait
public import CertiLean.Tactic.Certify.Closing.Float
public import CertiLean.Tactic.Certify.Counted.IP
public import CertiLean.Tactic.Certify.Fresh.BytesRoute
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.Route.Arrays
public import CertiLean.Tactic.Certify.Route.ByteEdit
public import CertiLean.Tactic.Certify.Route.Numbers
public import CertiLean.Tactic.Certify.Route.Others
public import CertiLean.Tactic.Certify.Route.StringWrites
public import CertiLean.Tactic.Certify.Route.Tables
public import CertiLean.Tactic.Certify.Scalar.ExportClosing
public import CertiLean.Tactic.Certify.String.Tests
public import CertiLean.Tactic.Certify.String.WriteCalls

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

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
  `RouteTable.beside` makes the case of a table with calls at which other threads act, from what the
  calling thread does alone. `RouteTable.refs`, `RouteTable.promises`, `RouteTable.waits` and `RouteTable.foreign`
  are of this form: the references, the calls that resolve a promise or return its task, those that return the
  value of a task, and the foreign calls.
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
* `includesOf_routeTableEntries_iff`, `includesOf_routeTableEntries_beside_iff`: what these contracts ask of a
  runtime, for the answers of the foreign calls and for each interleaving with other threads.
* `includesOf_routeTableEntries_own`: a runtime that meets the other contracts meets those of the foreign calls and
  those beside other threads at the answers and the interleavings that it can have (`ownRuns`). So a claim for all
  `gives` asks nothing of the runtime about them.
* `ExternsReady gives need program base inputs`: what a module with calls of the tables gives to its claim:
  the contracts, `TablesDefined`, and no declaration with the name of an operation (`declaresTable`).
  Then the function map of the module has no operation
  (`contractModuleTableFunctionsNatInt_tableNames`).

All results hold for every program, world and ghost of the route.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Tactic.Header
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp CallFamily ForeignAnswers)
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

/-- **A table with calls at which other threads act**, from what the calling thread does alone (`refines`). The
contracts are those of `entry`, beside other threads where these act. A contract has a part for the step, and each of
its calls refines this step. An operation at which other threads act needs the switches of a tie that survives their
changes (`survives`). -/
def RouteTable.beside {kind : CallFamily} (has : RouteConfig → kind.Op → Bool)
    (readsStrings : kind.Op → Bool)
    (entry : Source.Model.ForeignAnswers → kind.Op → Contract.Entry) (Defined : CheckedProgram → Prop)
    (defines : ∀ {unit : CheckedProgram}, (unit.input.definitions.map Prod.fst).Nodup → Defined unit →
      ∀ gives (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions → fundef = (entry gives op).fundef)
    (reads : ∀ {gives op vs u v r}, kind.OwnStep gives op vs u v r → ∀ x, v.read x = u.read x)
    (survives : ∀ {need op}, has need op = true → kind.concurrent op = true → need.survives = true)
    (refines :
      ∀ {gives : Source.Model.ForeignAnswers} {need : RouteConfig} {code : Name → Value} {strings : Prop}
        {ghost : MpzGhost} {base : BlockAllocation} (_framed : ghost.Framed) [_route : ghost.headed.Route base]
        {op : kind.Op} (_on : has need op = true) (_used : readsStrings op = true → strings)
        {ids : ProjectionHeaderClight.Identifiers} {vs u v r}, kind.OwnStep gives op vs u v r →
          ∃ part, (entry gives op).parts part ∧
            EachRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids
              ((entry gives op).within part ghost.headed) (presentBy (kind.dropped op) vs) u v r) :
    RouteTable kind where
  has := has
  readsStrings := readsStrings
  entries gives := kind.all.map (kind.besideEntry gives (entry gives))
  Defined := Defined
  refines := by
    intro gives need code strings ghost base framed _ unit _ _ nodup defined others used _ _ _ contracts _ _ _
      _ _ _ closed
    have on {op : kind.Op} {identifier : Clight.Ident} {fundef : Clight.Fundef}
        (symbol : LP64ClightContext.context.identifier (kind.symbol op) = some identifier)
        (member : (identifier, .function fundef) ∈ unit.input.definitions) : has need op = true :=
      Bool.of_not_eq_false fun off => others op off identifier fundef symbol member
    exact TableCallsRefineAt.beside (entry gives) reads (defines nodup defined gives) contracts
      (fun op _ _ symbol member _ _ _ _ step =>
        refines framed (on symbol member) (fun read => used op read _ _ symbol member) step)
      (fun _ _ _ symbol member acts => RouteTie.survives framed (survives (on symbol member) acts)) closed

/-- Thunk, reference and finished task allocation, and the reads and writes of references. Other threads act at the
reads and writes. -/
def RouteTable.refs : RouteTable (.fixed .refs) :=
  .beside RefCall.has (fun _ => false) (fun _ => Contract.RefCell.entry) RefCall.Externals
    (fun nodup defined _ => EndToEnd.tableDefines .refs RefCall.callee nodup defined)
    (fun {_ op _ _ _ _} step => Source.Model.RefOp.Step.reads (op := op) step)
    (fun {need op} on acts => by
      have on : (!Source.Model.RefOp.accesses op || need.survives) = true := on
      rwa [show Source.Model.RefOp.accesses op = true from acts] at on)
    fun {_ _ _ _ _ _} framed _ {op} on _ {_ _ _ _ _} step =>
      have := Contract.RefCell.entry_exact (op := op)
      ⟨_, rfl, (RefCall.refines (op := op) (RouteTie.keepsAllocationWith framed.headed true)
        (RouteTie.tableKeeps framed).increment (RouteTie.keepsReplacement framed.headed true)
        (RefCall.supports framed on) step).each⟩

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
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts _ _ _ _ _ _ closed
    have law := ForeignCalls.laws (need := need) (code := code) (strings := strings) (base := entry) framed
    refine CountedIP.callsRefineAt law.insert law.table.jump (fun _ _ => law.accepts _) nodup defined contracts
      (fun op identifier fundef named member _ _ _ held => ?_) closed
    have on := Bool.of_not_eq_false fun off => others op off identifier fundef named member
    refine fun {_ _} found {_} read => CountedIP.input (held.reads on).1 op ?_ found read
    cases op with
    | parse p => exact fun _ => ((held.reads on).2 (used (.parse p) rfl _ _ named member)).1
    | render => exact nofun

/-- A foreign call reads arguments of its declared types and allocates any answer of the result type. Other threads
act where it starts a task or returns a promise. -/
def RouteTable.foreign (op : Source.Model.ForeignOp) : RouteTable (.foreign op) :=
  .beside (fun need _ => ForeignCalls.supports need op.1) (fun _ => op.1.reads Source.Model.Shape.isText)
    (fun gives _ => Contract.foreignEntry gives op.1) (ForeignCalls.Externals op.1)
    (fun nodup defined _ =>
      EndToEnd.familyDefines (.foreign op) (fun _ => ForeignCalls.callee op.1) nodup fun _ => defined)
    (fun step => (Source.Model.ForeignCall.StepWith.frame step).1)
    (fun on acts => ForeignCalls.survives on acts)
    fun {_ _ _ _ _ _} framed _ {_} on used {_ _ _ _ _} step =>
      ForeignCalls.call (ForeignCalls.laws framed) (ForeignCalls.access framed on used) step

/-- String construction and UTF-8 conversion, with the switches of each operation. -/
def RouteTable.freshBytes : RouteTable (.fixed .freshBytes) where
  has := RouteTie.hasFreshBytes
  readsStrings (op : Source.Model.FreshBytesOp) := op == .encode
  entries _ := FreshBytes.entries
  Defined := FreshBytes.Externals
  refines := by
    intro _ need code strings _ entry framed _ _ _ _ nodup defined others used _ _ _ contracts
      projectionIds _ _ _ _ _ closed
    have law := ForeignCalls.laws (need := need) (code := code) (strings := strings) (base := entry) framed
    refine FreshBytes.callsRefineAt (law.insert.keepsAllocation law.table.jump) (fun _ _ => law.accepts _) contracts ?_ closed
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

section

variable {unit program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
  {ctx : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- Use the allocation rule at the caller's actual invariant. Every
present declaration must have the checked signature and runtime contract. -/
theorem RouteTable.allocationCalls (nodup : (unit.input.definitions.map Prod.fst).Nodup)
    (defined : AllocationCall.Externals unit)
    (contracts : ContractLayer.IncludesOf (Source.Model.FreshCall.all.map AllocationCall.entry)
      runtime ghost)
    (run : ∀ {op : Source.Model.FreshCall} {vs s t r}, op.Step vs s t r →
      EntryRefines good ids (AllocationCall.entry op) ghost (presentBy op.dropped vs) s t r)
    (closed : ∀ n vs s t r, R n vs s t r →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable Source.Model.FreshCall.table).call Source.Model.enter Source.Model.leave
        n vs s t r) :
    TableCallsRefineAt Source.Model.FreshCall.table good program runtime ids P primitives ctx caller R
      (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) AllocationCall.callee
    (fun op => (AllocationCall.entry op).spec.arguments) (fun op => by
      change Source.Model.FreshCall at op
      cases op <;> exact ⟨_, _, rfl⟩) ?_
    (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .allocations AllocationCall.callee nodup defined) closed ?_
  · rintro _ _ _ _ _ ⟨_, -, -, rfl, -⟩ _
    rfl
  intro op _ _ _ _ _ _ _ _ _ step typed
  exact ((run (op := op) step).externalCallRunAt contracts
    (List.mem_map_of_mem (Source.Model.FreshCall.mem_all op)) typed).fundefCallRunAt _ _

/-- The clear-array proof admits arbitrary caller invariants that
supply the read tie. Marking itself remains outside this route. -/
theorem RouteTable.propagationCalls {strings : Prop}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup)
    (defined : ArrayLinearCall.Externals unit)
    (contracts : ContractLayer.IncludesOf [Contract.ArrayMark.entry] runtime ghost)
    (absent : ∀ id fd,
      LP64ClightContext.context.identifier Source.Model.ArrayHeaderOp.linear.symbol = some id →
      (id, .function fd) ∉ unit.input.definitions)
    (reads : ∀ id fd,
      LP64ClightContext.context.identifier Source.Model.ArrayHeaderOp.propagate.symbol = some id →
      (id, .function fd) ∈ unit.input.definitions →
      ∀ {w s m}, good w s m → @ArrayCall.ReadTie .constant strings w s m)
    (closed : ∀ n vs s t r, R n vs s t r →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable Source.Model.ArrayHeaderOp.table).call Source.Model.enter Source.Model.leave
        n vs s t r) :
    TableCallsRefineAt Source.Model.ArrayHeaderOp.table good program runtime ids P primitives ctx caller R
      (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (T := Source.Model.ArrayHeaderOp.table) (q := primitives)
    ArrayLinearCall.callee ArrayLinearCall.parameters
    (fun op => by cases op <;> exact ⟨_, _, rfl⟩) ?_
    (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .arrayMarks ArrayLinearCall.callee nodup defined) closed ?_
  · intro op _ _ _ _ step _
    rw [(Source.Model.ArrayHeaderOp.Step.result (op := op) step).1]
  intro op identifier fundef named member _ _ _ _ _ step typed
  cases op with
  | propagate =>
    exact ((ArrayMarkCall.refinesAt (op := .propagate) (reads identifier fundef named member)
      step).externalCallRunAt contracts (.head _) typed).fundefCallRunAt _ _
  | linear => exact (absent identifier fundef named member).elim

end

/-- Calls that read one tagged argument and insert a fresh scalar array or string. -/
def RouteTable.allocations : RouteTable (.fixed .allocations) where
  has _ _ := true
  entries _ := Source.Model.FreshCall.all.map AllocationCall.entry
  Defined := AllocationCall.Externals
  refines := by
    intro _ _ _ _ _ _ framed _ _ _ _ nodup defined _ _ _ _ _ contracts _ _ primitives _ _ _
      closed
    exact RouteTable.allocationCalls nodup defined contracts
      (fun step => AllocationCall.refines framed step) closed

/-- The ordinary array route permits propagation on its clear layout.
Marking needs writable headers and is handled by the separate module rule. -/
def RouteTable.arrayMarks : RouteTable (.fixed .arrayMarks) where
  has need op := match (op : Source.Model.ArrayHeaderOp) with
    | .propagate => need.arrays
    | .linear => false
  entries _ := [Contract.ArrayMark.entry]
  Defined := ArrayLinearCall.Externals
  refines := by
    intro _ need _ strings _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ primitives _ _ _
      closed
    refine RouteTable.propagationCalls (strings := strings) nodup defined contracts
      (others Source.Model.ArrayHeaderOp.linear rfl) ?_ closed
    intro id fd named member w s m tie
    exact tie.2.reads (Bool.of_not_eq_false fun off =>
      others Source.Model.ArrayHeaderOp.propagate off id fd named member)

/-- Ownership tests use the existing count invariant. The checked array store
has an extra contract, so the ordinary runtime does not enable it. -/
def RouteTable.owners : RouteTable (.fixed .owners) where
  has _ op := match (op : Source.Model.OwnedOp) with
    | .exclusive => true
    | .setBang => false
  entries _ := [OwnerCall.entry]
  Defined := OwnedCall.Externals
  refines := by
    intro _ _ _ _ _ _ _ _ _ _ _ nodup defined others _ _ _ _ contracts _ _ primitives _ _ _ closed
    refine TableCallsRefineAt.of_runs (T := Source.Model.OwnedOp.table) (q := primitives)
      OwnedCall.callee OwnedCall.parameters
      (fun op => by cases op <;> exact ⟨_, _, rfl⟩)
      (fun op _ _ _ _ step => Source.Model.OwnedOp.Step.reads (op := op) step)
      (fun _ _ _ _ _ => id)
      (EndToEnd.tableDefines .owners OwnedCall.callee nodup defined) closed ?_
    intro op identifier fundef named member _ _ _ _ _ step typed
    cases op with
    | exclusive =>
      exact ((OwnerCall.refines (op := .exclusive) step).externalCallRunAt contracts
        (.head _) typed).fundefCallRunAt _ _
    | setBang => exact (others Source.Model.OwnedOp.setBang rfl identifier fundef named member).elim

/-- Resolving a promise and reading its task. Both read the blocks of the promise and of its task, which
the switch `tasks` has, and the task that `resolve` gives a value can be written there. The value and the
object around it are shared or released. Other threads act at both. -/
def RouteTable.promises : RouteTable (.fixed .promises) :=
  .beside PromiseCall.has (fun _ => false) (fun _ => Contract.PromiseCall.entry) PromiseCall.Externals
    (fun nodup defined _ => EndToEnd.tableDefines .promises PromiseCall.callee nodup defined)
    (fun {_ op _ _ _ _} step => Source.Model.PromiseOp.Step.reads (op := op) step) (fun on _ => on)
    fun {_ _ _ _ _ _} framed _ {op} on _ {_ _ _ _ _} step =>
      have := Contract.PromiseCall.entry_exact (op := op)
      ⟨_, rfl, (PromiseCall.refines (op := op) framed on step).each⟩

/-- The value of a task that the caller waits for. The calls read the blocks of tasks and release what they take over.
Other threads act at those that wait. -/
def RouteTable.waits : RouteTable (.fixed .waits) :=
  .beside WaitCall.has (fun _ => false) (fun _ => Contract.WaitCall.entry) WaitCall.Externals
    (fun nodup defined _ => EndToEnd.tableDefines .waits WaitCall.callee nodup defined)
    (fun {_ op _ _ _ _} step => Source.Model.WaitOp.Step.reads (op := op) step) (fun on _ => on)
    fun {_ _ _ _ _ _} framed _ {op} on _ {_ _ _ _ _} step =>
      have := Contract.WaitCall.entry_exact (op := op)
      ⟨_, rfl, (WaitCall.refines (op := op) framed on step).each⟩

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
  | .fixed .allocations => .allocations
  | .fixed .owners => .owners
  | .fixed .promises => .promises
  | .fixed .waits => .waits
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
the answers `gives`, and other threads make the changes of `gives.others`. -/
def routeTableEntries (gives : Source.Model.ForeignAnswers) : List Contract.Entry :=
  Contract.NatCall.family.entries ++ (Contract.NatDivExact.family.entries ++
    (Contract.IntDivExact.callEntries ++ (Contract.NatAbs.family.entries ++
      (Contract.arrayWriteEntries ++
        (Contract.objectUnboxEntries ++
          CallFamily.kinds.flatMap fun kind => (routeTable kind).entries gives)))))

/-- The contracts of the `Int` arithmetic are in `routeTableEntries`, with those of the exact quotients. -/
theorem intArith_mem_routeTableEntries {gives : Source.Model.ForeignAnswers}
    {contract : Contract.Entry} (found : contract ∈ Contract.IntArith.family.entries) :
    contract ∈ routeTableEntries gives :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (Contract.IntDivExact.callEntries_eq ▸ List.mem_append_left _ found)))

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
    | foreign op =>
      have external (gives : ForeignAnswers) :
          (CallFamily.besideEntry (.foreign op) gives (fun _ => Contract.foreignEntry gives op.1) ()).external =
            (Contract.foreignEntry .none op.1).external := CallFamily.besideEntry_external
      exact congrArg (· :: []) ((external gives).trans (external .none).symm)
  simp only [routeTableEntries, List.map_append, List.map_flatMap, same]

section Contracts

variable {gives other : ForeignAnswers} {runtime : Runtime.Interface} {ghost : MpzGhost}

/-- The contracts of a runtime table are among those of all tables. -/
theorem mem_routeTableEntries {kind : CallFamily} {contract : Contract.Entry}
    (found : contract ∈ (routeTable kind).entries gives) : contract ∈ routeTableEntries gives :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, found⟩))))))

/-- **The contracts of all tables at other answers**, when each runtime table has its contracts there. -/
theorem includesOf_routeTableEntries_of
    (includes : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost)
    (tables : ∀ kind : CallFamily, ContractLayer.IncludesOf ((routeTable kind).entries gives) runtime ghost →
      ContractLayer.IncludesOf ((routeTable kind).entries other) runtime ghost) :
    ContractLayer.IncludesOf (routeTableEntries other) runtime ghost := by
  refine ⟨fun {contract} member => ?_⟩
  by_cases runtimeTable : ∃ kind : CallFamily, contract ∈ (routeTable kind).entries other
  · obtain ⟨kind, found⟩ := runtimeTable
    exact (tables kind (includes.mono fun _ => mem_routeTableEntries)).call found
  · refine includes.call ?_
    simp only [routeTableEntries, List.mem_append, List.mem_flatMap] at member ⊢
    exact member.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right
      fun ⟨kind, _, found⟩ => absurd ⟨kind, found⟩ runtimeTable)))))

/-- The contracts of a runtime table are the same for all `gives`, or they are those of its operations beside other
threads (`RouteTable.beside`). Then those for the calling thread alone, and its steps, depend on the answers of `gives`
only. -/
private theorem entries_cases (kind : CallFamily) :
    (∀ gives other, (routeTable kind).entries gives = (routeTable kind).entries other) ∨
      ∃ entry : ForeignAnswers → kind.Op → Contract.Entry,
        (∀ gives other, gives.has = other.has → entry gives = entry other ∧ kind.OwnStep gives = kind.OwnStep other) ∧
          (∀ gives op, (entry gives op).spec.name = kind.symbol op) ∧
            ∀ gives, (routeTable kind).entries gives = kind.all.map (kind.besideEntry gives (entry gives)) := by
  rcases kind with kind | op
  · cases kind
    case refs =>
      exact .inr ⟨fun _ => Contract.RefCell.entry, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
    case promises =>
      exact .inr ⟨fun _ => Contract.PromiseCall.entry, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
    case waits =>
      exact .inr ⟨fun _ => Contract.WaitCall.entry, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
    all_goals exact .inl fun _ _ => rfl
  · refine .inr ⟨fun gives _ => Contract.foreignEntry gives op.1, ?_, fun _ _ => rfl, fun _ => rfl⟩
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    exact ⟨rfl, rfl⟩

/-- **The contracts of all tables at other interleavings**, with the same answers. Those of the operations at which no
other thread acts are the same. For the others the premise is about one contract. -/
private theorem includesOf_routeTableEntries_same (same : gives.has = other.has)
    (includes : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost)
    (step : ∀ (kind : CallFamily) (op : kind.Op) (e : Contract.Entry), e.spec.name = kind.symbol op →
      (∀ third : ForeignAnswers, third.has = other.has → ∀ {runtime},
        ContractLayer.IncludesOf (routeTableEntries third) runtime ghost →
          ContractLayer.IncludesOf [e.beside (kind.dropped op) (kind.OwnStep other op) (third.others (kind.symbol op))]
            runtime ghost) →
        ContractLayer.IncludesOf [e.beside (kind.dropped op) (kind.OwnStep other op) (other.others (kind.symbol op))]
          runtime ghost) :
    ContractLayer.IncludesOf (routeTableEntries other) runtime ghost :=
  includesOf_routeTableEntries_of includes fun kind table => by
    rcases entries_cases kind with fixed | ⟨entry, answers, named, eq⟩
    · rwa [fixed _ gives]
    rw [eq, Contract.includesOf_map_iff] at table ⊢
    intro op inside
    cases acts : kind.concurrent op with
    | false =>
      have table := table op inside
      rw [CallFamily.besideEntry_of_own acts, (answers gives other same).1] at table
      rwa [CallFamily.besideEntry_of_own acts]
    | true =>
      rw [CallFamily.besideEntry_of_concurrent acts]
      refine step kind op _ (named other op) fun third has {_} all => ?_
      have table := all.mono fun _ => mem_routeTableEntries (kind := kind)
      rw [eq, Contract.includesOf_map_iff] at table
      have table := table op inside
      rwa [CallFamily.besideEntry_of_concurrent acts, (answers third other has).1, (answers third other has).2] at table

/-- **With fewer interleavings the contracts ask for less**, at the same answers. -/
theorem includesOf_routeTableEntries_mono
    (includes : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost) (same : gives.has = other.has)
    (sub : ∀ symbol x, other.others symbol x → gives.others symbol x) :
    ContractLayer.IncludesOf (routeTableEntries other) runtime ghost :=
  includesOf_routeTableEntries_same same includes fun _ _ _ _ of =>
    Contract.includesOf_beside_mono (of gives same includes) (sub _)

/-- **The contracts of the tables ask for those of the calls at which no other thread acts, and for each interleaving on
its own.** -/
theorem includesOf_routeTableEntries_beside_iff :
    ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost ↔
      ContractLayer.IncludesOf (routeTableEntries gives.apart) runtime ghost ∧
        ∀ symbol x, gives.others symbol x → ContractLayer.IncludesOf (routeTableEntries
          { gives with others := fun s y => s = symbol ∧ y = x }) runtime ghost := by
  refine ⟨fun includes => ⟨includesOf_routeTableEntries_mono includes rfl fun _ _ => False.elim,
    fun _ _ given => includesOf_routeTableEntries_mono includes rfl ?_⟩,
    fun ⟨apart, each⟩ => includesOf_routeTableEntries_same (gives := gives.apart) rfl apart fun kind op _ _ of =>
      Contract.includesOf_beside_iff.mpr fun x given => Contract.includesOf_beside_mono
        (of { gives with others := fun s y => s = kind.symbol op ∧ y = x } rfl (each _ x given))
          fun _ same => ⟨rfl, same⟩⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact given

/-- **From the calling thread alone to all interleavings.** Let the runtime `alone` meet the contracts where the
calling thread is alone. Then `runtime` meets those beside other threads, when it has the calls at which no other thread
acts, and allows the changes of `gives.others` around the other calls of `alone` (`Contract.Interleaves`). -/
theorem includesOf_routeTableEntries_beside {alone : Runtime.Interface}
    (includes : ContractLayer.IncludesOf (routeTableEntries gives.alone) alone ghost)
    (apart : ContractLayer.IncludesOf (routeTableEntries gives.apart) runtime ghost)
    (allowed : ∀ (kind : CallFamily) (op : kind.Op) x, gives.others (kind.symbol op) x →
      Contract.Interleaves alone runtime ghost (kind.symbol op) (kind.dropped op) x) :
    ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost :=
  includesOf_routeTableEntries_same (gives := gives.apart) rfl apart fun kind op _ named of =>
    Contract.includesOf_beside (of gives.alone rfl includes) fun x given => named ▸ allowed kind op x given

/-- **The premise of a claim holds for all interleavings at the runtime beside other threads** (`Interface.beside`):
its calls are those of `runtime`, each with any changes before and after it that keep the rules of
`Contract.Moves`. -/
theorem includesOf_routeTableEntries_all
    (includes : ContractLayer.IncludesOf (routeTableEntries gives.alone) runtime ghost) :
    ContractLayer.IncludesOf (routeTableEntries gives) (runtime.beside ghost) ghost :=
  includesOf_routeTableEntries_beside includes (Contract.includesOf_interface_beside
    (includesOf_routeTableEntries_mono includes rfl fun _ _ => False.elim)) fun _ _ _ _ =>
      Contract.interleaves_beside runtime ghost _ _ _

/-- The contract of a foreign call at which no other thread acts. -/
private theorem includesOf_foreign_own {op : Source.Model.ForeignOp} (own : op.1.concurrent = false) :
    ContractLayer.IncludesOf ((routeTable (.foreign op)).entries gives) runtime ghost ↔
      ContractLayer.IncludesOf [Contract.foreignEntry gives op.1] runtime ghost :=
  iff_of_eq (congrArg (ContractLayer.IncludesOf [·] runtime ghost) (CallFamily.besideEntry_of_own
    (kind := .foreign op) (entry := fun _ => Contract.foreignEntry gives op.1) (op := ()) own))

/-- The contract of a foreign call at which other threads act. -/
private theorem includesOf_foreign_concurrent {op : Source.Model.ForeignOp} (acts : op.1.concurrent = true) :
    ContractLayer.IncludesOf ((routeTable (.foreign op)).entries gives) runtime ghost ↔
      ContractLayer.IncludesOf [(Contract.foreignEntry gives op.1).beside op.1.dropped (op.1.Step gives)
        (gives.others op.1.symbol)] runtime ghost :=
  iff_of_eq (congrArg (ContractLayer.IncludesOf [·] runtime ghost) (CallFamily.besideEntry_of_concurrent
    (kind := .foreign op) (entry := fun _ => Contract.foreignEntry gives op.1) (op := ()) acts))

/-- **A runtime that can give the answers of `gives` meets the contracts where the calling thread is alone**, when it
has those of the other tables: from every memory where the model has a call with the inputs and the answer
(`Contract.Called`), the C function has some call that returns the answer. At `ForeignAnswers.none` the model has no
foreign call, so the first premise is about the other tables. -/
theorem includesOf_routeTableEntries_alone (fixed : ContractLayer.IncludesOf (routeTableEntries .none) runtime ghost)
    (can : ∀ c ∈ Source.Model.foreignCalls, ∀ inputs x, gives.has c inputs x →
      Contract.CanGive runtime ghost c inputs x) :
    ContractLayer.IncludesOf (routeTableEntries gives.alone) runtime ghost :=
  includesOf_routeTableEntries_of fixed fun kind table => by
    rcases kind with kind | op
    · cases kind <;> exact table
    have one : ContractLayer.IncludesOf [Contract.foreignEntry gives op.1] runtime ghost :=
      Contract.includesOf_foreign (cs := [op.1]) fun c inside => List.mem_singleton.mp inside ▸ can _ op.2
    cases acts : op.1.concurrent with
    | false => exact (includesOf_foreign_own acts).mpr one
    | true => exact (includesOf_foreign_concurrent acts).mpr (Contract.includesOf_beside_alone one)

/-- **What the contracts of the calls at which no other thread acts ask for, in terms of the runtime alone**, at a ghost
with the frame law: the contracts of the other tables, and each answer of `gives` at the foreign calls among them. What
those of the other calls ask for is in `includesOf_routeTableEntries_beside_iff`. -/
theorem includesOf_routeTableEntries_iff (framed : ghost.Framed) :
    ContractLayer.IncludesOf (routeTableEntries gives.apart) runtime ghost ↔
      ContractLayer.IncludesOf (routeTableEntries ForeignAnswers.none.apart) runtime ghost ∧
        ∀ c ∈ Source.Model.foreignCalls, c.concurrent = false → ∀ inputs x, gives.has c inputs x →
          Contract.CanGive runtime ghost c inputs x := by
  have own {gives : ForeignAnswers} {op : Source.Model.ForeignOp} (own : op.1.concurrent = false) :
      ContractLayer.IncludesOf ((routeTable (.foreign op)).entries gives.apart) runtime ghost ↔
        ∀ inputs x, gives.has op.1 inputs x → Contract.CanGive runtime ghost op.1 inputs x :=
    (includesOf_foreign_own own).trans ((Contract.includesOf_foreign_iff (cs := [op.1]) framed).trans
      ⟨fun all => all _ (.head _), fun all c inside => List.mem_singleton.mp inside ▸ all⟩)
  have still {gives : ForeignAnswers} {op : Source.Model.ForeignOp} (acts : op.1.concurrent = true) :
      ContractLayer.IncludesOf ((routeTable (.foreign op)).entries gives.apart) runtime ghost :=
    (includesOf_foreign_concurrent acts).mpr (Contract.includesOf_beside_iff.mpr fun _ => False.elim)
  refine ⟨fun includes => ⟨includesOf_routeTableEntries_of includes fun kind table => ?_, fun c inside alone =>
    (own (op := ⟨c, inside⟩) alone).mp (includes.mono fun _ => mem_routeTableEntries)⟩,
    fun ⟨fixed, can⟩ => includesOf_routeTableEntries_of fixed fun kind table => ?_⟩
  all_goals
    rcases kind with kind | op
    · cases kind <;> exact table
    cases acts : op.1.concurrent with
    | true => exact still acts
    | false => exact (own acts).mpr (by first | exact fun _ _ => False.elim | exact can _ op.2 acts)

/-- **The largest choice for a runtime**: the answers that its functions can give (`Contract.CanGive`) at the foreign
calls at which no other thread acts, and all answers at the others. There the interleavings say what the runtime can do:
those for which it meets the contract. From each memory that represents the first heap of such an interleaving, it has a
call that follows it (`Contract.BesideParts`). -/
def ownRuns (runtime : Runtime.Interface) (ghost : MpzGhost) : ForeignAnswers :=
  let has c inputs x := c.concurrent = false → Contract.CanGive runtime ghost c inputs x
  { has
    others := fun symbol x => ContractLayer.IncludesOf (routeTableEntries
      { has, others := fun s y => s = symbol ∧ y = x }) runtime ghost }

/-- **Every runtime meets the whole premise at `ownRuns`**, when it has the contracts of the other tables at the calls
at which no other thread acts. So a claim that holds for all `gives` asks nothing of the runtime about the foreign calls
or about other threads. No choice of interleavings is larger (`includesOf_routeTableEntries_beside_iff`). -/
theorem includesOf_routeTableEntries_own
    (fixed : ContractLayer.IncludesOf (routeTableEntries ForeignAnswers.none.apart) runtime ghost) :
    ContractLayer.IncludesOf (routeTableEntries (ownRuns runtime ghost)) runtime ghost := by
  refine includesOf_routeTableEntries_beside_iff.mpr ⟨?_, fun _ _ => id⟩
  refine includesOf_routeTableEntries_of fixed fun kind table => ?_
  rcases kind with kind | op
  · cases kind <;> exact table
  cases acts : op.1.concurrent with
  | true => exact (includesOf_foreign_concurrent acts).mpr (Contract.includesOf_beside_iff.mpr fun _ => False.elim)
  | false =>
    exact (includesOf_foreign_own acts).mpr (Contract.includesOf_foreign (cs := [op.1]) fun c inside inputs x given =>
      given (List.mem_singleton.mp inside ▸ acts))

end Contracts

/-- Facts available for a runtime family declared by a checked unit.
The caller may keep an extra invariant while using the same declarations,
guards and runtime contracts as the ordinary dispatcher. -/
structure RouteTable.Available (kind : CallFamily) (need : RouteConfig)
    (program unit : CheckedProgram) (runtime : Runtime.Interface) (ghost : MpzGhost)
    (gives : ForeignAnswers) (strings : Prop := RouteStrings program) : Prop where
  contains : program.input.Contains unit.input
  nodup : (unit.input.definitions.map Prod.fst).Nodup
  defined : (routeTable kind).Defined unit
  enabled : ∀ op (id : Clight.Ident) (fd : Clight.Fundef),
    LP64ClightContext.context.identifier (kind.symbol op) = some id →
    (id, .function fd) ∈ unit.input.definitions → (routeTable kind).has need op = true
  used : ∀ op, (routeTable kind).readsStrings op = true → ∀ id fd,
    LP64ClightContext.context.identifier (kind.symbol op) = some id →
    (id, .function fd) ∈ unit.input.definitions → strings
  scalar : IsScalarRuntimeLayer.Includes runtime
  layer : ContractLayer.Includes runtime ghost
  contracts : ContractLayer.IncludesOf ((routeTable kind).entries gives) runtime ghost

/-- Each checked family refines all closed calls at the same heap invariant. -/
def RouteTable.CallsAt (kind : CallFamily) (need : RouteConfig) (program : CheckedProgram)
    (runtime : Runtime.Interface) (ghost : MpzGhost) (gives : ForeignAnswers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (strings : Prop := RouteStrings program) : Prop :=
  ∀ {unit : CheckedProgram}, Available kind need program unit runtime ghost gives strings →
    ∀ {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
      {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
      {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)},
      (∀ name args s t r, R name args s t r →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (kind.table gives)).call Source.Model.enter Source.Model.leave
          name args s t r) →
      TableCallsRefineAt (kind.table gives) (WithCounts 0 good) program runtime projectionIds P
        primitives directContext caller R (definitions := unit.input.definitions)

/-- Dispatch the checked declarations once, independently of which extra
heap facts the caller preserves through the table operations. -/
theorem TableKeeps.allTables {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    [route : ghost.Route entry] (laws : TableKeeps ghost entry good)
    {program : CheckedProgram} {excluded : List Name} {directContext : Direct.Context}
    {runtime : Runtime.Interface}
    {strings : Prop} (holds : RouteStrings program → strings)
    (arrays : RouteTie.ArrayRules need strings good)
    (each : ∀ kind, RouteTable.CallsAt kind need program runtime ghost gives good strings)
    (unitDefined : TablesUnit need program directContext.functionInfo excluded)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (arrayContracts : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (tableContracts : ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost)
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
      (WithCounts 0 good) program
      runtime projectionIds P primitives directContext caller R excluded := by
  obtain ⟨unit, contains, defined, own⟩ := unitDefined
  have undefined : ∀ {symbol : String}, symbol ∈ need.missing excluded →
      ∀ {identifier : Clight.Ident} {fundef : Clight.Fundef},
        LP64ClightContext.context.identifier symbol = some identifier →
          (identifier, .function fundef) ∉ unit.input.definitions :=
    fun listed _ _ named => not_mem_of_definesAny defined.missing listed named
  exact .of_alone (fun _ call listed => own rfl call listed) within closed
    (fun R closed => arrays.calls arrayContracts
      (fun _ => tableContracts.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))))
      defined.arrays (fun _ other _ _ => undefined (RouteNeeds.mem_missing_array other))
      (fun reads => holds (.within contains (.inl reads))) closed)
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
        have available : RouteTable.Available kind need program unit runtime ghost gives strings := {
          contains := contains
          nodup := defined.nodup
          defined := passed
          enabled := fun _ _ _ named member => Bool.of_not_eq_false fun other =>
            undefined (RouteNeeds.mem_missing active other) named member
          used := fun op read identifier fundef named member =>
            holds (.within contains (.inr ⟨kind, op, read, identifier, fundef, named, member⟩))
          scalar := isScalar
          layer := layer
          contracts := tableContracts.mono fun _ => mem_routeTableEntries }
        exact each kind available closed call op named symbol outside stuck checked.1 member)

/-- The ordinary route discharges every available family at its own tie. -/
theorem RouteTie.callsAt {gives : ForeignAnswers} {need : RouteConfig}
    {code : Name → Value} {ghost : MpzGhost} {entry : BlockAllocation}
    {program : CheckedProgram} {runtime : Runtime.Interface} {strings : Prop}
    (framed : ghost.Framed) [ghost.headed.Route entry] (kind : CallFamily) :
    RouteTable.CallsAt kind need program runtime ghost.headed gives
      (RouteTie need code strings ghost.headed entry) strings := by
  intro unit avail ids P primitives ctx caller R closed
  exact (routeTable kind).refines framed avail.contains avail.nodup avail.defined
    (fun op off id fd named member => Bool.false_ne_true
      (off.symm.trans (avail.enabled op id fd named member)))
    avail.used avail.scalar avail.layer avail.contracts closed

/-- Keep string bytes under any condition that includes all string-reading calls.
A later observer may require them even when this module never reads a string. -/
theorem RouteTie.tablesRefineAtFor {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {code : Name → Value} {ghost : MpzGhost}
    {entry : BlockAllocation} (framed : ghost.Framed) [route : ghost.headed.Route entry]
    {program : CheckedProgram} {excluded : List Name} {directContext : Direct.Context}
    {strings : Prop} (holds : RouteStrings program → strings)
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
      (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program
      runtime projectionIds P primitives directContext caller R excluded := by
  exact (RouteTie.tableKeeps framed).allTables holds (RouteTie.arrayRules framed)
    (RouteTie.callsAt framed) unitDefined isScalar layer arrayContracts tableContracts within closed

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
      runtime projectionIds P primitives directContext caller R excluded :=
  RouteTie.tablesRefineAtFor framed id unitDefined isScalar layer arrayContracts tableContracts
    within closed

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

/-- A table name cannot alias an extern. The table disjointness proof already
excludes every name in the extern registry, including its aliases. -/
private theorem tableNames_outside {name : Name}
    (listed : name ∈ CertiLean.Runtime.Primitives.tableNames) :
    Source.canonical name ∉ Source.externNames := by
  have outside : name ∉ Source.externNames := fun h =>
    CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed (List.mem_append_left _ h)
  rwa [Source.canonical_of_not_mem outside]

/-- Rule out a registry lookup by the name of its result. This lets all
tables share the disjointness proof instead of computing every lookup. -/
private theorem tableNames_absent {name : Name} {α : Type} {found : Option α}
    (outside : Source.canonical name ∉ Source.externNames)
    (mem : ∀ a, found = some a → Source.canonical name ∈ Source.externNames) :
    found.isNone = true := by
  cases found with
  | none => rfl
  | some a => exact (outside (mem a rfl)).elim

/-- A runtime table cannot supply a comparison, a numeric conversion or `Int.ofNat`. -/
private theorem tableNames_sources :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      ((Contract.NatComparison.ofSource? name).isNone &&
        (Contract.OfNat.ofSource? name).isNone && (Contract.OfNat.intOfSource? name).isNone &&
        (Contract.OfNat.ofIntSource? name).isNone &&
        (Contract.OfBitVec.ofBitVecSource? name).isNone) = true ∧
      Source.canonical name ≠ ``Int.ofNat := by
  intro name listed
  have outside := tableNames_outside listed
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨tableNames_absent outside ?_, tableNames_absent outside ?_⟩,
    tableNames_absent outside ?_⟩, tableNames_absent outside ?_⟩,
    tableNames_absent outside ?_⟩, ?_⟩
  · intro c h
    rw [← Contract.NatComparison.source_of_ofSource? h]
    cases c <;> mem_by_index
  · exact fun _ h => (Source.Model.ofNatNames_facts _ (Source.ScalarKind.ofNatName_mem
      (Contract.OfNat.ofNatName_of_ofSource? h))).1
  · exact fun _ h => (Source.Model.ofNatNames_facts _ (Source.ScalarKind.ofNatName_mem
      (Contract.OfNat.ofNatName_true_of_intOfSource? h))).1
  · exact fun _ h => (Source.Model.ofIntNames_facts _ (Source.ScalarKind.ofIntName_mem
      (Contract.OfNat.ofIntName_of_ofIntSource? h))).1
  · exact fun _ h => (Source.Model.ofBitVecNames_facts _ (Source.ScalarKind.ofBitVecName_mem
      (Contract.OfBitVec.ofBitVecName_of_ofBitVecSource? h))).1
  · exact fun eq => outside (eq.symm ▸ (show ``Int.ofNat ∈ Source.externNames by mem_by_index))

/-- No operation of a table is the source of a kind of the Nat arithmetic. -/
private theorem tableNames_natKind (kind : NatArithClight.Kind) :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      Source.canonical name ≠ (NatArithRun.kindOp kind).source := by
  intro name listed equal
  apply tableNames_outside listed
  rw [equal]
  cases kind <;> mem_by_index

/-- No operation of a table is the source of a kind of the `Int` arithmetic. -/
private theorem tableNames_intKind (kind : IntArithClight.Kind) :
    ∀ name ∈ CertiLean.Runtime.Primitives.tableNames,
      Source.canonical name ≠ (IntArithRun.intOp kind).name := by
  intro name listed equal
  apply tableNames_outside listed
  rw [equal]
  exact (Source.Model.IntOp.facts _).1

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

/-- The contracts that the runs of the tables of standard externs use besides those of `routeTableEntries`: the
registry, and the calls of arrays, strings and thunks. -/
def tableRunEntries : List Contract.Entry :=
  Contract.registry ++ Tactic.Certify.ArrayCall.arrayEntries

/-- **What a module with calls of the tables of standard externs gives to its claim** over the base
runtimes `base`: they have the contracts of the tables at every ghost (`contracts`), where the foreign
calls have the answers `gives`, and those that the runs of the tables use besides (`arrays`), the definitions
of the program at the C names of the operations are the ones that the contracts describe
(`defined`), and no input of `inputs` declares the name of an operation (`outside`). -/
structure ExternsReady (gives : Source.Model.ForeignAnswers) (need : RouteConfig)
    (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (inputs : List EndToEnd.Closing.Input)
    (excluded : List Lean.Name := []) : Prop where
  contracts : ∀ ghost, ContractLayer.IncludesOf (routeTableEntries gives) (base ghost) ghost
  arrays : ∀ ghost, ContractLayer.IncludesOf tableRunEntries (base ghost) ghost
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
  arrays : ∀ ghost, ContractLayer.IncludesOf tableRunEntries (base ghost) ghost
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
  ⟨ready.contracts, ready.arrays, ready.defined.unit _, ready.outside⟩

end CertiLean.CompCert.V318.Concrete.Runtime
