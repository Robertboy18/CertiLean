/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.ArrayCall
public import CertiLean.Tactic.Certify.ReadyReleases
public import CertiLean.Tactic.Certify.String.NewCall

/-!
# The calls of the `Array` table at the tie of a counted body

The tie of a counted body (`RouteTie`) has the laws of arrays (`ArrayLaws`) at the switches of the
decrements, of the tables and of the writes. So the calls that write or make an array refine there:
on arrays with any number of references, whose elements are any objects. The reads of arrays,
strings and thunks and the calls that make a string refine at the switch of the tables alone. So
every operation of the table refines at the tie.

* `RouteTie.exclusiveHeader`: every array with one reference has at its block the header that a
  release reads.
* `RouteTie.arrayLaws`: **the tie has the laws of arrays.**
* `RouteTie.releasesObjects`: the runtime releases every object of the heap at the tie.
* `RouteTie.stringLaws`: the tie has the laws of strings.
* `RouteNeeds.hasArrayCall need op`: whether the operation `op` refines at the switches `need`. The
  operations that write or make an array need all three switches, every other one only `arrays`.
* `RouteTie.arrayCallee_callRunAt`: **the call step of every operation of the table**, for every
  step of `ArrayOp.CountedStep`.
* `RouteTie.arrayCallsRefineAt`: **the calls of the table refine at the tie**
  (`TableCallsRefineAt` at `ArrayOp.countedTable`), in every program whose operations of the table
  have their switches.

All results hold for every program, world, memory, framed ghost and code map.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteTie

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined arrayEntries callee calleeParameters
  callee_typed readOp stringOp)
open Lean.Compiler.LCNF (Decl)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- With `drops` the block of an array with a single-threaded count has the header that a release
reads. -/
theorem exclusiveHeader (tied : RouteTie need code strings ghost entry allocation state memory)
    (drops : need.drops = true) {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {size capacity count : Nat} {elements : List SourceValue}
    (lookup : state.heap address = some object)
    (payload : object.payload = .array size capacity elements)
    (single : object.header.references = .singleThreaded count) :
    SpecialHeader .array memory (allocation.embedding address) := by
  have held := (tied.released drops).2 address object lookup ⟨count, by rw [single]; rfl⟩
  rw [payload] at held
  exact held.1

/-- **The tie of a counted body has the laws of arrays**, when it has the parts of the decrements
that may be final (`drops`), of the tables of arrays (`arrays`) and of the writes (`writes`). -/
theorem arrayLaws (framed : ghost.Framed) (drops : need.drops = true) (arrays : need.arrays = true)
    (writes : need.writes = true) :
    ArrayLaws
      (fun allocation object memory block =>
        Fresh need code strings ghost allocation object memory block (containers := true))
      (RouteTie need code strings ghost entry) where
  keeps := (keepsReplacement framed true).keepsWrite
  block := fun held lookup payload length => by
    obtain ⟨values, ⟨fields, sized, slots, -, -⟩, related⟩ :=
      (held.2.reads arrays).1 _ _ _ _ _ lookup payload
    exact ⟨values, fields, slots, .of_getElem (length.trans sized.symm) related⟩
  writable := fun held lookup payload counted =>
    held.2.arrayWrites writes _ _ lookup (fun _ => counted) _ _ _ payload
  one := fun held lookup _ one => (held.1.countAt_one_iff lookup).mpr one
  written := fun held lookup payload one tag written related => by
    have kept := written.stores.kept
    exact .singleThreadedArray rfl one tag
      (kept.specialHeader.mpr (held.2.exclusiveHeader drops lookup payload one))
      (related.length_eq ▸ written.fields) written.slots
      (kept.writable (held.2.arrayWrites writes _ _ lookup (fun _ => by rw [one]; exact nofun)
        _ _ _ payload)) related
  increment := by
    intro ids
    exact (step (projectionIds := ids) framed).increment (ids := ids)
  decrement := by
    intro ids
    exact (step (projectionIds := ids) framed).decrement (ids := ids)
  release := by
    intro ids
    exact (step (projectionIds := ids) framed).release (ids := ids)
  allocation := keepsAllocationWith framed true
  freeable := fun tied lookup payload one => by
    obtain ⟨freed, _, freeing, -⟩ :=
      (tied.exclusiveHeader drops lookup payload one).mallocFree
    exact ⟨freed, freeing⟩
  new := fun created slots related => by
    obtain ⟨_, _, frontier, allocated, kept⟩ := created.kept
    have header := SpecialHeader.arrayAllocation created.fields.2.2.2.2 allocated
    rw [frontier] at header
    exact .singleThreadedArray rfl rfl rfl (kept.specialHeader.mpr header) created.fields slots
      created.writable related

/-- **At the tie with `drops` the runtime releases every object of the heap**, of any kind, beside
the counts. -/
theorem releasesObjects (framed : ghost.Framed) (drops : need.drops = true) :
    ReleasesObjects (WithCounts 0 (RouteTie need code strings ghost.headed entry)) :=
  .of_released
    (by intro ids; exact (step (projectionIds := ids) framed.headed).decrement (ids := ids))
    (by intro ids; exact (step (projectionIds := ids) framed.headed).release (ids := ids))
    (fun tied => tied.releasedTie drops) fun tied => tied.mpzHeaders

/-- **The tie of a counted body has the laws of strings**, when it has the part of the tables
(`arrays`) and its condition on the strings holds. They are at the reading of static data
(`ObjectReading.constant`), as the read tie of `RouteTie` is. -/
theorem stringLaws (framed : ghost.Framed) (arrays : need.arrays = true) (used : strings) :
    @StringLaws .constant (Fresh need code strings ghost)
      (RouteTie need code strings ghost entry) :=
  @StringLaws.mk .constant _ _ (fun tied => ((tied.reads arrays).2 used).1)
    (keepsAllocation framed) Fresh.string

/-- An operation of the reads writes no array. -/
theorem copyRule?_of_readOp {op : ArrayOp} (read : readOp op = true) : op.copyRule? = none := by
  cases op <;> first | rfl | exact nomatch read

/-- An operation that neither writes nor makes an array reads, or it makes a string. -/
theorem readOp_or_makesString {op : ArrayOp} (other : op.givesArray = false) :
    readOp op = true ∨ op.makesString = true := by
  cases op <;> first | exact .inl rfl | exact .inr rfl | exact absurd other (by decide)

/-- **The operations of the `Array` table whose calls refine at the tie of a counted body** with the
switches `need`. At `arrays` these are the reads of arrays, strings and thunks and the operations
that make a string. The operations that write an array or make one (`ArrayOp.givesArray`) need
`drops` and `writes` too. With all three switches it is every operation of the table
(`hasArrayCall_eq_true`). -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.hasArrayCall (need : RouteNeeds)
    (op : ArrayOp) : Bool :=
  need.arrays && (!op.givesArray || need.drops && need.writes)

/-- With the three switches the calls of every operation of the table refine. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteNeeds.hasArrayCall_eq_true
    (drops : need.drops = true) (arrays : need.arrays = true) (writes : need.writes = true)
    (op : ArrayOp) : need.hasArrayCall op = true := by
  simp [RouteNeeds.hasArrayCall, drops, arrays, writes]

/-- The array dispatcher only needs the ordinary array and string laws
and their consequences for reads, increments and releases. This interface
allows stronger caller invariants to accompany every array operation. -/
structure ArrayRules (need : RouteConfig) (strings : Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  arrays : need.drops = true → need.arrays = true → need.writes = true →
    ∃ fresh, ArrayLaws fresh good
  releases : need.drops = true → ReleasesObjects (WithCounts 0 good)
  increment : KeepsIncrementZero good
  reads : need.arrays = true → ∀ {w s m}, good w s m → @ReadTie .constant strings w s m
  strings : need.arrays = true → strings → ∃ fresh, @StringLaws .constant fresh good

/-- The ordinary counted invariant gives all array operations. -/
theorem arrayRules (framed : ghost.Framed) :
    ArrayRules need strings (RouteTie need code strings ghost.headed entry) where
  arrays := fun drops arrays writes => ⟨_, arrayLaws framed.headed drops arrays writes⟩
  releases := releasesObjects framed
  increment := by
    intro ids
    exact (step (projectionIds := ids) framed.headed).increment (ids := ids)
  reads := fun on _ _ _ h => h.reads on
  strings := fun arrays used => ⟨_, stringLaws framed.headed arrays used⟩

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **The call step of every operation of the `Array` table at the tie of a counted body.** At every
runtime with the contracts of the table and, at the switch `writes`, those of the writes on arrays
with any number of references (`Contract.arrayWriteEntries`), every step of `ArrayOp.CountedStep` of
an operation that has its switches (`need.hasArrayCall`) has a `FundefCallRunAt` of its C function
on the arguments that the C call passes. The strings are asked for at an operation on strings
(`used`). -/
theorem ArrayRules.runCallee (laws : ArrayRules need strings good) {program : CheckedProgram}
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers} {numbers : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime numbers)
    (writes : need.writes = true →
      ContractLayer.IncludesOf Contract.arrayWriteEntries runtime numbers)
    {op : ArrayOp} (has : need.hasArrayCall op = true) (used : stringOp op = true → strings)
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List SourceValue}
    {later : CertiLean.Runtime.State} {result : SourceValue}
    (step : op.CountedStep arguments state later result) (typed : resultTyped result) :
    FundefCallRunAt (WithCounts 0 good) program runtime
      ids (callee op) (calleeParameters op) resultTyped (presentBy op.dropped arguments) state later
      result := by
  obtain ⟨arrays, switches⟩ := Bool.and_eq_true_iff.mp has
  by_cases array : op.givesArray = true
  · obtain ⟨drops, written⟩ : need.drops = true ∧ need.writes = true := by
      simpa [array] using switches
    obtain ⟨_, arrayLaws⟩ := laws.arrays drops arrays written
    rcases Bool.or_eq_true_iff.mp array with writing | making
    · exact arrayLaws.callee_callRunAt (laws.releases drops) (writes written) writing step typed
    · exact arrayLaws.newCallee_callRunAt includes making
        (step.step (ArrayOp.copyRule?_of_makesArray making)) typed
  · rcases readOp_or_makesString (Bool.eq_false_iff.mpr array) with read | making
    · have reads := ReadTie.readCallee_callRunAt (reading := .constant) (program := program)
        (projectionIds := ids)
        (other := good) (strings := strings)
        laws.increment
        includes op read used (step.step (copyRule?_of_readOp read)) typed
      have same : (fun allocation state memory =>
          good allocation state memory ∧
            @ReadTie .constant strings allocation state memory) =
          good := by
        funext allocation state memory
        exact propext ⟨And.left, fun held => ⟨held, laws.reads arrays held⟩⟩
      rwa [same] at reads
    · letI : ObjectReading := .constant
      obtain ⟨_, strings⟩ := laws.strings arrays (used (stringOp_of_makesString making))
      exact strings.callee_callRunAt
        includes making (step.step (ArrayOp.copyRule?_of_makesString making)) typed

/-- **The calls of the `Array` table refine at the tie of a counted body**, on arrays with any number
of references: at every program and every runtime with the contracts of the table and of the writes,
for the calls of the C functions of a `unit` whose definitions at the C names of the operations are
the external functions of their contracts
(`defines`) and that defines no operation outside `need.hasArrayCall` (`others`), and every call
relation within the closed calls over the primitives with the table (`ArrayOp.countedTable`). The tie
has its strings when `unit` defines an operation on them (`used`). -/
theorem ArrayRules.calls (laws : ArrayRules need strings good) {unit program : CheckedProgram}
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers} {numbers : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime numbers)
    (writes : need.writes = true →
      ContractLayer.IncludesOf Contract.arrayWriteEntries runtime numbers)
    (defines :
      ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions → fundef = callee op)
    (others :
      ∀ op, need.hasArrayCall op = false → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∉ unit.input.definitions)
    (used : StringsDefined unit → strings)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable ArrayOp.countedTable).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt ArrayOp.countedTable
      (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := unit.input.definitions) :=
  TableCallsRefineAt.of_runs (q := primitives) callee calleeParameters callee_typed
    (fun _ _ _ _ _ step => ArrayOp.CountedStep.reads step) (fun _ _ _ _ _ => id) defines closed
    fun op identifier fundef named member _ _ _ _ _ step typed => by
      refine laws.runCallee includes writes ?_
        (fun string => used ⟨op, string, identifier, fundef, named, member⟩) step typed
      cases has : need.hasArrayCall op with
      | false => exact absurd member (others op has identifier fundef named)
      | true => rfl

/-- The ordinary array call, at every admissible counted route tie. -/
theorem arrayCallee_callRunAt (framed : ghost.Framed) {program : CheckedProgram}
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers} {numbers : MpzGhost}
    (includes : ContractLayer.IncludesOf arrayEntries runtime numbers)
    (writes : need.writes = true →
      ContractLayer.IncludesOf Contract.arrayWriteEntries runtime numbers)
    {op : ArrayOp} (has : need.hasArrayCall op = true) (used : stringOp op = true → strings)
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List SourceValue}
    {later : CertiLean.Runtime.State} {result : SourceValue}
    (step : op.CountedStep arguments state later result) (typed : resultTyped result) :
    FundefCallRunAt (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime
      ids (callee op) (calleeParameters op) resultTyped (presentBy op.dropped arguments) state later
      result :=
  (arrayRules framed).runCallee includes writes has used step typed

/-- Apply all ordinary array rules to the checked unit. -/
theorem arrayCallsRefineAt (framed : ghost.Framed) {unit program : CheckedProgram}
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers} {numbers : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime numbers)
    (writes : need.writes = true →
      ContractLayer.IncludesOf Contract.arrayWriteEntries runtime numbers)
    (defines :
      ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions → fundef = callee op)
    (others :
      ∀ op, need.hasArrayCall op = false → ∀ (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∉ unit.input.definitions)
    (used : StringsDefined unit → strings)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable ArrayOp.countedTable).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt ArrayOp.countedTable
      (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime ids P primitives
      directContext caller R (definitions := unit.input.definitions) :=
  (arrayRules framed).calls includes writes defines others used closed

end CertiLean.CompCert.V318.Concrete.Runtime.RouteTie
