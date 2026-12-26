/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Route.Claim

/-!
# The counted route without writes into an array

`RouteNeeds` has the switch `writes` for a body that writes into an array in place, and `RouteTie`
asks for `ArraysWritable` when it is set. For a body without such a call the switch is off and
nothing more is asked for. The theorems here are about the tie without the switch, for every choice
of the other six, each proved from the theorem of the library:

* `tie`, `fresh`: the tie, and its conditions on a new object, follow from the other parts;
* `everyKind`: the closed instance with an object for each of these parts;
* `withoutScalars`, `reached`, `runFrom`: the tie without the scalar areas, the tie at the reached
  memories, and the runs from them;
* `releasedHeap`: a heap of released kinds stays one when a released object is allocated.
-/

namespace CertiLeanTest.Certify.RouteWrites

open Lean (Name)
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model (intObject)
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld PayloadTie)

-- A closed array can be read even when the program has no permission to write to it.
local instance : ObjectReading := .constant

variable {drops closures tags scalars arrays bytes : Bool} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- The switches of a body that writes into no array. -/
abbrev switches (drops closures tags scalars arrays bytes : Bool) : RouteNeeds :=
  { drops, closures, tags, scalars, arrays, bytes }

/-- The tie is its parts under the six switches. -/
theorem tie (mpz : MpzTied ghost entry allocation state memory)
    (released : drops = true → ReleasedObjects allocation state memory)
    (scalarHeaders : drops = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation state memory)
    (closureHeap : (drops || closures) = true →
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (others : tags = true → OtherHeaders allocation.embedding state.heap memory)
    (scalarHeap : scalars = true → ScalarHeapReady allocation state memory)
    (reads : arrays = true → ReadTie strings allocation state memory)
    (byteArrays : bytes = true → PayloadTie ByteArrayHeld allocation state memory) :
    RouteTie (switches drops closures tags scalars arrays bytes) code strings ghost entry allocation
      state memory :=
  { mpz, released, scalarHeaders, closureHeap, others, scalarHeap, reads, byteArrays
    byteSpace := nofun
    byteOwner := nofun
    floatArrays := nofun
    arrayWrites := nofun
    externals := nofun
    cellWrites := nofun
    stringCaps := fun _ => nofun
    stringAreas := fun _ => nofun }

/-- The conditions on a new object are those of the parts under the six switches. -/
theorem fresh {object : CertiLean.Runtime.HeapObject} {block : Block} {containers : Bool}
    (released : drops = true → ReleasedObjects.Fresh allocation object memory block containers)
    (mpz : ∀ value, object.payload = .mpz value → ghost.mpzOf memory block = some value)
    (scalarHeaders : drops = true → ∀ kind, object.payload.ScalarOf kind →
      object.header.references ≠ .uncounted → SpecialHeader kind memory block)
    (closureHeap : (drops || closures) = true → ∀ function arity fixedArgs,
      object.payload = .closure function arity fixedArgs →
        ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs memory
          block)
    (others : tags = true →
      (¬ ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) →
        memory.validBlock block → HeaderTagRelation memory block object.header.tag)
    (scalarHeap : scalars = true → ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
    (reads : arrays = true → ReadTie.Fresh strings allocation object memory block)
    (byteArrays : bytes = true → ByteArrayHeld object.payload memory (.pointer block Offset.zero)) :
    RouteTie.Fresh (switches drops closures tags scalars arrays bytes) code strings ghost allocation
      object memory block containers :=
  { released, mpz, scalarHeaders, closureHeap, others, scalarHeap, reads, byteArrays
    byteSpace := nofun
    byteOwner := nofun
    floatArrays := nofun
    arrayWrites := nofun
    externals := nofun
    cellWrites := nofun
    stringCaps := fun _ => nofun
    stringAreas := fun _ => nofun }

/-- The tie holds with the six switches on at a heap with an object for each part. -/
theorem everyKind (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady projectionIds
        (RouteTie (switches true true true true true true) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some (ConstructorImage.sourceObject ⟨1, [.ref 0, .tagged 5], [7], [9]⟩
        [.heap 0, .tagged 5]) ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ := by
  obtain ⟨code, ghost, entry, allocation, state, memory, framed, route, ⟨relation, counts, tied⟩,
    objects⟩ := RouteTie.exists_every_kind projectionIds
  exact ⟨code, ghost, entry, allocation, state, memory, framed, route,
    ⟨relation, counts, { tied with
      arrayWrites := nofun
      externals := nofun
      cellWrites := nofun
      stringCaps := fun _ => nofun
      stringAreas := fun _ => nofun }⟩, objects⟩

/-- The tie holds without its part on the scalar areas. -/
theorem withoutScalars
    (tied : RouteTie (switches drops closures tags scalars arrays bytes) code strings ghost entry
      allocation state memory) :
    RouteTie (switches drops closures tags false arrays bytes) code strings ghost entry allocation
      state memory :=
  tied.withoutScalars

/-- The tie is kept along reached memories. -/
theorem reached {reserved : Block → Prop}
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
          RouteTie (switches drops closures tags false arrays bytes) code strings framed.headed entry
            allocation state memory) :
    RouteTie (switches drops closures tags scalars arrays bytes) code strings
      (MpzGhost.withMalloc allocation state.heap).headed allocation allocation state memory :=
  reached.routeTie filled ready started

/-- A claim over `StringsDefined`, covering the array operations that read strings or thunks,
gives runs from memories reached under the same predicate. -/
theorem runFrom {codes : Name → Value} {globals : GlobalInfo} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refines : RouteWarmModuleCallRefinesAt codes globals
      (switches drops closures tags scalars arrays bytes) base primitives warm program projectionIds P
      function declaration code (StringsDefined program))
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
        RouteTie (switches drops closures tags false arrays bytes) codes (StringsDefined program)
          framed.headed entry allocation state memory)
    (premise : ReachedPremise (switches drops closures tags scalars arrays bytes) warm held)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty entryState code
        (.returned result bodyState)) :
    CountedRunFrom start program codes
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  refines.runFrom ready tied premise typed bound execution

/-- A heap of released kinds survives the allocation of an object of these kinds. -/
theorem releasedHeap {closures bigs scalars arrays thunks : Bool} :
    KeepsAllocation (fun _ object _ _ => object.Released closures bigs scalars arrays thunks)
      fun _ state _ => state.ReleasedHeap closures bigs scalars arrays thunks :=
  fun _ _ _ _ _ _ _ _ _ _ same _ _ _ released heap => heap.insert same released

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms tie fresh everyKind withoutScalars reached runFrom releasedHeap

end CertiLeanTest.Certify.RouteWrites
