/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredCases
import CertiLean.Simulation.Concrete.Body.HolderReadsCheck
import CertiLean.Simulation.Concrete.Body.ObjectsTagged
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck
import CertiLean.Simulation.Concrete.Cases.Check
import CertiLean.Simulation.Concrete.Heap.CoveredJoins

/-!
# The facts at the nodes of a covered body whose object `cases` arms declare reset blocks

* `JoinsFact context primitives frame owned layoutsOf selected state`: the fact at a node of the
  `cases` tree: the covered fact of `owned`, `ConstructorsTagged`, no unboxed scalar in an object
  local of `owned`, the shape `constructor layouts` of every value of a local `x` with
  `layoutsOf x = some layouts`, and the selected constructor arm of each pair of `selected`
  (`AltSelected`). `JoinsFact.select` adds the arm selected by a `cases`;
  `JoinsFact.of_imageArguments` gives it with no selected arm at the entry of a body on arguments
  placed by a heap image whose arguments have the shapes of their layouts, the shapes by
  `bindParams_shapes`: the values that `bindParams` binds to the parameters have the shapes that a
  shape map gives the parameters when the arguments have them.
* `ScalarJoinsFact context primitives frame owned layoutsOf selected state`: `JoinsFact` with
  `ObjectsTagged context` for `ConstructorsTagged` and no part on unboxed scalars, so that locals of
  no object type may hold unboxed scalars. `JoinsFact.scalarJoinsFact` gives it from `JoinsFact`;
  `ScalarJoinsFact.select` adds the arm selected by a `cases`, and `ScalarJoinsFact.increment`
  passes a nonpersistent `inc` (by `ObjectsTagged.increment` and `AltSelected.increment`).
* `FieldShapes fieldLayoutsOf state`: the shape `fields positions` of the value of every local `x`
  with `fieldLayoutsOf x = some positions`, which an `inc` keeps (`FieldShapes.shapeStep`), and so
  does a write of a local outside its domain (`FieldShapes.write`). `layoutsAtField` gives the
  local `y` of a field read `let y := x.i` the layouts of the position `i` of `fieldLayoutsOf x`;
  `ScalarJoinsFact.write_field` passes the read to them. `FieldShapes.of_imageArguments` gives it
  at the entry of a body on arguments placed by a heap image whose arguments have the shapes of
  their field layouts.
* `OwnedJoinsFact context primitives frame owned layoutsOf selected state`: `ScalarJoinsFact` on
  the locals of `owned` only (`ScalarJoinsFact.ownedJoinsFact`): the covered fact, a constructor
  value in every local of `owned` of object type, the shapes of the locals of `owned` with known
  layouts and the selected arms. `OwnedJoinsFact.decrement` passes a nonpersistent `dec x` of a
  local `x` of `owned`, whose cell may be freed, to the other locals of `owned`: a decrement only
  changes counts and frees cells (`ReferenceDecrement.countErasure`), and the cells of the locals
  left stay allocated (`CoveredFact.present`).
* `fieldsSized x layouts selected count` (`fieldsSized_sound`): every layout of `layouts` has
  `count` object fields, or a selected arm of `x` fixes a constructor with `count` object fields;
  `readShapes fields index y shapes` gives the local `y` of a field read the layouts of its
  position, and `ResetFieldsShaped.write_read` passes `ResetFieldsShaped` to the read.
* `objectTyped`, `emitsNoJoins` (`objectTyped_sound`, `emitsNoJoins_sound`): the type and join
  point tests of the check `checkCoveredJoinsOn`; `ResetPositions.of_released` moves
  `ResetPositions` to pairs with the same positions.

Every theorem holds for every program, frame, layouts and state. The locals are compared by the
UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`) from `name_ne_of_bne` on.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}


/-- The positions of a reset object depend only on the positions of its pairs not yet read:
`ResetPositions x released masked indices` gives `ResetPositions x released' masked indices` when
`released` and `released'` have the same positions, for every local, pairs, indices and state. -/
theorem ResetPositions.of_released {x : FVarId} {released released' : List (FVarId × Nat)}
    {masked : List FVarId} {indices : List Nat} {state : CertiLean.Runtime.State}
    (holds : ResetPositions x released masked indices state)
    (same : released.map Prod.snd = released'.map Prod.snd) :
    ResetPositions x released' masked indices state := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, reads,
    positions⟩ := holds
  refine ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, reads, ?_⟩
  rw [← same]
  exact positions

/-- `JoinsFact context primitives frame owned layoutsOf selected state`: the covered fact of
`owned`, every local and object field a constructor value (`ConstructorsTagged`), no unboxed scalar
in an object local of `owned`, the shape `constructor layouts` of the value of every local `x` with
`layoutsOf x = some layouts`, and, for each pair `(x, info)` of `selected`, the constructor arm of
`info` of a `cases` on `x` selected (`AltSelected`). -/
structure JoinsFact (context : Direct.Context) (primitives : Runtime.Primitives)
    (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (selected : List (FVarId × CtorInfo)) (state : CertiLean.Runtime.State) : Prop where
  /-- The covered fact of `owned`. -/
  covered : CoveredFact frame owned state
  /-- Every local and object field holds a constructor value. -/
  tagged : ConstructorsTagged state
  /-- No unboxed scalar in an object local of `owned`. -/
  boxed : ObjectLocalsBoxed context owned state
  /-- The value of a local with known layouts has their shape. -/
  shapes : ∀ ⦃x : FVarId⦄ ⦃layouts : List ConstructorLayout⦄, layoutsOf x = some layouts →
    ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value →
      ObjectShape.Holds state.heap (.constructor layouts) value
  /-- The constructor arm of each pair is selected. -/
  chosen : ∀ pair ∈ selected, ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state

/-- `selectedBy discriminant alternative`: the pair of `discriminant` and the constructor of a
constructor arm, none for another arm. -/
def selectedBy (discriminant : FVarId) : Alt .impure → List (FVarId × CtorInfo)
  | .ctorAlt info _ => [(discriminant, info)]
  | _ => []

/-- The arm selected by a `cases` on `discriminant` adds its pair (`selectedBy`) to a list of pairs
whose constructor arms are selected, for every arm, list and state. -/
theorem selectedBy_chosen {selected : List (FVarId × CtorInfo)} {discriminant : FVarId}
    {alternative : Alt .impure} {state : CertiLean.Runtime.State}
    (chosen : ∀ pair ∈ selected, ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state)
    (picked : AltSelected primitives discriminant alternative state) :
    ∀ pair ∈ selectedBy discriminant alternative ++ selected,
      ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state := by
  cases alternative with
  | ctorAlt info code =>
      intro pair member
      simp only [selectedBy, List.singleton_append, List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨code, picked⟩
      · exact chosen pair member
  | _ => simpa [selectedBy] using chosen

/-- `ScalarJoinsFact context primitives frame owned layoutsOf selected state`: `JoinsFact` with
`ObjectsTagged context` for `ConstructorsTagged` and without the part on unboxed scalars, which
`ObjectsTagged.objectLocalsBoxed` gives: the covered fact of `owned`, every local of object type and
every object field a constructor value, the shape `constructor layouts` of the value of every local
`x` with `layoutsOf x = some layouts`, and, for each pair `(x, info)` of `selected`, the constructor
arm of `info` of a `cases` on `x` selected (`AltSelected`). -/
structure ScalarJoinsFact (context : Direct.Context) (primitives : Runtime.Primitives)
    (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (selected : List (FVarId × CtorInfo)) (state : CertiLean.Runtime.State) : Prop where
  /-- The covered fact of `owned`. -/
  covered : CoveredFact frame owned state
  /-- Every local of object type and every object field holds a constructor value. -/
  tagged : ObjectsTagged context state
  /-- The value of a local with known layouts has their shape. -/
  shapes : ∀ ⦃x : FVarId⦄ ⦃layouts : List ConstructorLayout⦄, layoutsOf x = some layouts →
    ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value →
      ObjectShape.Holds state.heap (.constructor layouts) value
  /-- The constructor arm of each pair is selected. -/
  chosen : ∀ pair ∈ selected, ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state

/-- `JoinsFact` gives `ScalarJoinsFact` (`ConstructorsTagged.objectsTagged`). -/
theorem JoinsFact.scalarJoinsFact {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {state : CertiLean.Runtime.State}
    (held : JoinsFact context primitives frame owned layoutsOf selected state) :
    ScalarJoinsFact context primitives frame owned layoutsOf selected state where
  covered := held.covered
  tagged := held.tagged.objectsTagged
  shapes := held.shapes
  chosen := held.chosen

/-- The arm selected by a `cases` on `discriminant` adds its pair (`selectedBy`) to
`ScalarJoinsFact`, for every arm and state (`selectedBy_chosen`): the other parts do not depend on
`selected`. -/
theorem ScalarJoinsFact.select {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {discriminant : FVarId} {alternative : Alt .impure}
    {state : CertiLean.Runtime.State}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected state)
    (picked : AltSelected primitives discriminant alternative state) :
    ScalarJoinsFact context primitives frame owned layoutsOf
      (selectedBy discriminant alternative ++ selected) state where
  covered := held.covered
  tagged := held.tagged
  shapes := held.shapes
  chosen := selectedBy_chosen held.chosen picked

/-- A nonpersistent increment keeps `ObjectsTagged`, for every context and state: it changes only
the count of the object it increments, so every local reads the same value and every object keeps
its payload. -/
theorem ObjectsTagged.increment {context : Direct.Context} {value : CertiLean.Runtime.Value}
    {count : Nat} {check : Bool} {state later : CertiLean.Runtime.State}
    (tagged : ObjectsTagged context state)
    (step : CertiLean.Runtime.Increment value count check false state later) :
    ObjectsTagged context later := by
  have kept : ∀ {tagValue : CertiLean.Runtime.Value}, ObjectTagDiscriminant state tagValue →
      ObjectTagDiscriminant later tagValue := by
    intro tagValue held
    cases held with
    | tagged payload fits => exact .tagged payload fits
    | heap address object lookup objectFields usizeFields scalarBytes constructor =>
        cases step with
        | taggedChecked =>
            exact .heap address object lookup objectFields usizeFields scalarBytes constructor
        | @heap _ target _ _ _ targetLookup =>
            by_cases same : address = target
            · subst same
              rw [lookup] at targetLookup
              cases targetLookup
              exact .heap _ _ (CertiLean.Runtime.Heap.insert_self _ _ _) objectFields
                usizeFields scalarBytes constructor
            · exact .heap address object
                (by simpa [CertiLean.Runtime.State.replaceObject,
                  CertiLean.Runtime.Heap.insert, same] using lookup)
                objectFields usizeFields scalarBytes constructor
  refine ⟨fun fvarId _ _ read lookup objectType => kept (tagged.locals
    ((CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step fvarId).symm.trans read)
    lookup objectType), ?_⟩
  intro address object objectFields usizeFields scalarBytes lookup payload member memberIn
  refine kept ?_
  cases step with
  | taggedChecked => exact tagged.fields lookup payload member memberIn
  | @heap _ target _ _ _ targetLookup =>
      by_cases same : address = target
      · subst same
        simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact tagged.fields targetLookup payload member memberIn
      · exact tagged.fields
          (by simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
            same] using lookup) payload member memberIn

/-- An increment keeps the tag that a `cases` reads (`Value.caseTag?`) of every value, for every
state: it changes only the count of an object, not its header tag. -/
theorem _root_.CertiLean.Runtime.Increment.caseTag?_eq {value : CertiLean.Runtime.Value}
    {count : Nat} {check persistent : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check persistent state later)
    (other : CertiLean.Runtime.Value) : other.caseTag? later = other.caseTag? state := by
  cases step with
  | persistent | taggedChecked => rfl
  | @heap object target _ _ _ lookup =>
      cases other with
      | heap address =>
          by_cases same : address = target
          · subst same
            simp [CertiLean.Runtime.Value.caseTag?, CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert_self, lookup,
              CertiLean.Runtime.HeapObject.withReferences]
          · simp [CertiLean.Runtime.Value.caseTag?, CertiLean.Runtime.State.replaceObject,
              CertiLean.Runtime.Heap.insert, same]
      | _ => rfl

/-- An increment keeps the arm that a `cases` on `discriminant` selects (`AltSelected`), for every
arm and state: the local reads the same value, whose tag is the same
(`Increment.caseTag?_eq`). -/
theorem AltSelected.increment {discriminant : FVarId} {alternative : Alt .impure}
    {value : CertiLean.Runtime.Value} {count : Nat} {check persistent : Bool}
    {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check persistent state later)
    (picked : AltSelected primitives discriminant alternative state) :
    AltSelected primitives discriminant alternative later := by
  cases alternative with
  | ctorAlt info code =>
      obtain ⟨found, read, tag⟩ := picked
      exact ⟨found,
        (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step discriminant).trans read,
        (step.caseTag?_eq found).trans tag⟩
  | _ => trivial

/-- A nonpersistent `inc x n` from a state of `ScalarJoinsFact` on `owned` with room for `n` more
references (`CountsFit n`) reaches a state of `ScalarJoinsFact` on `n` copies of `x` and `owned`,
at the same layouts and selected arms, for every frame and state: the covered fact by
`OwnedLocalsCovered.increment`, `ChildrenPresent.increment` and `State.CascadeHeap.increment`,
`ObjectsTagged.increment`, the shapes by `ShapeStep.increment`, and the arms by
`AltSelected.increment`. -/
theorem ScalarJoinsFact.increment {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {objectId : FVarId} {count : Nat} {check : Bool} {value : CertiLean.Runtime.Value}
    {source later : CertiLean.Runtime.State}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected source)
    (read : source.read objectId = some value)
    (step : CertiLean.Runtime.Increment value count check false source later)
    (fits : CountsFit count source) :
    ScalarJoinsFact context primitives frame (List.replicate count objectId ++ owned) layoutsOf
      selected later where
  covered := ⟨held.covered.1.increment read step, held.covered.2.1.increment step,
    held.covered.2.2.increment step fun address object references _ lookup single => by
      have room := fits address object lookup
      rw [single] at room
      exact room⟩
  tagged := held.tagged.increment step
  shapes _ _ known _ laterRead := (ShapeStep.increment step).kept
    (held.shapes known (((ShapeStep.increment step).read_eq _).symm.trans laterRead))
  chosen pair member := by
    obtain ⟨code, picked⟩ := held.chosen pair member
    exact ⟨code, picked.increment step⟩

/-- The arm selected by a `cases` on `discriminant` adds its pair (`selectedBy`) to `JoinsFact`,
for every arm and state: the selected arms of `ScalarJoinsFact.select`. -/
theorem JoinsFact.select {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {discriminant : FVarId} {alternative : Alt .impure}
    {state : CertiLean.Runtime.State}
    (held : JoinsFact context primitives frame owned layoutsOf selected state)
    (picked : AltSelected primitives discriminant alternative state) :
    JoinsFact context primitives frame owned layoutsOf
      (selectedBy discriminant alternative ++ selected) state :=
  ⟨held.covered, held.tagged, held.boxed, held.shapes, (held.scalarJoinsFact.select picked).chosen⟩

/-- **The shapes of the parameters at the entry of a body, for all programs.** Binding parameters
`params` with distinct names (`distinct`) to the source arguments of image arguments `inputs` in the
frame `Source.Model.enter` of the source state of the image (`binding`), whose argument at each
parameter `x` with `shapeOf x = some shape` has the shape `shape` in the heap of the image
(`shaped`), gives a state where the value of every local `x` with `shapeOf x = some shape` has the
shape `shape`, for every map `shapeOf` of shapes: binding keeps the heap, each parameter reads its
argument (`bindParams_read_of_mem_zip`) and no other local is bound. -/
theorem bindParams_shapes {params : List (Param .impure)}
    {shapeOf : FVarId → Option ObjectShape} (inputs : ImageArguments)
    {entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (shaped :
      ∀ parameter argument, (parameter, argument) ∈ params.zip inputs.sources →
        ∀ shape, shapeOf parameter.fvarId = some shape →
          ObjectShape.Holds inputs.image.source.heap shape argument)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params inputs.sources
        (Source.Model.enter inputs.image.source) = some entryState) :
    ∀ ⦃x : FVarId⦄ ⦃shape : ObjectShape⦄, shapeOf x = some shape →
      ∀ ⦃value : CertiLean.Runtime.Value⦄, entryState.read x = some value →
        ObjectShape.Holds entryState.heap shape value := by
  intro x shape some_eq value read
  rw [(CertiLean.Runtime.State.heap_next_of_bindParams binding).1]
  by_cases named : ∃ parameter ∈ params, parameter.fvarId.name = x.name
  · obtain ⟨parameter, member, name_eq⟩ := named
    have x_eq : parameter.fvarId = x := by
      show FVarId.mk parameter.fvarId.name = FVarId.mk x.name
      rw [name_eq]
    subst x_eq
    obtain ⟨argument, zipMember⟩ :=
      exists_mem_zip_of_length_eq (bindParams_length_eq_of_some binding) member
    rw [bindParams_read_of_mem_zip distinct binding zipMember] at read
    cases read
    exact shaped parameter _ zipMember shape some_eq
  · rw [bindParams_read_of_forall_ne binding
      (fun parameter member same => named ⟨parameter, member, same⟩)] at read
    simp [Source.Model.enter, CertiLean.Runtime.State.read] at read

/-- **The joins fact at the entry of a body on arguments placed by a heap image, for all
programs.** Binding parameters `params` with distinct names (`distinct`), which `context` types at
their LCNF types (`types`), to the source arguments of image arguments `inputs` of those types
(`typed`) in the frame `Source.Model.enter` of the source state of the image (`binding`), whose
boxed scalars are below `2 ^ 32`, as are those among the object fields of the image (`fits`,
`fieldsFit`), and whose argument at each parameter `x` with `layoutsOf x = some layouts` has the
shape `constructor layouts` in the heap of the image (`shaped`), gives a state where the covered
fact of `owned` at every frame gives `JoinsFact` with no selected arm: `ConstructorsTagged` by
`ConstructorsTagged.of_imageArguments`, `ObjectLocalsBoxed` from the typed bound state
(`SourceStateTyped.of_bindParams`), the shapes by `bindParams_shapes` at the constructor shapes of
`layoutsOf`. -/
theorem JoinsFact.of_imageArguments {context : Direct.Context} {params : List (Param .impure)}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (inputs : ImageArguments) {entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (types : ∀ parameter ∈ params, context.localType parameter.fvarId = some parameter.type)
    (typed : ParametersTyped params inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (shaped :
      ∀ parameter argument, (parameter, argument) ∈ params.zip inputs.sources →
        ∀ layouts, layoutsOf parameter.fvarId = some layouts →
          ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params inputs.sources
        (Source.Model.enter inputs.image.source) = some entryState)
    {frame : List CertiLean.Runtime.Value} (covered : CoveredFact frame owned entryState) :
    JoinsFact context primitives frame owned layoutsOf [] entryState where
  covered := covered
  tagged := ConstructorsTagged.of_imageArguments inputs fits fieldsFit binding
  boxed :=
    SourceStateTyped.objectLocalsBoxed
      (SourceStateTyped.of_bindParams types typed (SourceStateTyped.enter context _) binding)
  shapes x layouts some_eq :=
    bindParams_shapes (shapeOf := fun x => (layoutsOf x).map .constructor) inputs distinct
      (fun parameter argument member _ known => by
        obtain ⟨layouts, found, rfl⟩ := Option.map_eq_some_iff.mp known
        exact shaped parameter argument member layouts found)
      binding (by simp [some_eq])
  chosen := by simp

/-- With no known layouts the premise `shaped` of `JoinsFact.of_imageArguments` holds, for every
parameters and image arguments. -/
example {params : List (Param .impure)} (inputs : ImageArguments) :
    ∀ parameter argument, (parameter, argument) ∈ params.zip inputs.sources →
      ∀ layouts, (fun _ => none : FVarId → Option (List ConstructorLayout)) parameter.fvarId =
          some layouts →
        ObjectShape.Holds inputs.image.source.heap (.constructor layouts) argument :=
  fun _ _ _ _ none_eq => nomatch none_eq

/-- A count erasure keeps the tag that a `cases` reads (`Value.caseTag?`) of every value whose cell
the later state keeps (`present`), for every two states: an object of `later` is the object of
`state` at the same address up to its count (`State.CountErasure`). -/
theorem _root_.CertiLean.Runtime.State.CountErasure.caseTag?_eq
    {state later : CertiLean.Runtime.State} (erasure : later.CountErasure state)
    {other : CertiLean.Runtime.Value}
    (present : ∀ address, other = .heap address → (later.heap address).isSome) :
    other.caseTag? later = other.caseTag? state := by
  cases other with
  | heap address =>
      obtain ⟨found, lookup⟩ := Option.isSome_iff_exists.mp (present address rfl)
      obtain ⟨references, before⟩ := erasure.objects address found lookup
      simp [CertiLean.Runtime.Value.caseTag?, lookup, before,
        CertiLean.Runtime.HeapObject.withReferences]
  | _ => rfl

/-- A count erasure keeps a constructor value whose cell the later state keeps (`present`), for
every two states: the object keeps its payload (`State.CountErasure`). -/
theorem ObjectTagDiscriminant.of_countErasure {state later : CertiLean.Runtime.State}
    (erasure : later.CountErasure state) {other : CertiLean.Runtime.Value}
    (present : ∀ address, other = .heap address → (later.heap address).isSome)
    (tagged : ObjectTagDiscriminant state other) : ObjectTagDiscriminant later other := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      obtain ⟨found, laterLookup⟩ := Option.isSome_iff_exists.mp (present address rfl)
      obtain ⟨references, before⟩ := erasure.objects address found laterLookup
      rw [lookup] at before
      cases before
      exact .heap address found laterLookup objectFields usizeFields scalarBytes constructor

/-- A count erasure keeps the shape `constructor layouts` of a value whose cell the later state
keeps (`present`), for every layouts and two states: the object keeps its tag and payload
(`State.CountErasure`). -/
theorem _root_.CertiLean.Simulation.Concrete.Heap.ObjectShape.Holds.constructor_of_countErasure
    {state later : CertiLean.Runtime.State} (erasure : later.CountErasure state)
    {layouts : List ConstructorLayout} {other : CertiLean.Runtime.Value}
    (present : ∀ address, other = .heap address → (later.heap address).isSome)
    (holds : ObjectShape.Holds state.heap (.constructor layouts) other) :
    ObjectShape.Holds later.heap (.constructor layouts) other := by
  cases holds with
  | constructorTagged _ payload fits => exact .constructorTagged layouts payload fits
  | constructorHeap _ address object lookup layout member matched =>
      obtain ⟨found, laterLookup⟩ := Option.isSome_iff_exists.mp (present address rfl)
      obtain ⟨references, before⟩ := erasure.objects address found laterLookup
      rw [lookup] at before
      cases before
      exact .constructorHeap layouts address found laterLookup layout member matched

/-- A count erasure keeps the arm that a `cases` on `discriminant` selects (`AltSelected`) when the
later state keeps the cell of the value of `discriminant` (`present`), for every arm and two
states: the local reads the same value (`State.CountErasure.read`), whose tag is the same
(`State.CountErasure.caseTag?_eq`). -/
theorem AltSelected.of_countErasure {state later : CertiLean.Runtime.State}
    (erasure : later.CountErasure state) {discriminant : FVarId} {alternative : Alt .impure}
    (present : ∀ found, state.read discriminant = some found →
      ∀ address, found = .heap address → (later.heap address).isSome)
    (picked : AltSelected primitives discriminant alternative state) :
    AltSelected primitives discriminant alternative later := by
  cases alternative with
  | ctorAlt info code =>
      obtain ⟨found, read, tag⟩ := picked
      exact ⟨found, (erasure.read discriminant).trans read,
        (erasure.caseTag?_eq (present found read)).trans tag⟩
  | _ => trivial

/-- The cell of the value of every local of `owned` is allocated at the covered fact of `owned`
(`Source.Ownership.Invariant.Entry.live`), for every frame and state. -/
theorem CoveredFact.present {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {state : CertiLean.Runtime.State} (covered : CoveredFact frame owned state) {x : FVarId}
    (member : x ∈ owned) {value : CertiLean.Runtime.Value} (read : state.read x = some value) :
    ∀ address, value = .heap address → (state.heap address).isSome := by
  rintro address rfl
  exact covered.1.live _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, member, read⟩))

/-- `OwnedJoinsFact context primitives frame owned layoutsOf selected state`: `ScalarJoinsFact` on
the locals of `owned` only: the covered fact of `owned`, a constructor value in every local of
`owned` of object type, the shape `constructor layouts` of the value of every local `x` of `owned`
with `layoutsOf x = some layouts`, and, for each pair `(x, info)` of `selected`, the constructor
arm of `info` of a `cases` on `x` selected (`AltSelected`). Unlike `ScalarJoinsFact`, a
nonpersistent `dec` of a local of `owned`, whose cell may be freed, keeps it for the other locals
of `owned` (`OwnedJoinsFact.decrement`). -/
structure OwnedJoinsFact (context : Direct.Context) (primitives : Runtime.Primitives)
    (frame : List CertiLean.Runtime.Value) (owned : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (selected : List (FVarId × CtorInfo)) (state : CertiLean.Runtime.State) : Prop where
  /-- The covered fact of `owned`. -/
  covered : CoveredFact frame owned state
  /-- Every local of `owned` of object type holds a constructor value. -/
  tagged : ∀ ⦃x : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄ ⦃type : Expr⦄, x ∈ owned →
    state.read x = some value → context.localType x = some type →
      Direct.isObjectType type = true → ObjectTagDiscriminant state value
  /-- The value of a local of `owned` with known layouts has their shape. -/
  shapes : ∀ ⦃x : FVarId⦄ ⦃layouts : List ConstructorLayout⦄, x ∈ owned →
    layoutsOf x = some layouts → ∀ ⦃value : CertiLean.Runtime.Value⦄,
      state.read x = some value → ObjectShape.Holds state.heap (.constructor layouts) value
  /-- The constructor arm of each pair is selected. -/
  chosen : ∀ pair ∈ selected, ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state

/-- `ScalarJoinsFact` gives `OwnedJoinsFact`, for every context, locals and state. -/
theorem ScalarJoinsFact.ownedJoinsFact {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {state : CertiLean.Runtime.State}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected state) :
    OwnedJoinsFact context primitives frame owned layoutsOf selected state where
  covered := held.covered
  tagged _ _ _ _ read lookup objectType := held.tagged.locals read lookup objectType
  shapes _ _ _ known _ read := held.shapes known read
  chosen := held.chosen

/-- The arm selected by a `cases` on `discriminant` adds its pair (`selectedBy`) to
`OwnedJoinsFact`, for every arm and state (`selectedBy_chosen`). -/
theorem OwnedJoinsFact.select {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {discriminant : FVarId} {alternative : Alt .impure}
    {state : CertiLean.Runtime.State}
    (held : OwnedJoinsFact context primitives frame owned layoutsOf selected state)
    (picked : AltSelected primitives discriminant alternative state) :
    OwnedJoinsFact context primitives frame owned layoutsOf
      (selectedBy discriminant alternative ++ selected) state where
  covered := held.covered
  tagged := held.tagged
  shapes := held.shapes
  chosen := selectedBy_chosen held.chosen picked

/-- `OwnedJoinsFact` gives no unboxed scalar in an object local of `owned`, for every state. -/
theorem OwnedJoinsFact.objectLocalsBoxed {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {state : CertiLean.Runtime.State}
    (held : OwnedJoinsFact context primitives frame owned layoutsOf selected state) :
    ObjectLocalsBoxed context owned state := by
  intro _ _ type member read lookup
  cases objectType : Direct.isObjectType type
  · rfl
  · cases held.tagged member read lookup objectType

/-- `objectTyped context id`: the local `id` has an object type in `context`. -/
def objectTyped (context : Direct.Context) (id : FVarId) : Bool :=
  match context.localType id with
  | some type => Direct.isObjectType type
  | none => false

/-- A local that passes `objectTyped` has an object type. -/
theorem objectTyped_sound {context : Direct.Context} {id : FVarId}
    (checked : objectTyped context id = true) :
    ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true := by
  unfold objectTyped at checked
  split at checked
  · rename_i type lookup
    exact ⟨type, lookup, checked⟩
  · cases checked

/-- `emitsNoJoins context code`: `code` emits no join point. -/
def emitsNoJoins (context : Direct.Context) (code : Code .impure) : Bool :=
  match Direct.emitJoinPoints context code with
  | .ok [] => true
  | _ => false

/-- A body that passes `emitsNoJoins` emits no join point. -/
theorem emitsNoJoins_sound {context : Direct.Context} {code : Code .impure}
    (checked : emitsNoJoins context code = true) : Direct.emitJoinPoints context code = .ok [] := by
  unfold emitsNoJoins at checked
  split at checked
  · assumption
  · cases checked

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- Locals that differ by the byte comparison have different names. -/
theorem name_ne_of_bne {left right : FVarId} (different : (left != right) = true) :
    left.name ≠ right.name := fun same => by
  have same : left = right := congrArg FVarId.mk same
  subst same
  simp at different

/-- Every local of a list that differs from `fresh` by the byte comparison has another name. -/
theorem names_ne_of_all {locals : List FVarId} {fresh : FVarId}
    (checked : (locals.all fun other => other != fresh) = true) :
    ∀ other ∈ locals, other.name ≠ fresh.name :=
  fun other member => name_ne_of_bne (List.all_eq_true.mp checked other member)

/-- A nonpersistent `dec x 1 check false knownObjects` of the value of a local `x` of `owned` from
a state of `OwnedJoinsFact` on `owned` reaches a state of `OwnedJoinsFact` on `owned.erase x`, with
the pairs of `selected` on those locals, for every frame, layouts, known object count and state:
the covered fact by
`CoveredFact.decrement`, and the constructor values, shapes and arms by
`ObjectTagDiscriminant.of_countErasure`, `ObjectShape.Holds.constructor_of_countErasure` and
`AltSelected.of_countErasure` at the count erasure of the step (`ReferenceDecrement.countErasure`),
as the cells of the locals left are allocated (`CoveredFact.present`). -/
theorem OwnedJoinsFact.decrement {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {objectId : FVarId} {check : Bool} {knownObjects : Option Nat}
    {value : CertiLean.Runtime.Value} {source later : CertiLean.Runtime.State}
    (held : OwnedJoinsFact context primitives frame owned layoutsOf selected source)
    (member : objectId ∈ owned) (read : source.read objectId = some value)
    (step :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects source later) :
    OwnedJoinsFact context primitives frame (owned.erase objectId) layoutsOf
      (selected.filter fun pair => (owned.erase objectId).elem pair.1) later := by
  have covered := held.covered.decrement (List.perm_cons_erase member) read step
  exact {
    covered := covered
    tagged := fun x _ _ kept laterRead lookup objectType =>
      ObjectTagDiscriminant.of_countErasure step.countErasure (covered.present kept laterRead)
        (held.tagged (List.mem_of_mem_erase kept) ((step.preserves_read x).symm.trans laterRead)
          lookup objectType)
    shapes := fun x _ kept known _ laterRead =>
      ObjectShape.Holds.constructor_of_countErasure step.countErasure
        (covered.present kept laterRead)
        (held.shapes (List.mem_of_mem_erase kept) known
          ((step.preserves_read x).symm.trans laterRead))
    chosen := fun pair inFilter => by
      obtain ⟨inSelected, kept⟩ := List.mem_filter.mp inFilter
      obtain ⟨code, picked⟩ := held.chosen pair inSelected
      exact ⟨code, AltSelected.of_countErasure step.countErasure
        (fun found sourceRead => covered.present (by simpa using kept)
          ((step.preserves_read _).trans sourceRead))
        picked⟩ }

/-- `fieldsSized x layouts selected count`: every layout of `layouts` has `count` object fields,
or a pair `(x, info)` of `selected` has a constructor `info` with `count` object fields whose tag
no other layout of `layouts` has (`uniqueLayoutTag`). -/
def fieldsSized (x : FVarId) (layouts : List ConstructorLayout)
    (selected : List (FVarId × CtorInfo)) (count : Nat) : Bool :=
  layouts.all (·.objectFields == count) ||
    selected.any fun pair =>
      pair.1 == x && pair.2.size == count && uniqueLayoutTag pair.2 layouts

/-- A `fieldsSized` test that holds gives the premise `sized` of `ResetPositions.write_first` in
every state in which the arms of `selected` are selected, for every local, layouts and count. -/
theorem fieldsSized_sound {x : FVarId} {layouts : List ConstructorLayout}
    {selected : List (FVarId × CtorInfo)} {count : Nat} {state : CertiLean.Runtime.State}
    (checked : fieldsSized x layouts selected count = true)
    (held : ∀ pair ∈ selected, ∃ code, AltSelected primitives pair.1 (.ctorAlt pair.2 code) state) :
    ∀ cell object, state.read x = some (.heap cell) → state.heap cell = some object →
      ∀ layout ∈ layouts, layout.Matches object → layout.objectFields = count := by
  intro cell object read lookup layout member matched
  simp only [fieldsSized, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at checked
  rcases checked with uniform | ⟨pair, inSelected, ⟨same, size⟩, unique⟩
  · exact uniform layout member
  · obtain ⟨code, picked⟩ := held pair inSelected
    rw [same] at picked
    rw [← size]
    exact picked.layoutFields (uniqueLayoutTag_sound unique) cell object read lookup layout member
      matched

/-- `readShapes fields index y shapes`: `shapes` with the local `y` of a read of the position
`index` of an object whose field layouts are `fields`, at the layouts of that position when
`fields` gives some, else `shapes`. -/
def readShapes (fields : Option (List (Nat × List ConstructorLayout))) (index : Nat) (y : FVarId)
    (shapes : List (FVarId × List ConstructorLayout)) : List (FVarId × List ConstructorLayout) :=
  match fields.bind (·.lookup index) with
  | some layouts => (y, layouts) :: shapes
  | none => shapes

/-- `FieldShapes fieldLayoutsOf state`: the value of every local `x` with
`fieldLayoutsOf x = some positions` has the shape `fields positions` (`ObjectShape.fields`): its
object field at each position of `positions` has the shape `constructor` of the layouts there. -/
def FieldShapes (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)))
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃x : FVarId⦄ ⦃positions : List (Nat × List ConstructorLayout)⦄,
    fieldLayoutsOf x = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
      state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value

/-- A write of a local without field layouts keeps `FieldShapes`, for every value and state: the
heap is the same, and every local with field layouts has another name, so it reads the same value
(`State.read_write_of_name_ne`). -/
theorem FieldShapes.write
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))} {written : FVarId}
    {result : CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (fields : FieldShapes fieldLayoutsOf state) (unclaimed : fieldLayoutsOf written = none) :
    FieldShapes fieldLayoutsOf (state.write written result) := by
  intro x positions claimed value read
  have names : x.name ≠ written.name := fun same => by
    have same : x = written := congrArg FVarId.mk same
    subst same
    rw [unclaimed] at claimed
    cases claimed
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ names] at read
  exact fields claimed read

/-- A shape step keeps `FieldShapes`, for every two states: it keeps every shape (`ShapeStep.kept`)
and every read (`ShapeStep.read_eq`). An increment is one (`ShapeStep.increment`). -/
theorem FieldShapes.shapeStep
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {state later : CertiLean.Runtime.State} (fields : FieldShapes fieldLayoutsOf state)
    (step : ShapeStep state later) : FieldShapes fieldLayoutsOf later :=
  fun x _ claimed _ read => step.kept (fields claimed ((step.read_eq x).symm.trans read))

/-- `FieldShapes` at the entry of a body on arguments placed by a heap image, for all programs:
binding parameters with distinct names (`distinct`) to the source arguments of image arguments
`inputs` (`binding`) whose argument at each parameter `x` with `fieldLayoutsOf x = some positions`
has the shape `fields positions` in the heap of the image (`shaped`) gives `FieldShapes
fieldLayoutsOf` of the bound state (`bindParams_shapes` at the shapes `fields`). -/
theorem FieldShapes.of_imageArguments {params : List (Param .impure)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (inputs : ImageArguments) {entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (shaped :
      ∀ parameter argument, (parameter, argument) ∈ params.zip inputs.sources →
        ∀ positions, fieldLayoutsOf parameter.fvarId = some positions →
          ObjectShape.Holds inputs.image.source.heap (.fields positions) argument)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params inputs.sources
        (Source.Model.enter inputs.image.source) = some entryState) :
    FieldShapes fieldLayoutsOf entryState :=
  fun _ _ claimed =>
    bindParams_shapes (shapeOf := fun x => (fieldLayoutsOf x).map .fields) inputs distinct
      (fun parameter argument member _ known => by
        obtain ⟨positions, found, rfl⟩ := Option.map_eq_some_iff.mp known
        exact shaped parameter argument member positions found)
      binding (by simp [claimed])

/-- A read `let y := x.i` into a local `y` named like no local of `shapes` gives
`ResetFieldsShaped` at `readShapes fields i y shapes` after the write of `y`, for every state,
object and result, when the object read has the shape `fields positions` for the field layouts
`positions` that `fields` gives: `ResetFieldsShaped.write_field` when `fields` gives layouts at
the position `i`, else `ResetFieldsShaped.write`. -/
theorem ResetFieldsShaped.write_read {shapes : List (FVarId × List ConstructorLayout)}
    {fields : Option (List (Nat × List ConstructorLayout))} {state : CertiLean.Runtime.State}
    {y : FVarId} {index : Nat} {object result : CertiLean.Runtime.Value}
    (holds : ResetFieldsShaped shapes state)
    (fresh : ∀ other ∈ shapes.map Prod.fst, other.name ≠ y.name)
    (shaped : ∀ positions, fields = some positions →
      ObjectShape.Holds state.heap (.fields positions) object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ResetFieldsShaped (readShapes fields index y shapes) (state.write y result) := by
  unfold readShapes
  split
  · rename_i layouts found
    cases fields with
    | none => cases found
    | some positions =>
      exact holds.write_field fresh (fun _ same => by cases same; exact shaped positions rfl)
        found projection
  · exact holds.write fresh

/-- `layoutsAtField layoutsOf fieldLayoutsOf written objectId index`: `layoutsOf` with the local
`written` given the layouts of the position `index` of the field layouts of `objectId`, which are
the layouts of the value of `written` after `let written := objectId.index`. The locals are
compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def layoutsAtField (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)))
    (written objectId : FVarId) (index : Nat) : FVarId → Option (List ConstructorLayout) :=
  fun other => if other == written then (fieldLayoutsOf objectId).bind (·.lookup index)
    else layoutsOf other

/-- An object field read `let written := objectId.index` into a local `written` that is not owned
(`fresh`) and not a selected discriminant (`unselected`) keeps `ScalarJoinsFact` at the layouts
`layoutsAtField`, for every frame, layouts and state of `FieldShapes`: the heap is the same, so the
covered fact by `OwnedLocalsCovered.write`, the tags by `ObjectsTagged.write_projection`, the other
shapes and the arms as every other local reads the same value (`State.read_write_of_name_ne`), and
the shape of `written` by `Shaped.field` at the shape `fields` of the value of `objectId`. -/
theorem ScalarJoinsFact.write_field {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {written objectId : FVarId} {index : Nat} {object result : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected state)
    (fields : FieldShapes fieldLayoutsOf state)
    (fresh : ∀ other ∈ owned, other.name ≠ written.name)
    (unselected : ∀ pair ∈ selected, pair.1.name ≠ written.name)
    (read : state.read objectId = some object)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ScalarJoinsFact context primitives frame owned
      (layoutsAtField layoutsOf fieldLayoutsOf written objectId index) selected
      (state.write written result) where
  covered := ⟨held.covered.1.write fresh, held.covered.2.1.write _ _, held.covered.2.2.write _ _⟩
  tagged := held.tagged.write_projection projection
  shapes x layouts known value xRead := by
    cases same : x == written
    · have names : x.name ≠ written.name := name_ne_of_bne (by simp [bne, same])
      simp only [layoutsAtField, same, Bool.false_eq_true, ↓reduceIte] at known
      rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ names] at xRead
      exact held.shapes known xRead
    · have same : x = written := beq_iff_eq.mp same
      subst same
      simp only [layoutsAtField, beq_self_eq_true, ↓reduceIte] at known
      obtain ⟨positions, claimed, found⟩ := Option.bind_eq_some_iff.mp known
      rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at xRead
      cases xRead
      exact Shaped.field (Shaped.of_holds (fields claimed read)) projection (.constructor layouts)
        (by simp [fieldShape, found])
  chosen pair member := by
    obtain ⟨code, found, pairRead, tag⟩ := held.chosen pair member
    refine ⟨code, found,
      (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (unselected pair member)).trans
        pairRead, ?_⟩
    cases found <;> exact tag

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
