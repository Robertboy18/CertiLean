/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredCases
import CertiLean.Simulation.Concrete.Body.ObjectsTagged
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLean.Simulation.Concrete.Body.ResetHeldCheck
import CertiLean.Simulation.Concrete.Cases.Check
import CertiLean.Simulation.Concrete.Heap.CoveredJoins

/-!
# The check of a covered body whose object `cases` arms declare reset blocks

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
* `checkCoveredJoinsOn context call resetCalls whole budget shaped layoutsOf fieldLayoutsOf owned
  selected fuel code` (`checkCoveredJoinsWith` at `whole = true` and no field layouts,
  `checkCoveredJoins` at `resetCalls = true`): a tree of object `cases` emitted as an `if` on locals
  of object type, ending in bodies that emit no join point and pass `checkCoveredCases`, or in the
  first field read `let y := x.i` of a local `x` of `owned` with known layouts, before the other
  field reads of `x` and a reset block (`checkResetPrefix`, `checkResetBlock`), or (when `resetCalls
  = true` and `whole = true`) in a field read `let y := x.i` of object type to a local outside
  `owned`, `selected` and the domain of `fieldLayoutsOf`, before such a tree at the layouts
  `layoutsAtField` that give `y` the layouts of the position `i` of `fieldLayoutsOf x`, or (when
  `resetCalls = true`) in a nonpersistent `inc x n` that adds `n` copies of `x` to `owned` and
  spends `n` of the budget, before such a tree, or (when `resetCalls = true`) in a nonpersistent
  single `dec x` of a local `x` of `owned`, with no known object count or a known one below
  `2 ^ 32`, before such a tree with `whole = false` on the other locals of `owned` (each `cases` on
  a local of `owned`, no `inc`, and ending bodies that pass `checkCoveredBody`): the `isShared`
  switch of `Source.Ownership.resetSwitchOf?` whose slow arm increments exactly the locals read, the
  constructor `let`s on object locals and, when `resetCalls = true`, the call `let`s, boxed scalar
  `Source.Ownership.reuseSwitchOf?` whose allocation takes object locals and whose slow arm stores
  scalars only at slots that fit (`scalarSlotFits`), the reorderings of the owned locals along both
  arms, and a reuse body that passes `checkCoveredBody` within the budget left after the increments
  and the calls. The field positions are `resetPending`, an unverified oracle whose result is
  checked. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`).
* `resetLets context token flag masked indices owned code`: the constructor `let`s at the head of
  the body of a reset block, each on object locals that it consumes from the masked and owned
  locals, with the lists of locals after them; `resetLets_sound` gives `ResetLets` for them.
* `CoveredJoinsReady.of_checkOn`: at the premises of `checkCoveredBody_sound`, a body that passes
  the check from every state of a fact that gives `ScalarJoinsFact` and `FieldShapes` (`whole =
  true`) or `OwnedJoinsFact` (`whole = false`) is `CoveredJoinsReadyWith` from `finalHeadroom +
  budget` to `finalHeadroom` at that fact, for every program, frame, final headroom and fact;
  `CoveredJoinsReady.of_check` is its case `whole = true` with no field layouts.
  `checkResetPrefix_sound` and `checkResetBlock_sound` are its parts after the first read.
* `checkResetNested context call budget fuel x owned masked indices pending shapes decl next`: a
  reset block of `x` whose body reads a field of a field local `x'` of `x`, at the layouts that
  `shapes` gives `x'`, before the reset block of `x'`, whose reuse switch holds the reuse switch of
  `x`, before a reuse body that passes `checkCoveredBody`;
  `checkResetPrefix` accepts it when `resetCalls = true`, with the layouts of the locals read at
  the field layouts of `x` (`readShapes`), and `checkResetNested_sound` gives the constructor
  `resetNested` for it. `ResetFieldsShaped.write_read` passes the layouts to a field read.
  `checkCoveredJoins_sound` is its case of a fact that gives `JoinsFact`.

It holds for every program. The shape it accepts: a reset block follows at least one field read of
its reset local, the masked locals of its `isShared` switch are the locals read in the reverse order
of the reads, the constructor `let`s of its body take object locals and have a runtime field, they
are followed (when `resetCalls = true`) by covered call `let`s and boxed scalar `let`s and then by
its reuse join point, the scalar stores of its slow arm fit their slots, and its reuse body declares
no join point, except (when `resetCalls = true`) the reset block of a field local that
`checkResetNested` accepts.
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

/-- `resetPending fuel x code`: the field positions of `x` that the prefix of `code` reads with
`let y := x.i`, then the positions that the `isShared` switch after the join declaration that ends
the prefix releases (`Source.Ownership.resetSwitchOf?` at `fuel`). An oracle for
`checkCoveredJoins`, whose result is checked. -/
def resetPending (fuel : Nat) (x : FVarId) : Code .impure → List Nat
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId => if objectId == x then index :: resetPending fuel x next else []
      | _ => []
  | .jp decl next =>
      match Source.Ownership.resetSwitchOf? fuel decl next with
      | some sw => sw.released.map Prod.snd
      | none => []
  | _ => []

/-- `resetLets context token flag masked indices owned code`: the constructor and literal `let`s at
the head of `code`, the body of a `resetjp` join point with the parameters `token` and `flag`, with
the masked locals, their field indices and the owned locals after them, and the rest of `code`. A
`let y := ctor info xs` is taken when the constructor has a runtime field, the arguments `xs` are
locals of object type (`objectArguments`), `masked ++ owned` is a reordering of `xs` and the locals
that remain (`List.isPerm`), and `y` is none of the locals that remain, `token` or `flag`; the
locals that `xs` names are consumed, the masked locals it does not name keep their indices, and
`y` is owned after the owned locals that remain. A `let y := n` of a `Nat` literal below
`UInt32.size` at an object type, or of an unboxed scalar literal (`uint8` to `usize`) at no object
type, is taken when `y` is none of `masked ++ owned`, `token` or `flag`; `y` is owned in front of
the owned locals. The first other code ends the list. The locals are
compared by the UTF-8 bytes of their names. -/
def resetLets (context : Direct.Context) (token flag : FVarId) :
    List FVarId → List Nat → List FVarId → Code .impure →
      List (LetDecl .impure) × List FVarId × List Nat × List FVarId × Code .impure
  | masked, indices, owned, .let declaration next =>
      match declaration.value with
      | .ctor info arguments =>
          match objectArguments context arguments.toList with
          | some consumed =>
              let kept := ((masked.zip indices).filter fun pair => !consumed.elem pair.1).unzip
              let owned₁ := owned.filter fun id => !consumed.elem id
              if decide (¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) &&
                  (masked ++ owned).isPerm (consumed ++ (kept.1 ++ owned₁)) &&
                  (kept.1 ++ owned₁).all (· != declaration.fvarId) &&
                  token != declaration.fvarId && flag != declaration.fvarId then
                let tail := resetLets context token flag kept.1 kept.2
                  (declaration.fvarId :: owned₁) next
                (declaration :: tail.1, tail.2)
              else ([], masked, indices, owned, .let declaration next)
          | none => ([], masked, indices, owned, .let declaration next)
      | .lit (.nat literal) =>
          if decide (literal < UInt32.size) && Direct.isObjectType declaration.type &&
              (masked ++ owned).all (· != declaration.fvarId) &&
              token != declaration.fvarId && flag != declaration.fvarId then
            let tail := resetLets context token flag masked indices (declaration.fvarId :: owned)
              next
            (declaration :: tail.1, tail.2)
          else ([], masked, indices, owned, .let declaration next)
      | .lit literal =>
          if isScalarLiteral literal && scalarLocal context declaration.fvarId &&
              (masked ++ owned).all (· != declaration.fvarId) &&
              token != declaration.fvarId && flag != declaration.fvarId then
            let tail := resetLets context token flag masked indices (declaration.fvarId :: owned)
              next
            (declaration :: tail.1, tail.2)
          else ([], masked, indices, owned, .let declaration next)
      | _ => ([], masked, indices, owned, .let declaration next)
  | masked, indices, owned, code => ([], masked, indices, owned, code)

/-- `resetLets` is sound: the `let`s it returns meet `ResetLets` from the lists it starts from to
the lists it returns, and `code` is those `let`s followed by the rest it returns, for every
context, pair of parameters, lists of locals and indices and code. -/
theorem resetLets_sound {context : Direct.Context} {token flag : FVarId} :
    ∀ {masked : List FVarId} {indices : List Nat} {owned : List FVarId} {code : Code .impure}
      {lets : List (LetDecl .impure)} {masked' : List FVarId} {indices' : List Nat}
      {owned' : List FVarId} {rest : Code .impure},
      resetLets context token flag masked indices owned code =
          (lets, masked', indices', owned', rest) →
        ResetLets context token flag lets masked indices owned masked' indices' owned' ∧
          code = lets.foldr (fun declaration code => .let declaration code) rest
  | masked, indices, owned, .let declaration next, lets, masked', indices', owned', rest,
      found => by
      unfold resetLets at found
      split at found
      · rename_i info arguments valueShape
        split at found
        · rename_i consumed objects
          dsimp only at found
          split at found
          · rename_i checks
            simp only [Bool.and_eq_true] at checks
            obtain ⟨⟨⟨⟨reference, reorder⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
            simp only [Prod.mk.injEq] at found
            obtain ⟨lets_eq, second⟩ := found
            subst lets_eq
            obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
              (owned' := owned') (rest := rest) (Prod.ext rfl second)
            obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound objects
            have nonzero : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
            refine ⟨.cons valueShape arguments_eq nonzero objectTypes
              (List.isPerm_iff.mp reorder) ?_ ?_ (names_ne_of_all fresh)
              (name_ne_of_bne tokenFresh) (name_ne_of_bne flagFresh) chain, ?_⟩
            · rw [List.zip_unzip]
              exact fun pair member => (List.mem_filter.mp member).1
            · simp
            · rw [List.foldr_cons, ← code_eq]
          · simp only [Prod.mk.injEq] at found
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
            exact ⟨.nil, rfl⟩
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · rename_i literal valueShape
        split at found
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          obtain ⟨⟨⟨⟨range, objectType⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
          simp only [Prod.mk.injEq] at found
          obtain ⟨lets_eq, second⟩ := found
          subst lets_eq
          obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
            (owned' := owned') (rest := rest) (Prod.ext rfl second)
          refine ⟨.natural valueShape (of_decide_eq_true range) objectType (names_ne_of_all fresh)
            (name_ne_of_bne tokenFresh) (name_ne_of_bne flagFresh) chain, ?_⟩
          rw [List.foldr_cons, ← code_eq]
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · rename_i literal _ valueShape
        split at found
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          obtain ⟨⟨⟨⟨scalarLiteral, localScalar⟩, fresh⟩, tokenFresh⟩, flagFresh⟩ := checks
          simp only [Prod.mk.injEq] at found
          obtain ⟨lets_eq, second⟩ := found
          subst lets_eq
          obtain ⟨chain, code_eq⟩ := resetLets_sound (masked' := masked') (indices' := indices')
            (owned' := owned') (rest := rest) (Prod.ext rfl second)
          refine ⟨.scalar valueShape (isScalarLiteral_sound scalarLiteral)
            (scalarLocal_sound localScalar) (names_ne_of_all fresh) (name_ne_of_bne tokenFresh)
            (name_ne_of_bne flagFresh) chain, ?_⟩
          rw [List.foldr_cons, ← code_eq]
        · simp only [Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
          exact ⟨.nil, rfl⟩
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
        exact ⟨.nil, rfl⟩
  | _, _, _, .fun .., _, _, _, _, _, found
  | _, _, _, .jp .., _, _, _, _, _, found
  | _, _, _, .jmp .., _, _, _, _, _, found
  | _, _, _, .cases .., _, _, _, _, _, found
  | _, _, _, .return .., _, _, _, _, _, found
  | _, _, _, .unreach .., _, _, _, _, _, found
  | _, _, _, .oset .., _, _, _, _, _, found
  | _, _, _, .uset .., _, _, _, _, _, found
  | _, _, _, .sset .., _, _, _, _, _, found
  | _, _, _, .setTag .., _, _, _, _, _, found
  | _, _, _, .inc .., _, _, _, _, _, found
  | _, _, _, .dec .., _, _, _, _, _, found
  | _, _, _, .del .., _, _, _, _, _, found => by
      simp only [resetLets, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
      exact ⟨.nil, rfl⟩

/-- `scalarSlotFits slot`: the check of `ScalarSlotFits slot`, the slot of a scalar store of the
slow arm of a reuse switch: a `usize` slot within `UInt32.size`, and a scalar slot within
`UInt32.size` whose address is aligned for its type. -/
def scalarSlotFits : Option Source.Ownership.Slot → Bool
  | some (.usize index) => decide (index < UInt32.size)
  | some (.scalar wordIndex offset typeName) =>
      decide (8 * wordIndex + offset < UInt32.size) &&
        decide (Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment (.const typeName []) = 0)
  | none => false

/-- A slot that passes `scalarSlotFits` fits (`ScalarSlotFits`). -/
theorem scalarSlotFits_sound : ∀ {slot : Option Source.Ownership.Slot},
    scalarSlotFits slot = true → ScalarSlotFits slot
  | some (.usize _), checked => by
      simpa only [scalarSlotFits, ScalarSlotFits, decide_eq_true_eq] using checked
  | some (.scalar _ _ _), checked => by
      simpa only [scalarSlotFits, ScalarSlotFits, Bool.and_eq_true, decide_eq_true_eq] using
        checked
  | none, checked => by cases checked

/-- The check of a reset block
`jp resetjp t f := (lets; steps; jp reusejp z := body; cases f ...); next`
of the reset local `x`, after the field reads of the masked locals `masked` at the positions
`indices`, with the positions `pending` not read, on the owned locals `owned` besides `x`: the
`isShared` switch `sw` of `Source.Ownership.resetSwitchOf?` at `fuel` tests `x`, its slow arm
increments `masked` and its fast arm releases `pending`; the constructor and literal `let`s `lets`
are those of `resetLets` from `masked`, `indices` and `owned` to `masked'`, `indices'` and `owned'`;
when `resetCalls = true`, the call `let`s, boxed scalar `let`s and releases `steps` are those of
`resetHeldSteps` from `masked' ++ owned'` to the owned locals `live` at the summed callee cost
`cost` (otherwise there is none, `live` is `masked' ++ owned'` and `cost` is 0); the flag `f` is
the discriminant of the reuse switch `rsw` of `Source.Ownership.reuseSwitchOf?`, whose allocation
takes object locals (`objectArguments`) and whose scalar stores fit their slots (`scalarSlotFits`);
the names are fresh; the owned locals of both arms are reorderings of `live` (`List.isPerm`); and
`body` emits no join point and passes `checkCoveredBody` on `z` and the owned locals left by the
allocation within `budget` less the number of increments and less `cost`. -/
def checkResetBlock (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId)
    (indices pending : List Nat)
    (decl : FunDecl .impure) (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList with
  | some sw, [token, flag] =>
    match resetLets context token.fvarId flag.fvarId sw.masked indices owned decl.value with
    | (_, masked', indices', owned', afterLets) =>
    match bif resetCalls then
        resetHeldSteps call token.fvarId flag.fvarId masked' (masked' ++ owned') afterLets
      else (masked' ++ owned', 0, afterLets) with
    | (live, cost, .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩))) =>
      match Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives with
      | some rsw =>
          match reuseJoin.params.toList, objectArguments context rsw.args with
          | [z], some consumed =>
              let restOwned := consumed.foldl List.erase live
              let pairs := (masked'.zip indices').filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2
              sw.origin == x && sw.masked == masked && sw.released.map Prod.snd == pending &&
                discriminant == flag.fvarId && Source.Ownership.resetArmsTyped next &&
                (match next with
                  | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                  | _ => true) &&
                CasesLineReady.isUInt8 (context.localType sw.check) &&
                sw.released.all (fun pair => sw.origin != pair.1 &&
                  (sw.masked ++ sw.origin :: owned).all (· != pair.1) && pair.1 != sw.check) &&
                (sw.masked ++ owned).all (· != sw.check) &&
                (sw.masked ++ sw.origin :: owned).all (· != token.fvarId) &&
                (sw.masked ++ sw.origin :: owned).all (· != flag.fvarId) &&
                token.fvarId != flag.fvarId && rsw.target == reuseJoin.fvarId &&
                CasesLineReady.isUInt8 (context.localType flag.fvarId) &&
                decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
                rsw.scalars.all (fun y => scalarSlotFits y.1) &&
                live.isPerm (consumed ++ restOwned) &&
                restOwned.all (· != rsw.alloc.fvarId) &&
                (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
                (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm live &&
                restOwned.all (· != z.fvarId) &&
                decide (sw.masked.length + cost ≤ budget) &&
                emitsNoJoins context reuseJoin.value &&
                checkCoveredBody context call fuel (budget - sw.masked.length - cost)
                  (z.fvarId :: restOwned) reuseJoin.value
          | _, _ => false
      | none => false
    | _ => false
  | _, _ => false

/-- The check of a reset block whose body resets a field local, the block
`jp resetjp t f := (let y := x'.i; jp resetjp' t' f' := (jp reusejp' z' := (jp reusejp z := body;
cases f ...); cases f' ...); next'); next` of the reset local `x`, after the field reads of the
masked locals `masked` at the positions `indices`, with the positions `pending` not read, on the
owned locals `owned` besides `x`, where the pairs `shapes` give layouts of field locals: the
`isShared` switch `sw` of `Source.Ownership.resetSwitchOf?` at `fuel` tests `x`, its slow arm
increments `masked` and its fast arm releases `pending`; the read `let y := x'.i` of object type
reads a local `x'` of `shapes` whose layouts all have the object fields of `i` and of the positions
that the inner `isShared` switch `inner` (on the join point `resetjp'` with the parameters `t'` and
`f'`) releases, and that reorders with the other locals of `masked ++ owned` (`List.isPerm`); the
inner switch tests `x'` and increments `y` only; the flag `f'` is the discriminant of the inner
reuse switch of `Source.Ownership.reuseSwitchOf?` on `t'`, whose target `reusejp'` takes one
parameter `z'` and holds the enclosing reuse switch on `f` and `t`, whose target is `reusejp`; both
allocations take object locals (`objectArguments`) and their scalar stores fit their slots
(`scalarSlotFits`); the names are fresh, the locals of `masked ++ owned` and of `shapes` among
them; the owned locals of the arms of both reuse switches are reorderings (`List.isPerm`) of those
before them; and `body` emits no join point and passes `checkCoveredBody` on `z` and the owned
locals left by the enclosing allocation within `budget` less one and less the number of masked
locals. -/
def checkResetNested (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned masked : List FVarId) (indices pending : List Nat)
    (shapes : List (FVarId × List ConstructorLayout)) (decl : FunDecl .impure)
    (next : Code .impure) : Bool :=
  match Source.Ownership.resetSwitchOf? fuel decl next, decl.params.toList, decl.value with
  | some sw, [token, flag], .let read (.jp innerDecl innerNext) =>
    match read.value, Source.Ownership.resetSwitchOf? fuel innerDecl innerNext,
        innerDecl.params.toList, innerDecl.value with
    | .oproj index object, some inner, [innerToken, innerFlag],
        .jp innerReuse (.cases (.mk _ _ innerDiscriminant ⟨innerAlternatives⟩)) =>
      match shapes.find? (·.1 == inner.origin),
          Source.Ownership.reuseSwitchOf? fuel innerToken.fvarId innerAlternatives,
          innerReuse.params.toList, innerReuse.value with
      | some (_, layouts), some innerRsw, [innerZ],
          .jp reuseJoin (.cases (.mk _ _ discriminant ⟨alternatives⟩)) =>
        match objectArguments context innerRsw.args,
            Source.Ownership.reuseSwitchOf? fuel token.fvarId alternatives with
        | some innerConsumed, some rsw =>
          match reuseJoin.params.toList, objectArguments context rsw.args with
          | [z], some consumed =>
            let innerOwned := (sw.masked ++ owned).erase inner.origin
            let innerRest := innerConsumed.foldl List.erase (inner.masked ++ innerOwned)
            let innerPairs := (inner.masked.zip [index]).filter fun pair =>
              !(innerRsw.stores.map Prod.fst).contains pair.2
            let restOwned := consumed.foldl List.erase (innerZ.fvarId :: innerRest)
            let pairs := (sw.masked.zip indices).filter fun pair =>
              !(rsw.stores.map Prod.fst).contains pair.2
            sw.origin == x && sw.masked == masked && sw.released.map Prod.snd == pending &&
              Source.Ownership.resetArmsTyped next &&
              (match next with
                | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                | _ => true) &&
              CasesLineReady.isUInt8 (context.localType sw.check) &&
              sw.released.all (fun pair => sw.origin != pair.1 &&
                (sw.masked ++ sw.origin :: owned).all (· != pair.1) && pair.1 != sw.check) &&
              (sw.masked ++ owned).all (· != sw.check) &&
              (sw.masked ++ sw.origin :: owned).all (· != token.fvarId) &&
              (sw.masked ++ sw.origin :: owned).all (· != flag.fvarId) &&
              token.fvarId != flag.fvarId &&
              (shapes.map Prod.fst ++ (sw.masked ++ owned)).all (fun other =>
                other != sw.check && other != token.fvarId && other != flag.fvarId &&
                  sw.released.all fun pair => other != pair.1) &&
              object == inner.origin && Direct.isObjectType read.type &&
              layouts.all (·.objectFields == inner.released.length + 1) &&
              (index :: inner.released.map Prod.snd).isPerm
                (List.range (inner.released.length + 1)) &&
              (sw.masked ++ owned).isPerm (inner.origin :: innerOwned) &&
              (sw.masked ++ owned).all (· != read.fvarId) &&
              token.fvarId != read.fvarId && flag.fvarId != read.fvarId &&
              inner.masked == [read.fvarId] &&
              Source.Ownership.resetArmsTyped innerNext &&
              (match innerNext with
                | .let declaration _ => CasesLineReady.isUInt8 (some declaration.type)
                | _ => true) &&
              CasesLineReady.isUInt8 (context.localType inner.check) &&
              inner.released.all (fun pair => inner.origin != pair.1 &&
                (inner.masked ++ inner.origin :: innerOwned).all (· != pair.1) &&
                pair.1 != inner.check) &&
              (inner.masked ++ innerOwned).all (· != inner.check) &&
              (inner.masked ++ inner.origin :: innerOwned).all (· != innerToken.fvarId) &&
              (inner.masked ++ inner.origin :: innerOwned).all (· != innerFlag.fvarId) &&
              innerToken.fvarId != innerFlag.fvarId &&
              (token.fvarId :: flag.fvarId :: sw.masked).all (fun other =>
                other != inner.check && other != innerToken.fvarId &&
                  other != innerFlag.fvarId && inner.released.all fun pair => other != pair.1) &&
              innerDiscriminant == innerFlag.fvarId && innerRsw.target == innerReuse.fvarId &&
              CasesLineReady.isUInt8 (context.localType innerFlag.fvarId) &&
              decide (¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                innerRsw.info.ssize = 0)) &&
              innerRsw.scalars.all (fun y => scalarSlotFits y.1) &&
              (inner.masked ++ innerOwned).isPerm (innerConsumed ++ innerRest) &&
              innerRest.all (· != innerRsw.alloc.fvarId) &&
              (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).isPerm
                (List.range inner.size) &&
              (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRest)).isPerm
                (inner.masked ++ innerOwned) &&
              innerRest.all (· != innerZ.fvarId) &&
              (token.fvarId :: flag.fvarId :: sw.masked).all (fun other =>
                other != innerRsw.alloc.fvarId && other != innerZ.fvarId) &&
              innerOwned.all (· != innerRsw.alloc.fvarId) &&
              innerRest.all (fun id => innerOwned.elem id) &&
              discriminant == flag.fvarId && rsw.target == reuseJoin.fvarId &&
              CasesLineReady.isUInt8 (context.localType flag.fvarId) &&
              decide (¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0)) &&
              rsw.scalars.all (fun y => scalarSlotFits y.1) &&
              (innerZ.fvarId :: innerRest).isPerm (consumed ++ restOwned) &&
              restOwned.all (· != rsw.alloc.fvarId) &&
              (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).isPerm (List.range sw.size) &&
              (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).isPerm
                (innerZ.fvarId :: innerRest) &&
              restOwned.all (· != z.fvarId) &&
              decide (sw.masked.length + 1 ≤ budget) &&
              emitsNoJoins context reuseJoin.value &&
              checkCoveredBody context call fuel (budget - sw.masked.length - 1)
                (z.fvarId :: restOwned) reuseJoin.value
          | _, _ => false
        | _, _ => false
      | _, _, _, _ => false
    | _, _, _, _ => false
  | _, _, _ => false

/-- `readShapes fields index y shapes`: `shapes` with the local `y` of a read of the position
`index` of an object whose field layouts are `fields`, at the layouts of that position when
`fields` gives some, else `shapes`. -/
def readShapes (fields : Option (List (Nat × List ConstructorLayout))) (index : Nat) (y : FVarId)
    (shapes : List (FVarId × List ConstructorLayout)) : List (FVarId × List ConstructorLayout) :=
  match fields.bind (·.lookup index) with
  | some layouts => (y, layouts) :: shapes
  | none => shapes

/-- The check of the field reads of the reset local `x` before its reset block, after the reads of
`masked` at `indices`, with the positions `pending` not read and the layouts `shapes` of the
locals read: each `let y := x.i` of object type reads the head `i` of `pending` into a fresh local,
whose layouts are those of the position `i` of the field layouts `fields` of `x`
(`readShapes`), and the block passes `checkResetBlock` or, when `resetCalls = true`,
`checkResetNested` at `shapes`. -/
def checkResetPrefix (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget fuel : Nat) (x : FVarId) (owned : List FVarId)
    (fields : Option (List (Nat × List ConstructorLayout))) :
    List (FVarId × List ConstructorLayout) → List FVarId → List Nat → List Nat → Code .impure →
      Bool
  | shapes, masked, indices, pending, .let declaration next =>
      match pending with
      | index :: pending =>
          (match declaration.value with
            | .oproj read objectId => objectId == x && read == index
            | _ => false) &&
            Direct.isObjectType declaration.type &&
            (masked ++ x :: owned).all (· != declaration.fvarId) &&
            (shapes.map Prod.fst).all (· != declaration.fvarId) &&
            checkResetPrefix context call resetCalls budget fuel x owned fields
              (readShapes fields index declaration.fvarId shapes) (declaration.fvarId :: masked)
              (index :: indices) pending next
      | [] => false
  | shapes, masked, indices, pending, .jp decl next =>
      checkResetBlock context call resetCalls budget fuel x owned masked indices pending decl
          next ||
        (resetCalls &&
          checkResetNested context call budget fuel x owned masked indices pending shapes decl
            next)
  | _, _, _, _, _ => false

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

/-- The check of a covered body whose object `cases` arms declare reset blocks, with at most `fuel`
nested nodes. With `whole = true`: a body that emits no join point and passes `checkCoveredCases`; a
`cases` emitted as an `if` (`caseAlternativesUseSwitch`), or as a `switch` when `resetCalls = true`,
on a local of object type whose arms pass the check with the pairs of their selected constructors
(`selectedBy`) added to `selected`; when `resetCalls = true`, a `cases` emitted as an `if` on a
local of type `UInt8` whose arms pass the check; or the first field read `let y := x.i` of object
type of an owned local `x` with layouts `layoutsOf x = some layouts` to a local not in `owned`,
whose layouts have the `count` fields of the positions `i :: resetPending fuel x next`
(`fieldsSized`), before field reads and a reset block that pass `checkResetPrefix` (whose body may
have call `let`s and boxed scalar `let`s when `resetCalls = true`); or, when `resetCalls = true`, a
field read `let y := x.i` of object type to a local not in `owned`, `selected` or the domain of
`fieldLayoutsOf`, before a body that passes the check at the layouts `layoutsAtField layoutsOf
fieldLayoutsOf y x i`; or, when `resetCalls = true`, a nonpersistent `inc x n` with `n ≤
LEAN_RC_INC_MAX` and `n ≤ budget` before a body that passes the check within `budget - n` with `n`
more copies of `x` owned; or, when `resetCalls = true`, a nonpersistent single `dec x` of a local
`x` of `owned`, with no known object count or a known one below `2 ^ 32`, before a body that passes
the check with `whole = false` on `owned.erase x` and the pairs of `selected` on those locals. With
`whole = false`, after a `dec` that may free a cell that a local outside `owned` names, the same on
the locals of `owned` only: each `cases` is on a local of `owned`, there is no `inc`, and a body
that emits no join point passes `checkCoveredBody`. -/
def checkCoveredJoinsOn (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls whole : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId) :
    List (FVarId × CtorInfo) → Nat → Code .impure → Bool
  | _, 0, _ => false
  | selected, fuel + 1, code =>
      (match code with
        | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
            ((whole || owned.elem discriminant) &&
              (resetCalls || !caseAlternativesUseSwitch alternatives) &&
              objectTyped context discriminant &&
              alternatives.all fun alternative =>
                checkCoveredJoinsOn context call resetCalls whole budget shaped layoutsOf
                  fieldLayoutsOf owned (selectedBy discriminant alternative ++ selected) fuel
                  alternative.getCode) ||
            (resetCalls &&
              (match context.localType discriminant with
                | some type => isConstType ``UInt8 type
                | none => false) &&
              !caseAlternativesUseSwitch alternatives &&
              alternatives.all fun alternative =>
                checkCoveredJoinsOn context call resetCalls whole budget shaped layoutsOf
                  fieldLayoutsOf owned selected fuel alternative.getCode)
        | .let declaration next =>
            match declaration.value with
            | .oproj index x =>
                (match layoutsOf x with
                  | some layouts =>
                      let pending := resetPending fuel x next
                      owned.elem x && Direct.isObjectType declaration.type &&
                        owned.all (· != declaration.fvarId) &&
                        fieldsSized x layouts selected (pending.length + 1) &&
                        (index :: pending).isPerm (List.range (pending.length + 1)) &&
                        checkResetPrefix context call resetCalls budget fuel x (owned.erase x)
                          (bif whole then fieldLayoutsOf x else none)
                          (readShapes (bif whole then fieldLayoutsOf x else none) index
                            declaration.fvarId [])
                          [declaration.fvarId] [index] pending next
                  | none => false) ||
                  (resetCalls && whole && Direct.isObjectType declaration.type &&
                    owned.all (· != declaration.fvarId) &&
                    selected.all (fun pair => pair.1 != declaration.fvarId) &&
                    (fieldLayoutsOf declaration.fvarId).isNone &&
                    checkCoveredJoinsOn context call resetCalls whole budget shaped
                      (layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                      fieldLayoutsOf owned selected fuel next)
            | _ => false
        | .inc x count _ persistent next =>
            resetCalls && whole && !persistent && decide (count ≤ 0x10000) &&
              decide (count ≤ budget) &&
              checkCoveredJoinsOn context call resetCalls whole (budget - count) shaped layoutsOf
                fieldLayoutsOf (List.replicate count x ++ owned) selected fuel next
        | .dec x count _ persistent knownObjects next =>
            resetCalls && count == 1 && !persistent &&
              knownObjects.all (fun objects => decide (objects < 2 ^ 32)) && owned.elem x &&
              checkCoveredJoinsOn context call resetCalls false budget shaped layoutsOf
                fieldLayoutsOf (owned.erase x)
                (selected.filter fun pair => (owned.erase x).elem pair.1) fuel next
        | _ => false) ||
        (emitsNoJoins context code &&
          bif whole then checkCoveredCases context call budget owned shaped (fuel + 1) code
          else checkCoveredBody context call (fuel + 1) budget owned code)

/-- `checkCoveredJoinsWith context call resetCalls`: `checkCoveredJoinsOn` on all locals
(`whole = true`) with no field layouts. -/
abbrev checkCoveredJoinsWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout)) :
    List FVarId → List (FVarId × CtorInfo) → Nat → Code .impure → Bool :=
  checkCoveredJoinsOn context call resetCalls true budget shaped layoutsOf fun _ => none

/-- `checkCoveredJoins context call`: `checkCoveredJoinsWith` whose reset blocks may have call
`let`s and boxed scalar `let`s (`resetCalls = true`). -/
abbrev checkCoveredJoins (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → List FVarId → (FVarId → Option (List ConstructorLayout)) → List FVarId →
      List (FVarId × CtorInfo) → Nat → Code .impure → Bool :=
  checkCoveredJoinsWith context call true

/-! The soundness theorems below take the premises of `checkCoveredBody_sound`. -/

section Sound

variable
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (calls : CoveredCallsChecked directContext caller signatures call) (finalHeadroom : Nat)

include includes decrementRefinement incrementHeader decrementHeader lets literals constructors
    calls

/-- A reset block that passes `checkResetBlock`, at the premises of `checkCoveredBody_sound`, is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked
indices` with the positions `pending` of `released`, and no unboxed scalar in an object local of
`masked ++ owned`: the constructor `resetReuseHeld` when `resetCalls = true` (else `resetReuse`,
with no call `let`), whose reuse body is `checkCoveredBody_sound` within `budget` less the number of
masked locals and less the cost of the call `let`s, whose constructor and literal `let`s meet
`ResetLets` by `resetLets_sound` (the literal premises are those of `checkCoveredBody_sound`), and
whose steps meet `ResetHeldReady` by `resetHeldSteps_sound`, for every final headroom, frame
and fact. -/
theorem checkResetBlock_sound
    {resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId}
    {indices pending : List Nat}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetBlock directContext call resetCalls budget fuel x owned masked indices pending decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.jp decl next) := by
  unfold checkResetBlock at checked
  split at checked
  · rename_i sw token flag switch params
    split at checked
    rename_i constructorLets masked' indices' owned' afterLets found
    obtain ⟨chain, value⟩ := resetLets_sound found
    split at checked
    · rename_i live cost reuseJoin typeName resultType discriminant alternatives foundCalls
      have callsFound :
          ResetHeldReady certified program runtime directContext caller signatures token.fvarId
              flag.fvarId masked'
              (.jp reuseJoin (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)))
              (masked' ++ owned') afterLets live cost ∧
            (resetCalls = false →
              afterLets = .jp reuseJoin (.cases (.mk typeName resultType discriminant
                ⟨alternatives⟩)) ∧ live = masked' ++ owned' ∧ cost = 0) := by
        cases resetCalls
        · simp only [Bool.cond_false, Prod.mk.injEq] at foundCalls
          obtain ⟨rfl, rfl, rfl⟩ := foundCalls
          exact ⟨.done, fun _ => ⟨rfl, rfl, rfl⟩⟩
        · simp only [Bool.cond_true] at foundCalls
          exact ⟨resetHeldSteps_sound calls foundCalls, fun no => nomatch no⟩
      obtain ⟨callsReady, noCalls⟩ := callsFound
      split at checked
      · rename_i rsw reuseSwitch
        split at checked
        · rename_i z consumed reuseParams arguments
          simp only [Bool.and_eq_true, and_assoc] at checked
          obtain ⟨origin, maskedEq, releasedEq, discriminantEq, typed, nextType, checkType,
            releasedOk, checkOk, tokenOk, flagOk, distinct, target, flagType, reference, scalars,
            slow, allocOk, stored, fast, zOk, within, joins, body⟩ := checked
          simp only [beq_iff_eq] at origin maskedEq releasedEq discriminantEq target
          subst discriminantEq
          have nonzero : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
            simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
          obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
          have spent : finalHeadroom + budget =
              finalHeadroom + (budget - sw.masked.length - cost) + cost + sw.masked.length := by
            have := of_decide_eq_true within
            omega
          have valueReady :
              ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value := by
            have peel : ∀ (decls : List (LetDecl .impure)) (code : Code .impure),
                ReturnTypeReadiness.CodeReady directContext returnType
                    (decls.foldr (fun declaration code => .let declaration code) code) →
                  ReturnTypeReadiness.CodeReady directContext returnType code := by
              intro decls code outer
              induction decls with
              | nil => exact outer
              | cons declaration decls ih =>
                  rw [List.foldr_cons] at outer
                  exact ih outer.letDecl_next
            have peelSteps : ∀ {held : List FVarId} {code : Code .impure} {held' : List FVarId}
                {cost : Nat},
                ResetHeldReady certified program runtime directContext caller signatures
                    token.fvarId flag.fvarId masked'
                    (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
                    held code held' cost →
                  ReturnTypeReadiness.CodeReady directContext returnType code →
                  ReturnTypeReadiness.CodeReady directContext returnType
                    (.jp reuseJoin
                      (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))) := by
              intro held code held' cost steps codeReady
              induction steps with
              | done => exact codeReady
              | call => rename_i ih; exact ih codeReady.letDecl_next
              | boxedScalar => rename_i ih; exact ih codeReady.letDecl_next
              | dec => rename_i ih; exact ih codeReady.decrement_next
              | inc => rename_i ih; exact ih codeReady.increment_next
              | projectionInc => rename_i ih; exact ih codeReady.letDecl_next.increment_next
              | scalarLiteral => rename_i ih; exact ih codeReady.letDecl_next
            have outer := ready.joinPoint_body
            rw [value] at outer
            exact (peelSteps callsReady (peel constructorLets _ outer)).joinPoint_body
          rw [spent]
          have declarationType :
              ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                next = .let declaration rest → declaration.type = ImpureType.uint8 := by
            intro declaration rest same
            rw [same] at nextType
            exact Option.some.inj (CasesLineReady.eq_of_isUInt8 nextType)
          have releasedFresh :
              ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
                ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name := by
            intro pair member
            have test := List.all_eq_true.mp releasedOk pair member
            simp only [Bool.and_eq_true] at test
            exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
          have checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name := by
            intro pair member
            have test := List.all_eq_true.mp releasedOk pair member
            simp only [Bool.and_eq_true] at test
            exact name_ne_of_bne test.2
          have fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1 :=
            fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member)
          have entry :
              ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
                ResetPositions sw.origin sw.released sw.masked indices state ∧
                ObjectLocalsBoxed directContext (sw.masked ++ owned) state := by
            intro state held
            obtain ⟨covered, positions, boxed⟩ := implies state held
            rw [origin, maskedEq]
            exact ⟨covered, positions.of_released (by rw [names, releasedEq]), boxed⟩
          have bodyReady :
              CoveredJoinsReadyWith certified program runtime projectionIds primitives
                directContext returnType caller signatures frame finalHeadroom resetCalls
                (finalHeadroom + (budget - sw.masked.length - cost))
                (CoveredFact frame (z.fvarId :: consumed.foldl List.erase live))
                reuseJoin.value :=
            .cases (extra := fun _ => True)
              (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
                  decrementHeader lets literals constructors calls finalHeadroom valueReady body))
              (emitsNoJoins_sound joins) fun _ held => ⟨held, trivial⟩
          cases resetCalls
          · obtain ⟨rfl, rfl, rfl⟩ := noCalls rfl
            rw [Nat.add_zero]
            exact .resetReuse (owned := owned) (indices := indices)
              (pairs := (masked'.zip indices').filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2)
              switch value chain (fun _ _ _ _ => ⟨literals.2.1, literals.2.2⟩) params typed
              declarationType (CasesLineReady.eq_of_isUInt8 checkType) releasedFresh
              checkReleased (names_ne_of_all checkOk) (names_ne_of_all tokenOk)
              (names_ne_of_all flagOk) (name_ne_of_bne distinct) reuseSwitch target reuseParams
              (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
              (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
              (fun _ member => (List.mem_filter.mp member).1) (List.isPerm_iff.mp stored)
              (List.isPerm_iff.mp fast) (names_ne_of_all zOk) entry bodyReady
          · exact .resetReuseHeld (owned := owned) (indices := indices)
              (pairs := (masked'.zip indices').filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2)
              rfl switch value chain (fun _ _ _ _ => ⟨literals.2.1, literals.2.2⟩) callsReady
              literals.2.1 params typed declarationType
              (CasesLineReady.eq_of_isUInt8 checkType) releasedFresh checkReleased
              (names_ne_of_all checkOk) (names_ne_of_all tokenOk) (names_ne_of_all flagOk)
              (name_ne_of_bne distinct) reuseSwitch target reuseParams
              (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
              (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
              (fun _ member => (List.mem_filter.mp member).1) (List.isPerm_iff.mp stored)
              (List.isPerm_iff.mp fast) (names_ne_of_all zOk) entry bodyReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- A reset block that passes `checkResetNested`, at the premises of `checkCoveredBody_sound`, is
`CoveredJoinsReadyWith … true` from `finalHeadroom + budget` to `finalHeadroom` at every fact that
gives the covered fact of `x :: owned`, the positions `ResetPositions x released masked indices`
with the positions `pending` of `released`, no unboxed scalar in an object local of
`masked ++ owned`, and the layouts of the field locals `ResetFieldsShaped shapes`: the constructor
`resetNested`, with no unboxed scalar in an object local of `masked ++ owned` kept through the
enclosing block, whose reuse body is `checkCoveredBody_sound` within `budget` less one and less the
number of masked locals, for every final headroom, frame and fact. -/
theorem checkResetNested_sound
    {budget fuel : Nat} {x : FVarId} {owned masked : List FVarId} {indices pending : List Nat}
    {shapes : List (FVarId × List ConstructorLayout)}
    {decl : FunDecl .impure} {next : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    {released : List (FVarId × Nat)}
    (names : released.map Prod.snd = pending)
    (implies : ∀ state, fact state → CoveredFact frame (x :: owned) state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed directContext (masked ++ owned) state ∧ ResetFieldsShaped shapes state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.jp decl next))
    (checked :
      checkResetNested directContext call budget fuel x owned masked indices pending shapes decl
        next = true) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom true (finalHeadroom + budget) fact
      (.jp decl next) := by
  unfold checkResetNested at checked
  split at checked
  · rename_i sw token flag read innerDecl innerNext switch params value
    split at checked
    · rename_i index object inner innerToken innerFlag innerReuse innerTypeName innerResultType
        innerDiscriminant innerAlternatives readValue innerSwitch innerParams innerValue
      split at checked
      · rename_i found layouts innerRsw innerZ reuseJoin typeName resultType discriminant
          alternatives foundShape innerReuseSwitch innerReuseParams innerReuseValue
        split at checked
        · rename_i innerConsumed rsw innerArguments reuseSwitch
          split at checked
          · rename_i z consumed reuseParams arguments
            simp only [Bool.and_eq_true, and_assoc] at checked
            obtain ⟨origin, maskedEq, releasedEq, typed, nextType, checkType, releasedOk, checkOk,
              tokenOk, flagOk, distinct, guardedOk, objectEq, readType, sizedOk, positionsOk,
              reorderOk, readOk, readTokenOk, readFlagOk, innerMaskedEq, innerTyped,
              innerNextType, innerCheckType, innerReleasedOk, innerCheckOk, innerTokenOk,
              innerFlagOk, innerDistinct, outerOk, innerDiscriminantEq, innerTarget,
              innerFlagType, innerReference, innerScalars, innerSlow, innerAllocOk, innerStored,
              innerFast, innerZOk, innerReuseOk, innerOwnedAllocOk, innerRestOk, discriminantEq,
              target, flagType, reference, scalars, slow, allocOk, stored, fast, zOk, within,
              joins, body⟩ := checked
            simp only [beq_iff_eq] at origin maskedEq releasedEq objectEq innerMaskedEq
            simp only [beq_iff_eq] at innerDiscriminantEq innerTarget discriminantEq target
            subst objectEq innerDiscriminantEq discriminantEq
            have innerNonzero :
                ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 &&
                  innerRsw.info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true innerReference
            have nonzero : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0) := by
              simpa only [Bool.and_eq_true, and_assoc] using of_decide_eq_true reference
            obtain ⟨innerConsumedArgs, innerConsumedTypes⟩ := objectArguments_sound innerArguments
            obtain ⟨consumedArgs, consumedTypes⟩ := objectArguments_sound arguments
            have spent : finalHeadroom + budget =
                finalHeadroom + (budget - sw.masked.length - 1) + inner.masked.length +
                  sw.masked.length := by
              have := of_decide_eq_true within
              rw [innerMaskedEq, List.length_singleton]
              omega
            have valueReady :
                ReturnTypeReadiness.CodeReady directContext returnType reuseJoin.value := by
              have outer := ready.joinPoint_body
              rw [value] at outer
              have innerReady := outer.letDecl_next.joinPoint_body
              rw [innerValue] at innerReady
              have reuseReady := innerReady.joinPoint_body
              rw [innerReuseValue] at reuseReady
              exact reuseReady.joinPoint_body
            have declarationType :
                ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                  next = .let declaration rest → declaration.type = ImpureType.uint8 := by
              intro declaration rest same
              rw [same] at nextType
              exact Option.some.inj (CasesLineReady.eq_of_isUInt8 nextType)
            have innerDeclarationType :
                ∀ {declaration : LetDecl .impure} {rest : Code .impure},
                  innerNext = .let declaration rest → declaration.type = ImpureType.uint8 := by
              intro declaration rest same
              rw [same] at innerNextType
              exact Option.some.inj (CasesLineReady.eq_of_isUInt8 innerNextType)
            have releasedFresh :
                ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
                  ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name := by
              intro pair member
              have test := List.all_eq_true.mp releasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
            have checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name := by
              intro pair member
              have test := List.all_eq_true.mp releasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact name_ne_of_bne test.2
            have innerReleasedFresh :
                ∀ pair ∈ inner.released, inner.origin.name ≠ pair.1.name ∧
                  ∀ other ∈ inner.masked ++ inner.origin :: (sw.masked ++ owned).erase inner.origin,
                    other.name ≠ pair.1.name := by
              intro pair member
              have test := List.all_eq_true.mp innerReleasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact ⟨name_ne_of_bne test.1.1, names_ne_of_all test.1.2⟩
            have innerCheckReleased : ∀ pair ∈ inner.released, pair.1.name ≠ inner.check.name := by
              intro pair member
              have test := List.all_eq_true.mp innerReleasedOk pair member
              simp only [Bool.and_eq_true] at test
              exact name_ne_of_bne test.2
            have guardedFresh :
                ∀ other ∈ shapes.map Prod.fst ++ (sw.masked ++ owned),
                  other.name ≠ sw.check.name ∧ other.name ≠ token.fvarId.name ∧
                    other.name ≠ flag.fvarId.name ∧
                    ∀ pair ∈ sw.released, other.name ≠ pair.1.name := by
              intro other member
              have test := List.all_eq_true.mp guardedOk other member
              simp only [Bool.and_eq_true, and_assoc] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2.1, name_ne_of_bne test.2.2.1,
                fun pair pairMember =>
                  name_ne_of_bne (List.all_eq_true.mp test.2.2.2 pair pairMember)⟩
            have outerFresh :
                ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
                  other.name ≠ inner.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
                    other.name ≠ innerFlag.fvarId.name ∧
                    ∀ pair ∈ inner.released, other.name ≠ pair.1.name := by
              intro other member
              have test := List.all_eq_true.mp outerOk other member
              simp only [Bool.and_eq_true, and_assoc] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2.1, name_ne_of_bne test.2.2.1,
                fun pair pairMember =>
                  name_ne_of_bne (List.all_eq_true.mp test.2.2.2 pair pairMember)⟩
            have innerReuseFresh :
                ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
                  other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name := by
              intro other member
              have test := List.all_eq_true.mp innerReuseOk other member
              simp only [Bool.and_eq_true] at test
              exact ⟨name_ne_of_bne test.1, name_ne_of_bne test.2⟩
            have member : (inner.origin, layouts) ∈ shapes := by
              have same := List.find?_some foundShape
              simp only [beq_iff_eq] at same
              have found := List.mem_of_find?_eq_some foundShape
              rw [same] at found
              exact found
            have sized : ∀ layout ∈ layouts, layout.objectFields = inner.released.length + 1 :=
              fun layout layoutMember => by
                simpa using List.all_eq_true.mp sizedOk layout layoutMember
            have innerRestKept :
                ∀ id ∈ innerConsumed.foldl List.erase
                    (inner.masked ++ (sw.masked ++ owned).erase inner.origin),
                  id ∈ (sw.masked ++ owned).erase inner.origin :=
              fun id restMember => by simpa using List.all_eq_true.mp innerRestOk id restMember
            have innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1 :=
              fun y member => scalarSlotFits_sound (List.all_eq_true.mp innerScalars y member)
            have fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1 :=
              fun y member => scalarSlotFits_sound (List.all_eq_true.mp scalars y member)
            have entry :
                ∀ state, fact state → CoveredFact frame (sw.origin :: owned) state ∧
                  ResetPositions sw.origin sw.released sw.masked indices state ∧
                  ObjectLocalsBoxed directContext (sw.masked ++ owned) state ∧
                  ResetFieldsShaped shapes state ∧
                  ObjectLocalsBoxed directContext (sw.masked ++ owned) state := by
              intro state held
              obtain ⟨covered, positions, boxed, shaped⟩ := implies state held
              rw [origin, maskedEq]
              exact ⟨covered, positions.of_released (by rw [names, releasedEq]), boxed, shaped,
                boxed⟩
            have bodyReady :
                CoveredJoinsReadyWith certified program runtime projectionIds primitives
                  directContext returnType caller signatures frame finalHeadroom true
                  (finalHeadroom + (budget - sw.masked.length - 1))
                  (CoveredFact frame (z.fvarId :: consumed.foldl List.erase
                    (innerZ.fvarId :: innerConsumed.foldl List.erase
                      (inner.masked ++ (sw.masked ++ owned).erase inner.origin))))
                  reuseJoin.value :=
              .cases (extra := fun _ => True)
                (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
                    decrementHeader lets literals constructors calls finalHeadroom valueReady body))
                (emitsNoJoins_sound joins) fun _ held => ⟨held, trivial⟩
            rw [spent]
            exact .resetNested (shapes := shapes) (boxedLocals := sw.masked ++ owned)
              (owned := owned) (indices := indices) (layouts := layouts)
              (count := inner.released.length + 1)
              (innerOwned := (sw.masked ++ owned).erase inner.origin)
              (innerPairs := (inner.masked.zip [index]).filter fun pair =>
                !(innerRsw.stores.map Prod.fst).contains pair.2)
              (pairs := (sw.masked.zip indices).filter fun pair =>
                !(rsw.stores.map Prod.fst).contains pair.2)
              rfl switch params typed declarationType (CasesLineReady.eq_of_isUInt8 checkType)
              releasedFresh checkReleased (names_ne_of_all checkOk) (names_ne_of_all tokenOk)
              (names_ne_of_all flagOk) (name_ne_of_bne distinct) guardedFresh value readValue
              readType member sized (List.isPerm_iff.mp positionsOk)
              (List.isPerm_iff.mp reorderOk) (fun _ owns => List.mem_of_mem_erase owns)
              (names_ne_of_all readOk) (name_ne_of_bne readTokenOk) (name_ne_of_bne readFlagOk)
              innerSwitch innerMaskedEq innerParams innerTyped innerDeclarationType
              (CasesLineReady.eq_of_isUInt8 innerCheckType) innerReleasedFresh
              innerCheckReleased (names_ne_of_all innerCheckOk) (names_ne_of_all innerTokenOk)
              (names_ne_of_all innerFlagOk) (name_ne_of_bne innerDistinct) outerFresh innerValue
              innerReuseSwitch innerTarget innerReuseParams
              (CasesLineReady.eq_of_isUInt8 innerFlagType) innerNonzero innerFits
              innerConsumedArgs innerConsumedTypes (List.isPerm_iff.mp innerSlow)
              (names_ne_of_all innerAllocOk) (fun _ kept => (List.mem_filter.mp kept).1)
              (List.isPerm_iff.mp innerStored) (List.isPerm_iff.mp innerFast)
              (names_ne_of_all innerZOk) innerReuseFresh (names_ne_of_all innerOwnedAllocOk)
              innerRestKept innerReuseValue reuseSwitch target reuseParams
              (CasesLineReady.eq_of_isUInt8 flagType) nonzero fits consumedArgs consumedTypes
              (List.isPerm_iff.mp slow) (names_ne_of_all allocOk)
              (fun _ kept => (List.mem_filter.mp kept).1) (List.isPerm_iff.mp stored)
              (List.isPerm_iff.mp fast) (names_ne_of_all zOk) entry bodyReady
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- Field reads and a reset block that pass `checkResetPrefix`, at the premises of
`checkCoveredBody_sound`, are `CoveredJoinsReadyWith` from `finalHeadroom + budget` to
`finalHeadroom` at every fact that gives the covered fact of `x :: owned`, the positions
`ResetPositions x released masked indices` with the positions `pending` of `released`, no
unboxed scalar in an object local of `masked ++ owned`, the layouts `ResetFieldsShaped shapes` of
the locals read, and the shape `fields positions` of the value of `x` for the field layouts
`positions` that `fields` gives: each read is the constructor `projection`, whose premise
`factWrite` is `ResetPositions.write_entry` and `ResetFieldsShaped.write_read`, and the block is
`checkResetBlock_sound` or, when `resetCalls = true`, `checkResetNested_sound`, for every final
headroom, frame and fact. -/
theorem checkResetPrefix_sound
    {resetCalls : Bool} {budget fuel : Nat} {x : FVarId} {owned : List FVarId}
    {fields : Option (List (Nat × List ConstructorLayout))} :
    ∀ {shapes : List (FVarId × List ConstructorLayout)} {masked : List FVarId}
      {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state ∧
        ResetFieldsShaped shapes state ∧
        ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
          state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkResetPrefix directContext call resetCalls budget fuel x owned fields shapes masked
          indices pending code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | shapes, masked, indices, pending, .let declaration next, fact, released, names, implies,
      ready, checked => by
      cases pending with
      | nil => simp [checkResetPrefix] at checked
      | cons index pending =>
        simp only [checkResetPrefix, Bool.and_eq_true] at checked
        obtain ⟨⟨⟨⟨valueChecked, objectType⟩, freshChecked⟩, shapesFresh⟩, nextChecked⟩ := checked
        cases released with
        | nil => cases names
        | cons pair released =>
          obtain ⟨pendingName, pairIndex⟩ := pair
          simp only [List.map_cons, List.cons.injEq] at names
          obtain ⟨same, names⟩ := names
          rw [same] at implies
          split at valueChecked
          · rename_i read objectId valueShape
            simp only [Bool.and_eq_true, beq_iff_eq] at valueChecked
            rw [valueChecked.1, valueChecked.2] at valueShape
            refine .projection valueShape objectType ?_
              (checkResetPrefix_sound
                (fact := fun state => CoveredFact frame (x :: owned) state ∧
                  ResetPositions x released (declaration.fvarId :: masked) (index :: indices)
                    state ∧
                  ObjectLocalsBoxed directContext ((declaration.fvarId :: masked) ++ owned) state ∧
                  ResetFieldsShaped (readShapes fields index declaration.fvarId shapes) state ∧
                  ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
                    state.read x = some value → ObjectShape.Holds state.heap (.fields positions)
                      value)
                names (fun _ held => held) ready.letDecl_next nextChecked)
            intro source object result held read projection
            obtain ⟨covered, positions, boxed, shaped, fieldsHeld⟩ := implies source held
            have entry := ResetPositions.write_entry ⟨covered, positions, boxed⟩
              (names_ne_of_all freshChecked) read projection
            have xName : x.name ≠ declaration.fvarId.name :=
              names_ne_of_all freshChecked x (by simp)
            exact ⟨entry.1, entry.2.1, entry.2.2,
              shaped.write_read (names_ne_of_all shapesFresh)
                (fun positions same => fieldsHeld positions same read) projection,
              fun positions same _ xRead => fieldsHeld positions same (by
                rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
          · cases valueChecked
  | _, _, _, _, .jp decl next, _, _, names, implies, ready, checked => by
      simp only [checkResetPrefix, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with blockChecked | ⟨allowed, nestedChecked⟩
      · exact checkResetBlock_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1⟩) ready blockChecked
      · subst allowed
        exact checkResetNested_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready nestedChecked
  | _, _, _, _, .jmp _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .cases _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .return _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .unreach _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .oset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .uset _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .sset _ _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .setTag _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .inc _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .dec _ _ _ _ _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked
  | _, _, _, _, .del _ _, _, _, _, _, _, checked => by simp [checkResetPrefix] at checked

/-- **Soundness of `checkCoveredJoinsOn`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsOn … resetCalls whole` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and `FieldShapes fieldLayoutsOf`
when `whole = true`, and `OwnedJoinsFact` when `whole = false`: with `whole = true`, each body that
emits no join point is `CoveredCasesReady.of_check` at the fact `ObjectsTagged`, which an object
field read keeps (`ObjectsTagged.write_projection`); with `whole = false`, it is
`checkCoveredBody_sound`. Each `cases` is the constructor `objectCases` (its discriminant has object
type, so it holds a constructor value by `ObjectsTagged`, or, with `whole = false`, as a local of
`owned`; each arm at `ScalarJoinsFact.select` or `OwnedJoinsFact.select`; a `switch` only when
`resetCalls = true`), or, when `resetCalls = true`, on a local of type `UInt8` emitted as an `if`,
the constructor `scalarCases` (each arm at the same fact), and the first field read of a reset
local is the constructor `projection`, whose premise `factWrite` is `ResetPositions.write_first`
(its field count by `fieldsSized_sound`, no unboxed scalar in an object local by
`OwnedJoinsFact.objectLocalsBoxed`), before
`checkResetPrefix_sound`; another field read (with `resetCalls = true` and `whole = true`) is the
constructor `projection` too, whose `factWrite` is `ScalarJoinsFact.write_field` and
`FieldShapes.write`. When `resetCalls = true`, a nonpersistent `inc` (with `whole = true`) is the
constructor `increment`, whose `transport` is `ScalarJoinsFact.increment` and
`FieldShapes.shapeStep`, and a nonpersistent single `dec x` with no known object count is the
constructor `decrement`, whose `live` is `DecrementReady.of_cascadeHeap`, and one with a known count
below `2 ^ 32` the constructor `decrementKnown`, whose `live` is `ReleaseReady.of_cascadeHeap`; the
`transport` of both is `OwnedJoinsFact.decrement`, before a body checked with `whole = false`; for
every final headroom, frame and fact. -/
theorem CoveredJoinsReady.of_checkOn
    {resetCalls whole : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state → bif whole then
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state
        else OwnedJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsOn directContext call resetCalls whole budget shaped layoutsOf
          fieldLayoutsOf owned selected fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | _, 0, _, _, _, _, checked => by simp [checkCoveredJoinsOn] at checked
  | selected, fuel + 1, code, fact, implies, ready, checked => by
      have scalars : whole = true → ∀ state, fact state →
          ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
            FieldShapes fieldLayoutsOf state := by
        rintro rfl
        exact implies
      have owns : ∀ state, fact state →
          OwnedJoinsFact directContext primitives frame owned layoutsOf selected state := by
        cases whole
        · exact implies
        · exact fun state held => ScalarJoinsFact.ownedJoinsFact (scalars rfl state held).1
      simp only [checkCoveredJoinsOn, Bool.or_eq_true] at checked
      rcases checked with joinsChecked | leafChecked
      · split at joinsChecked
        · rename_i typeName resultType discriminant alternatives
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at joinsChecked
          rcases joinsChecked with joinsChecked | scalarChecked
          rotate_left
          · obtain ⟨⟨⟨allowed, typeChecked⟩, route⟩, armsChecked⟩ := scalarChecked
            have discriminantType :
                directContext.localType discriminant = some ImpureType.uint8 := by
              split at typeChecked
              · rename_i type lookup
                rw [lookup, eq_of_isConstType typeChecked]
                rfl
              · cases typeChecked
            refine .scalarCases allowed discriminantType (by simpa using route)
              fun alternative member => ?_
            have codeReady :
                ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
              cases ready with
              | cases alternativesReady =>
                cases alternativesReady alternative member with
                | constructor hcode => exact hcode
                | default hcode => exact hcode
            exact CoveredJoinsReady.of_checkOn implies codeReady (armsChecked alternative member)
          obtain ⟨⟨⟨ownsDiscriminant, route⟩, objectChecked⟩, armsChecked⟩ := joinsChecked
          obtain ⟨type, lookup, objectType⟩ := objectTyped_sound objectChecked
          refine .objectCases lookup objectType (fun state _ held read => ?_)
            (fun isSwitch => by simpa [isSwitch] using route) fun alternative member => ?_
          · cases whole
            · exact (owns state held).tagged (by simpa using ownsDiscriminant) read lookup
                objectType
            · exact ObjectsTagged.locals (scalars rfl state held).1.tagged read lookup objectType
          · have codeReady :
                ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
              cases ready with
              | cases alternativesReady =>
                cases alternativesReady alternative member with
                | constructor hcode => exact hcode
                | default hcode => exact hcode
            cases whole
            · exact CoveredJoinsReady.of_checkOn (whole := false)
                (fun state held => OwnedJoinsFact.select (implies state held.1) held.2) codeReady
                (armsChecked alternative member)
            · exact CoveredJoinsReady.of_checkOn (whole := true)
                (fun state held => ⟨(scalars rfl state held.1).1.select held.2,
                  (scalars rfl state held.1).2⟩)
                codeReady (armsChecked alternative member)
        · rename_i declaration next
          split at joinsChecked
          · rename_i index x valueShape
            simp only [Bool.or_eq_true] at joinsChecked
            rcases joinsChecked with joinsChecked | readChecked
            rotate_left
            · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at readChecked
              obtain ⟨⟨⟨⟨⟨⟨-, entire⟩, objectType⟩, fresh⟩, unselected⟩, unclaimed⟩, nextChecked⟩ :=
                readChecked
              subst entire
              exact .projection valueShape objectType
                (fun held read projection =>
                  ⟨(scalars rfl _ held).1.write_field (scalars rfl _ held).2
                    (names_ne_of_all fresh)
                    (fun pair member => name_ne_of_bne (List.all_eq_true.mp unselected pair member))
                    read projection, (scalars rfl _ held).2.write unclaimed⟩)
                (CoveredJoinsReady.of_checkOn (whole := true)
                  (layoutsOf := layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                  (fun _ held => held) ready.letDecl_next nextChecked)
            split at joinsChecked
            · rename_i layouts layoutsEq
              simp only [Bool.and_eq_true, and_assoc] at joinsChecked
              obtain ⟨ownedX, objectType, freshChecked, sizedChecked, positionsChecked,
                prefixChecked⟩ := joinsChecked
              have member : x ∈ owned := by simpa using ownedX
              have names :
                  ((resetPending fuel x next).map fun index => (x, index)).map Prod.snd =
                    resetPending fuel x next := by
                simp [List.map_map, Function.comp_def]
              refine .projection valueShape objectType ?_
                (checkResetPrefix_sound includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors calls finalHeadroom
                  (fact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
                    ResetPositions x ((resetPending fuel x next).map fun index => (x, index))
                      [declaration.fvarId] [index] state ∧
                    ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned.erase x)
                      state ∧
                    ResetFieldsShaped
                      (readShapes (bif whole then fieldLayoutsOf x else none) index
                        declaration.fvarId []) state ∧
                    ∀ positions, (bif whole then fieldLayoutsOf x else none) = some positions →
                      ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value →
                        ObjectShape.Holds state.heap (.fields positions) value)
                  names (fun _ held => held) ready.letDecl_next prefixChecked)
              intro source object result held read projection
              have joins := owns source held
              have fieldsHeld : ∀ positions,
                  (bif whole then fieldLayoutsOf x else none) = some positions →
                    ∀ ⦃value : CertiLean.Runtime.Value⦄, source.read x = some value →
                      ObjectShape.Holds source.heap (.fields positions) value := by
                intro positions claimed
                cases whole
                · cases claimed
                · exact (scalars rfl source held).2 claimed
              have xName : x.name ≠ declaration.fvarId.name :=
                name_ne_of_bne (List.all_eq_true.mp freshChecked x member)
              have first := ResetPositions.write_first (pending := x)
                (pairs := (resetPending fuel x next).map fun index => (x, index))
                ⟨joins.covered.1.perm (List.perm_cons_erase member), joins.covered.2.1,
                  joins.covered.2.2⟩
                (joins.objectLocalsBoxed.subset fun _ kept => List.mem_of_mem_erase kept)
                (fun _ xRead => joins.shapes member layoutsEq xRead)
                (fieldsSized_sound sizedChecked joins.chosen)
                (by simpa [List.map_map, Function.comp_def] using
                  List.isPerm_iff.mp positionsChecked)
                (fun other inList => names_ne_of_all freshChecked other (by
                  rcases List.mem_cons.mp inList with same | inErased
                  · rw [same]
                    exact member
                  · exact List.mem_of_mem_erase inErased))
                read projection
              exact ⟨first.1, first.2.1, first.2.2, ResetFieldsShaped.write_read (shapes := [])
                (fun _ member => nomatch member) (by simp)
                (fun positions same => fieldsHeld positions same read) projection,
                fun positions same _ xRead => fieldsHeld positions same (by
                  rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
            · cases joinsChecked
          · cases joinsChecked
        · rename_i x count check persistent next
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at joinsChecked
          obtain ⟨⟨⟨⟨⟨allowed, entire⟩, notPersistent⟩, small⟩, room⟩, nextChecked⟩ :=
            joinsChecked
          subst entire
          subst notPersistent
          have headroom : finalHeadroom + budget = finalHeadroom + (budget - count) + count := by
            omega
          rw [headroom]
          exact .increment allowed small
            (fun held read step fits => ⟨(scalars rfl _ held).1.increment read step fits,
              (scalars rfl _ held).2.shapeStep (ShapeStep.increment step)⟩)
            (CoveredJoinsReady.of_checkOn (whole := true) (budget := budget - count)
              (owned := List.replicate count x ++ owned) (fun _ held => held)
              (by cases ready; assumption) nextChecked)
        · rename_i x count check persistent knownObjects next
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at joinsChecked
          obtain ⟨⟨⟨⟨⟨allowed, single⟩, notPersistent⟩, fits⟩, ownedX⟩, nextChecked⟩ :=
            joinsChecked
          subst single
          subst notPersistent
          have member : x ∈ owned := by simpa using ownedX
          cases knownObjects with
          | none =>
              exact .decrement allowed
                (fun held => DecrementReady.of_cascadeHeap (owns _ held).covered.1 member
                  (owns _ held).covered.2.1 (owns _ held).covered.2.2)
                (fun held read step => OwnedJoinsFact.decrement (owns _ held) member read step)
                (CoveredJoinsReady.of_checkOn (whole := false) (owned := owned.erase x)
                  (fun _ held => held) (by cases ready; assumption) nextChecked)
          | some objects =>
              exact .decrementKnown allowed (by simpa using fits)
                (fun held read =>
                  CertiLean.Runtime.ReleaseReady.of_cascadeHeap (owns _ held).covered.1 member
                    read (owns _ held).covered.2.1 (owns _ held).covered.2.2)
                (fun held read step => OwnedJoinsFact.decrement (owns _ held) member read step)
                (CoveredJoinsReady.of_checkOn (whole := false) (owned := owned.erase x)
                  (fun _ held => held) (by cases ready; assumption) nextChecked)
        · cases joinsChecked
      · simp only [Bool.and_eq_true] at leafChecked
        obtain ⟨joins, leaf⟩ := leafChecked
        cases whole
        · have leaf : checkCoveredBody directContext call (fuel + 1) budget owned code = true :=
            leaf
          exact .cases (extra := fun _ => True)
            (.covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors calls finalHeadroom ready leaf))
            (emitsNoJoins_sound joins) fun state held => ⟨(owns state held).covered, trivial⟩
        · have leaf : checkCoveredCases directContext call budget owned shaped (fuel + 1) code =
              true := leaf
          exact .cases (extra := ObjectsTagged directContext)
            (CoveredCasesReady.of_check
              (fun _ _ _ _ held read lookup objectType => held.locals read lookup objectType)
              (fun _ _ _ _ _ held projection => held.write_projection projection) includes
              decrementRefinement incrementHeader decrementHeader lets literals constructors calls
              finalHeadroom ready leaf)
            (emitsNoJoins_sound joins) fun state held =>
              ⟨(owns state held).covered, (scalars rfl state held).1.tagged⟩

/-- **Soundness of `checkCoveredJoins`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsWith … resetCalls` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected`: `CoveredJoinsReady.of_checkOn`
at `whole = true` and no field layouts, whose `FieldShapes` holds at every state; for every final
headroom, frame and fact. -/
theorem CoveredJoinsReady.of_check
    {resetCalls : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected
          fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  fun implies => CoveredJoinsReady.of_checkOn includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom (whole := true)
    fun state held => ⟨implies state held, fun _ _ absent => nomatch absent⟩

/-- **Soundness of `checkCoveredJoins` at `JoinsFact`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkCoveredJoinsWith … resetCalls` is
`CoveredJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every fact
that gives `JoinsFact` of `owned`, `layoutsOf` and `selected`: `CoveredJoinsReady.of_check`, as
`JoinsFact` gives `ScalarJoinsFact` (`JoinsFact.scalarJoinsFact`); for every final headroom, frame
and fact. -/
theorem checkCoveredJoins_sound
    {resetCalls : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId} :
    ∀ {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        JoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected
          fuel code = true →
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  fun implies => CoveredJoinsReady.of_check includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom
    fun state held => (implies state held).scalarJoinsFact

/-- A `return x` of a local `x` of `owned` passes `checkCoveredJoins` (through `checkCoveredCases`
and `checkCoveredBody`), for every context, call check, budget, layouts, selected arms and fuel:
an instance of the premise `checked` of `checkCoveredJoins_sound`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x] selected (fuel + 1) (.return x) =
      true := by
  have joins : Direct.emitJoinPoints context (.return x) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn, emitsNoJoins, joins,
    checkCoveredCases, checkCoveredBody]

/-- A nonpersistent `inc x` before a body `next` that passes `checkCoveredJoins` with one more copy
of `x` owned passes it within a budget of one more, for every context, call check, budget, layouts,
owned locals, selected arms, fuel and `next`, through the `inc` clause (its rest may emit join
points, which the other branch, `emitsNoJoins`, rejects): an instance of the premise `checked` of
`CoveredJoinsReady.of_check` at an `inc`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId}
    {selected : List (FVarId × CtorInfo)} {x : FVarId} {next : Code .impure}
    (checked : checkCoveredJoins context call budget shaped layoutsOf (x :: owned) selected fuel
      next = true) :
    checkCoveredJoins context call (budget + 1) shaped layoutsOf owned selected (fuel + 1)
      (.inc x 1 true false next) = true := by
  have rest : checkCoveredJoinsOn context call true true budget shaped layoutsOf (fun _ => none)
      (x :: owned) selected fuel next = true := checked
  simp only [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn]
  simp [rest]

/-- A nonpersistent single `dec x` with no known object count of a local `x` of `owned` before a
body `next` that passes `checkCoveredJoinsOn` with `whole = false` on the other owned locals and the
pairs of `selected` on them passes `checkCoveredJoins`, for every context, call check, budget,
layouts, owned locals, selected arms, fuel and `next`, through the `dec` clause: an instance of the
premise `checked` of `CoveredJoinsReady.of_checkOn` at a `dec`. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {owned : List FVarId}
    {selected : List (FVarId × CtorInfo)} {x : FVarId} {next : Code .impure}
    (checked : checkCoveredJoinsOn context call true false budget shaped layoutsOf (fun _ => none)
      owned (selected.filter fun pair => owned.elem pair.1) fuel next = true) :
    checkCoveredJoins context call budget shaped layoutsOf (x :: owned) selected (fuel + 1)
      (.dec x 1 true false none next) = true := by
  simp only [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn, List.erase_cons_head,
    checked]
  simp

/-- A nonpersistent `dec x` of the first of two owned locals before `return y` of the other passes
`checkCoveredJoins`, for every context, call check, budget, layouts, selected arms and fuel: the
`dec` clause, then `checkCoveredBody` at `whole = false` on `[y]`. An instance of the premise
`checked` of `CoveredJoinsReady.of_checkOn` at a `dec` with no premise left. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x y : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x, y] selected (fuel + 2)
      (.dec x 1 true false none (.return y)) = true := by
  have joins : Direct.emitJoinPoints context (.return y) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn, List.erase_cons_head,
    emitsNoJoins, joins, checkCoveredBody]

/-- A field read `let y := x.0` of object type, into a local `y` with no field layouts, of the
owned local `x` before `return x` passes `checkCoveredJoinsOn` with `resetCalls = true` and
`whole = true`, for every context, call check, budget, layouts, field layouts and fuel, through the
field read clause (the layouts of `x` may be unknown, so the reset branch need not hold): an
instance of the premise `checked` of `CoveredJoinsReady.of_checkOn` at a field read. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {x y : FVarId} {type : Expr} (objectType : Direct.isObjectType type = true)
    (distinct : (x != y) = true) (unclaimed : fieldLayoutsOf y = none) :
    checkCoveredJoinsOn context call true true budget shaped layoutsOf fieldLayoutsOf [x] []
      (fuel + 2) (.let ⟨y, `y, type, .oproj 0 x⟩ (.return x)) = true := by
  have joins : Direct.emitJoinPoints context (.return x) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoinsOn, objectType, distinct, unclaimed, emitsNoJoins, joins,
    checkCoveredCases, checkCoveredBody]

/-- A nonpersistent single `dec x` with the known object count `2` of the first of two owned
locals before `return y` of the other passes `checkCoveredJoins`, for every context, call check,
budget, layouts, selected arms and fuel: the `dec` clause at a known count below `2 ^ 32`, then
`checkCoveredBody` at `whole = false` on `[y]`. An instance of the premise `checked` of
`CoveredJoinsReady.of_checkOn` at a `dec` with a known count. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {x y : FVarId} :
    checkCoveredJoins context call budget shaped layoutsOf [x, y] selected (fuel + 2)
      (.dec x 1 true false (some 2) (.return y)) = true := by
  have joins : Direct.emitJoinPoints context (.return y) = .ok [] := by
    simp only [Direct.emitJoinPoints]; rfl
  simp [checkCoveredJoins, checkCoveredJoinsWith, checkCoveredJoinsOn, List.erase_cons_head,
    emitsNoJoins, joins, checkCoveredBody]

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
