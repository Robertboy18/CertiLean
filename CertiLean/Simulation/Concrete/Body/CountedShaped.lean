/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ShapedValidate
import CertiLean.Simulation.Concrete.Data.ScalarProjLet
import CertiLean.Simulation.Concrete.Heap.CallBelowNext
import CertiLean.Simulation.Concrete.Heap.CountedSteps

/-!
# Bodies with object `cases` and increments, from callers with the counts

`CountedShapedReadyAt … callee pointers cells claims shapes tails leaf code` certifies a body
`code` of the generated function `callee` at the ground statics `pointers` and the once cells
`cells` whose object `cases` read the heap shape that the shape context `shapes` claims for their
discriminant, and whose arms are counted bodies; `CountedShapedReadyOn … callee claims shapes tails
leaf code` is it with no ground static and no once cell, and `CountedShapedReadyWith … callee
shapes tails leaf code` is that at the constructor claims:

* `body`: a body certified by `CalleeBodyReadyWith … true pointers cells tails false`
  (`Body/Ready.lean`) of which the predicate `leaf` holds, which takes the nonpersistent `inc x n`
  with `n ≤ 0x10000` (the constructor `inc`), the partial applications, the ground reads of
  `pointers`, the once reads of `cells` and, at `tails = true`, the self tail calls;
* `objectTag`: a `cases` on a local of object type, lowered to an `if` or a `switch` on
  `lean_obj_tag`, whose discriminant has in `shapes` a shape that implies a shape of which the
  claim predicate holds (`CountedShapedReadyAt`; `CountedShapedReadyWith` at the constructor
  shapes), over the object-tag layer `ObjectTagLayer`, with every arm certified at the witness of
  its alternative (`altShapes`: a constructor arm knows the tag of the discriminant);
* `fieldProjection`: a `let y := x.i` (`oproj`) at an object type, at the projection identifiers
  of the generated-main inline header, whose destination `y` has a shape in `shapes` that the
  shape of the field `i` of `x` implies (`fieldShape`: the tree shape of `x` at a recursive
  position), so that a later `cases` may be on `y`, followed by a certified body.

`CountedShapedReady` is `CountedShapedReadyWith … false (fun _ => True)`, the bodies without self
tail calls.
`CountedShapedReadyAt.countedRecursive` is its framed simulation at the constructor claims on the
source states with the heap-shape invariant `HeapInvariant shapes`, from the entry premise
`CountsReady 0` (every heap object has a count word that encodes its count and is writable), to a
return that keeps `CountsReady 0` (`CountedResultRelation`), when at `tails = true` the self tail
calls restart, the once cells hold typed values that their calls return (`RootFrame.OnceFilled`)
and the ground statics are placed (`StaticValues.PlacedAt`);
`CountedShapedReadyWith.countedRecursive` is it with no ground static and no once cell. The `body`
case is `CalleeBodyReadyWith.countedReturnRecursiveAbove` (`Heap/CountedSteps.lean`),
the `objectTag` case is
`LocatedEntryRelation.framedObjectTagIfJoinsRecursive` or `framedObjectTagSwitchJoinsRecursive`
(`Body/ObjTag.lean`) at empty join points and the entry premise `CountsReady 0`, which the setup
call of `lean_obj_tag` keeps (`CountsReady.keepsPreserveTarget`), each arm on the states in which it
is selected, where the invariant holds under its witness (`heapInvariant_altShapes`), and the
`fieldProjection` case is
`LocatedEntryRelation.projectionLetSimulation` through `LocatedRecursiveWith.letCall`, whose call of
`lean_ctor_get` keeps `CountsReady 0` (`CountsReady.keepsLetAssign`) and whose read keeps the
invariant (`heapInvariant_letPreserves_fieldProjection`).

`CountedShapedCallRefines` is the claim (level 1, refinement): every run of the body from typed
arguments with the parameter shapes of `shapes`, in the
model of the closed calls of the declaration, is a `CountedClightCallRun` of the function at
headroom `0`: a `ClightCallRun` from every caller memory with `CountsReady 0`, to a memory with
`CountsReady 0`. `CountedShapedReady.countedShapedCallRefines` proves it for every program,
runtime, projection identifiers, primitives, shape context and generated callee whose body is
certified with the empty call table.

`BodyModule.validateCountedShapedAtWith objectCases tails leaf` is the validator of these bodies on
a `ShapedWitness` (its `body`, `objectTag` and `value` nodes; a `body` node passes the Boolean leaf
check `leaf` and the body validator over the module with its ground statics and once cells, the
discriminant of an `objectTag` node passes the object check `objectCases` and its arms pass the
validator under the witnesses of their alternatives, `BodyModule.validateCountedShapedAltsAtWith`,
a `value` node is an object projection that passes `checkFieldProjection`).
`BodyModule.validateCountedShapedAtWith_sound` is its soundness at the tables of the module, every
claims predicate `claims` and object check that is sound for `claims`, at the leaf predicate
`leaf · = true`; `BodyModule.validateCountedShapedOnWith` is the validator over the module
without its ground statics and once cells, sound at `CountedShapedReadyOn`
(`BodyModule.validateCountedShapedOnWith_sound`). `BodyModule.validateCountedShapedWith` is that
validator at `checkObjectCases`, sound at the constructor claims
(`BodyModule.validateCountedShapedWith_sound`), `CountedShapedReadyAt.imp` weakens the leaf
predicate, and `BodyModule.validateCountedShaped` is the validator at `tails = false` with the
leaf check `setsGuarded true [] []`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (HeapInvariant ShapeContext ConstructorLayout ObjectShape ParametersShaped ShapeImplies
    fieldShape altShapes)

/-- `CountsReady headroom` is an entry premise kept by target-only activity that preserves every
existing block (`CountsReady.preserveTarget`). -/
theorem CountsReady.keepsPreserveTarget (headroom : Nat) :
    KeepsPreserveTarget (CountsReady headroom) :=
  fun relation extension preservation counts => counts.preserveTarget relation extension preservation

/-- A `let y := x.i` (`oproj`) whose destination has a shape that the shape of the field `i` of `x`
implies (`implied`, `fieldShape`) preserves the heap-shape invariant: the projection keeps the
state and reads a value of that field shape (`Shaped.field`). -/
theorem heapInvariant_letPreserves_fieldProjection {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (implied :
      ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId) = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, read, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
  have fieldShaped :=
    CertiLean.Simulation.Concrete.Heap.Shaped.field (holds.localsShaped read) projection
  have same := CertiLean.Runtime.ObjectProjection.preservesState projection
  subst same
  exact holds.write (CertiLean.Simulation.Concrete.Heap.Shaped.implies implied fieldShaped)

/-- In a state of the heap-shape invariant under `shapes` in which the alternative `alternative`
of a `cases` on `discriminant` is selected (`AltSelected`), the invariant holds under the witness
of that alternative, `altShapes shapes discriminant alternative`: for a constructor alternative
the tag read of the discriminant is the constructor index (`HeapInvariant.narrowed`). -/
theorem heapInvariant_altShapes {primitives : Runtime.Primitives} {shapes : ShapeContext}
    {discriminant : FVarId} {alternative : Alt .impure} {state : Runtime.State}
    (invariant : HeapInvariant shapes state)
    (selected : AltSelected primitives discriminant alternative state) :
    HeapInvariant (altShapes shapes discriminant alternative) state := by
  cases alternative with
  | ctorAlt info code _ =>
      obtain ⟨_, read, tagRead⟩ := selected
      exact invariant.narrowed read tagRead
  | alt => exact invariant
  | default => exact invariant

/--
`CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
pointers cells claims shapes tails leaf code` certifies the body `code` of the generated function
`callee` of the module `P` at the ground statics `pointers` and the once cells `cells`:

* a body certified by `CalleeBodyReadyWith … true pointers cells tails false` of which `leaf`
  holds, the counted bodies, with nonpersistent increments, the ground reads of `pointers`, the
  once reads of `cells` and, at `tails = true`, self tail calls;
* a `cases` on a local of object type, lowered to an `if` or a `switch` on `lean_obj_tag`, whose
  discriminant has in `shapes` a shape that implies a shape `claimed` of which `claims` holds, over
  the object-tag layer `layer` of `program` and `runtime`, with every arm certified at its witness
  `altShapes shapes discriminant alternative` (a constructor arm knows the tag of the
  discriminant, `narrowAt`);
* a `let y := x.i` (`oproj`) at an object type, at the projection identifiers of the
  generated-main inline header, whose destination has a shape that the shape of the field `i` of
  `x` implies (`fieldShape`), followed by a certified body.
-/
inductive CountedShapedReadyAt
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (claims : ObjectShape → Prop) :
    ShapeContext → Bool → (Code .impure → Prop) → Code .impure → Prop where
  | body
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {code : Code .impure}
      (ready :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails false code)
      (lined : leaf code) :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf code
  | objectTag
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      {claimed : ObjectShape}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (claim : claims claimed)
      (shape : ShapeImplies (shapes discriminant) (some claimed) = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CountedShapedReadyAt certified program runtime projectionIds P primitives functions
            callee pointers cells claims (altShapes shapes discriminant alternative) tails leaf
            alternative.getCode) :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | fieldProjection
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (shape : ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId) = true)
      (nextReady :
        CountedShapedReadyAt certified program runtime projectionIds P primitives functions
          callee pointers cells claims shapes tails leaf next) :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf (.let declaration next)

/--
`CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
claims shapes tails leaf code` is `CountedShapedReadyAt … callee [] [] claims shapes tails leaf
code`: the certified bodies with no ground static and no once cell.
-/
abbrev CountedShapedReadyOn
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (claims : ObjectShape → Prop) :
    ShapeContext → Bool → (Code .impure → Prop) → Code .impure → Prop :=
  CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee [] []
    claims

/--
`CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
shapes tails leaf code` is `CountedShapedReadyOn … claims shapes tails leaf code` at the constructor
claims: the discriminant of every object `cases` has in `shapes` a shape that implies a constructor
shape.
-/
abbrev CountedShapedReadyWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext)
    (tails : Bool)
    (leaf : Code .impure → Prop) :
    Code .impure → Prop :=
  CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
    (fun claimed => ∃ layouts, claimed = .constructor layouts) shapes tails leaf

/--
`CountedShapedReady certified program runtime projectionIds P primitives functions callee shapes
code` is `CountedShapedReadyWith … shapes false (fun c => setsGuarded true [] [] c = true) code`: the
counted bodies with object `cases` and no self tail call, whose `body` arms are certified by
`CalleeBodyReadyAt … true []` and pass the setter check.
-/
abbrev CountedShapedReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext) :
    Code .impure → Prop :=
  CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
    shapes false (fun c => Runtime.setsGuarded true [] [] c = true)

/--
`CountedShapedCallRefines program runtime projectionIds primitives shapes function declaration
code`: for every list of arguments `arguments` with the generated types of the parameters of
`declaration` and the parameter shapes `shapes` claims, in the heap of a source state `state`,
every binding `entryState` of the parameters to `arguments` in the
frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of `[declaration]` over `primitives`, give a
`CountedClightCallRun` of `function` at headroom `0` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`: from every caller memory with `CountsReady 0`, to a memory with
`CountsReady 0`.
-/
def CountedShapedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}

namespace CountedShapedReadyAt

/-- A certified body emits no join point outside the arms of its `cases`. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf : Code .impure → Prop} {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | body ready _ => exact CalleeBodyReadyWith.emitJoinPoints_eq ready
  | objectTag => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | fieldProjection _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins

/-- A body certified at the leaf predicate `leaf` is certified at every leaf predicate `leaf'`
that `leaf` implies: the `body` arms keep their certificate. -/
theorem imp
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf leaf' : Code .impure → Prop} (implies : ∀ code, leaf code → leaf' code)
    {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf code) :
    CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
      pointers cells claims shapes tails leaf' code := by
  induction ready with
  | body ready lined => exact .body ready (implies _ lined)
  | objectTag layer discriminantLookup objectType claim shape _ armsReady =>
      exact .objectTag layer discriminantLookup objectType claim shape fun alternative member =>
        armsReady alternative member implies
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextReady =>
      exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape
        (nextReady implies)

/--
**The counted simulation of a certified body with object `cases` at ground statics and once cells,
on the states of the heap-shape invariant.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P`
over `primitives` whose typed calls are counted runs at headroom `0`
(`CountedCallsRefine P functions 0 R`), every body `code` certified by `CountedShapedReadyAt` at
the ground statics `statics.pointers`, the once cells `cells`, the constructor claims and the
shapes `shapes` whose returns have the representation of `returnType` has, in `callee.lowered`
over the primitives with calls `R`, a framed simulation (at the root frame of `reserved`,
`rootMemory` and the default return type) on the source states with `HeapInvariant shapes`, from
every located entry with `CountsReady 0`, to every returned source result, whose result relation
is `FramedResultRelation` at `returnType` of `CountedResultRelation` at headroom `0`, at every
function and execution continuation, entry locals allocated by the function entry of
`callee.lowered.function` (`allocated`), root world and join environment, when for every entry
`(c, type, slot, cell)` of `cells` and source values `value` the value of `c` has the IR type
`type` (`valueTyped`), the cell is filled with it at the root frame for every initializer symbol
(`filled`) and every call of `c` under `R` leaves the state unchanged and returns it
(`onceReads`), the table `statics` is placed at the root frame (`placed`) and every call of the
name of one of its entries under `R` leaves the state unchanged and returns its value
(`staticReads`), and, if `tails = true`, every self tail call restarts at `_start` at every
continuation under `CountsReady 0` at the call (`restarts`, `SelfTailRestartWith`), the
primitives under `R` keep counted objects counted (`keeps`) and every body of which `leaf` holds
passes the setter check (`guarded`). The `body`
case is `CalleeBodyReadyWith.countedReturnRecursiveAbove` at these tables; the `objectTag` case is
`LocatedEntryRelation.framedObjectTagIfJoinsRecursive` or `framedObjectTagSwitchRecursive`; the
`fieldProjection` case is `LocatedEntryRelation.projectionLetSimulation` through
`LocatedRecursiveWith.letCall`.
-/
theorem countedRecursive
    {callee : GeneratedCallee program runtime} {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool}
    {leaf : Code .impure → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        statics.pointers cells (fun claimed => ∃ layouts, claimed = .constructor layouts) shapes
        tails leaf code)
    (keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [CountsReady 0, fun _ _ _ => True]
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime { primitives with call := R } projectionIds
                continuation.callContinuation targetLocals rootAllocation 0))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code (entryPremises := [CountsReady 0]) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | body ready lined =>
      have counted :=
        CalleeBodyReadyWith.countedReturnRecursiveAbove (above := fun _ _ _ => True) (calls := true)
          checkedProgramInput baseContext_eq closed refined.above (fun _ _ => entries.above)
          (by decide)
          (Nat.le_refl 0) (fun _ => rfl) ready (fun _ => keeps) (fun _ => guarded _ lined)
          returnsReady valueTyped filled onceReads placed
          staticReads (fun _ _ => trivial) restarts
          (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (result := result) (bodyState := bodyState)
      intro valid avoids below unreserved _ _ _ _ _ located counts typed _ extension preserved
        execution
      exact counted valid avoids below unreserved located counts trivial typed extension preserved
        execution
  | @objectTag _ _ _ _ _ _ alternatives _ _ layer discriminantLookup objectType claim shape
      armsReady armsRecursive =>
      obtain ⟨_, rfl⟩ := claim
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have keeps : ∀ premise ∈ [CountsReady 0], KeepsPreserveTarget premise := by
        intro premise member
        rcases List.mem_singleton.mp member with rfl
        exact CountsReady.keepsPreserveTarget 0
      cases route : caseAlternativesUseSwitch alternatives with
      | false =>
          exact
            LocatedEntryRelation.framedObjectTagIfJoinsRecursive slice identifier leanObjectType
              compatibility
              (callee.functionNames.objectTagLocalAbsent allocated
                (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
              discriminantLookup objectType
              (.of_shape slice (HeapInvariant.discriminantShape shape)) route
              (by
                intro alternative member _ _ _ _ lowering
                rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
                exact
                  (armsRecursive alternative member (guarded := guarded)
                      (returnsReady := returnsReady.alternative member)
                      (restarts := restarts)).mono_invariant
                    fun _ held => heapInvariant_altShapes held.1 held.2)
              keeps
      | true =>
          exact
            LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive slice identifier
              leanObjectType
              (callee.functionNames.objectTagLocalAbsent allocated
                (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
              discriminantLookup objectType
              (.of_shape slice (HeapInvariant.discriminantShape shape)) route
              (by
                intro alternative member _ _ _ _ lowering armContinuation armCall
                rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
                have arm :=
                  armsRecursive alternative member (executionContinuation := armContinuation)
                    (guarded := guarded) (returnsReady := returnsReady.alternative member)
                    (restarts := restarts)
                rw [armCall] at arm
                exact arm.mono_invariant fun _ held => heapInvariant_altShapes held.1 held.2)
              keeps
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.letCall (primitives := { primitives with call := R })
          (List.mem_singleton_self _)
          (fun premise member => by
            rcases List.mem_singleton.mp member with rfl
            exact CountsReady.keepsLetAssign 0)
          (heapInvariant_letPreserves_fieldProjection valueShape shape)
          (fun located _ sourceTyped sourceExecution nextSimulation =>
            LocatedEntryRelation.projectionLetSimulation certificate composites_eq
              callee.functionNames compatibility valueShape objectType located sourceTyped
              sourceExecution
              fun outcome _ _ valueStep preservation childLocated childTyped nextExecution =>
                nextSimulation outcome valueStep preservation childLocated childTyped
                  nextExecution)
          (nextRecursive (guarded := guarded) (returnsReady := returnsReady.letDecl_next)
            (restarts := restarts))


end CountedShapedReadyAt

namespace CountedShapedReadyWith

/--
**The counted simulation of a certified body with object `cases`, on the states of the heap-shape
invariant**: `CountedShapedReadyAt.countedRecursive` with no ground static and no once cell, for
every body certified by `CountedShapedReadyWith` at the shapes `shapes`, every call relation `R`
contained in the closed calls of `P` whose typed calls are counted runs at headroom `0`, from every
located entry with `CountsReady 0`, when the primitives under `R` keep counted objects counted
(`keeps`), every body of which `leaf` holds passes the setter check (`guarded`) and, if
`tails = true`, every self tail call restarts at `_start` (`restarts`).
-/
theorem countedRecursive
    {callee : GeneratedCallee program runtime} {tails : Bool} {leaf : Code .impure → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {code : Code .impure}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails leaf code)
    (keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [CountsReady 0, fun _ _ _ => True]
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime { primitives with call := R } projectionIds
                continuation.callContinuation targetLocals rootAllocation 0))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code (entryPremises := [CountsReady 0]) :=
  CountedShapedReadyAt.countedRecursive checkedProgramInput baseContext_eq refined entries closed
    (statics := ⟨[], fun _ => .tagged 0⟩) ready keeps guarded returnsReady allocated
    (value := fun _ => .tagged 0)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) restarts

end CountedShapedReadyWith

namespace CountedShapedReady

/--
**The counted simulation of a certified body with object `cases` and no self tail call, on the
states of the heap-shape invariant**: `CountedShapedReadyWith.countedRecursive` at
`tails = false`, where no self tail call restarts, when the primitives under `R` keep counted
objects counted (`keeps`).
-/
theorem countedRecursive
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {code : Code .impure}
    (ready :
      CountedShapedReady certified program runtime projectionIds P primitives functions callee
        shapes code)
    (keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCounted)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code (entryPremises := [CountsReady 0]) :=
  CountedShapedReadyWith.countedRecursive checkedProgramInput baseContext_eq refined entries closed
    ready keeps (fun _ guarded => guarded) returnsReady allocated
    (fun allowed => absurd allowed Bool.false_ne_true)

/--
**The claim of a call-free body with object `cases` and increments (claim level 1).** A body of the
generated function `callee` certified by `CountedShapedReady` for the module `[callee.declaration]`
over `primitives` with the partial applications at its arity and the empty call table (`ready`),
whose primitives keep counted objects counted (`keeps`), refines in the model of its closed calls
from every caller memory with the counts:
`CountedShapedCallRefines` of `callee.lowered.function`. The simulation is `countedRecursive` at the
call relation of the closed-call model, which the closed calls of the module bound because it is
that relation, and whose typed calls are counted runs because no name maps to a Clight function
(`CountedCallsRefine.of_none`); the invariant `HeapInvariant shapes` holds at the entry
(`HeapInvariant.bindParams_enter`), and `CountedClightCallRun.of_countedReturnRecursive` gives the
call.
-/
theorem countedShapedCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      CountedShapedReady certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) (fun _ => none)
        callee shapes callee.code)
    (keeps : (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])).KeepsCounted) :
    CountedShapedCallRefines program runtime projectionIds primitives shapes
      callee.lowered.function callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  refine CountedClightCallRun.of_countedReturnRecursive callee (fact := HeapInvariant shapes)
    (fun _ allocated _ _ _ => ?_) bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (HeapInvariant.bindParams_enter shaped below bound) execution
  intro valid avoids frontier unreserved _ _ _ _ _ located counts holds typed extension preserved
    run
  exact
    ready.countedRecursive checkedProgramInput baseContext_eq
      (R := (primitives.closeCalls [callee.declaration]).call) CountedCallsRefine.of_none
      (fun _ _ _ _ _ _ _ mapped => nomatch mapped) (fun _ _ _ _ _ call => call)
        (keeps.closedCall fun _ _ _ _ _ call => call) callee.returnTypesReady allocated valid avoids
        frontier
      unreserved located counts typed holds extension preserved run

end CountedShapedReady

end

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- `checkFieldProjection shapes declaration`: the value of `declaration` is an object projection
`x.i` (`oproj`) whose field shape (`fieldShape`) implies the shape that `shapes` claims for the
destination. -/
def checkFieldProjection (shapes : ShapeContext) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .oproj index objectId =>
      ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId)
  | _ => false

/- The check holds of the read of the field `1` of a local whose shape is a tree shape with the
recursive position `1`, into a local of the same shape. -/
example (layouts : List ConstructorLayout) (objectId fvarId : FVarId) (binderName : Name)
    (type : Expr) :
    checkFieldProjection (fun _ => some (.tree layouts [1]))
      { fvarId, binderName, type, value := .oproj 1 objectId } = true := by
  simp [checkFieldProjection, fieldShape, ShapeImplies.refl]

mutual

/-- `module.validateCountedShapedAtWith objectCases tails leaf profile layer shapes P callee witness
code`: the witness `witness` matches the body `code`, every `body` node passes the leaf check
`leaf` and `BodyModule.validateAt` at `counted = true` over `module`, with its ground statics and
once cells, or, at `tails = true`, `BodyModule.checkAt` at `counted = true` over `module` with
holes that pass `BodyProfile.checkSelfTails` (the self tail calls), every `objectTag` node is a
`cases` whose discriminant passes the object check `objectCases` at the emitter context of `callee`
and the shape context of the node, with an object-tag layer, whose arms pass the validator under
the witnesses of their alternatives (`BodyModule.validateCountedShapedAltsAtWith` at `altShapes`),
and every `value` node is a `let` that passes `BodyProfile.checkValue` and `checkFieldProjection`.
The other nodes of `ShapedWitness` are rejected. -/
def BodyModule.validateCountedShapedAtWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool
  | .body witness, code =>
      leaf code &&
        (BodyModule.validateAt profile module P callee true witness code ||
          tails &&
            (BodyModule.checkAt profile module P callee true witness code &&
              profile.checkSelfTails callee witness code))
  | .objectTag arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          layer.isSome &&
            objectCases callee.directContext shapes discriminant &&
            BodyModule.validateCountedShapedAltsAtWith objectCases tails leaf profile module layer
              (altShapes shapes discriminant) P callee arms alternatives.toList
      | _ => false
  | .value next, code =>
      match code with
      | .let declaration rest =>
          profile.checkValue declaration && checkFieldProjection shapes declaration &&
            BodyModule.validateCountedShapedAtWith objectCases tails leaf profile module layer
              shapes P callee next rest
      | _ => false
  | .call _ _, _ => false
  | .rc _, _ => false
  termination_by structural witness => witness

/-- `module.validateCountedShapedAltsAtWith objectCases tails leaf profile layer armShapes P callee
arms alternatives`: one witness of `arms` for each alternative of `alternatives`, in order, and
each passes `BodyModule.validateCountedShapedAtWith objectCases tails leaf` under the witness
`armShapes alternative` of its alternative (for the arms of a `cases` on `discriminant`,
`altShapes shapes discriminant`: a constructor alternative knows the tag of `discriminant`,
`narrowAt`). -/
def BodyModule.validateCountedShapedAltsAtWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (armShapes : Alt .impure → ShapeContext) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.validateCountedShapedAtWith objectCases tails leaf profile module layer
          (armShapes alternative) P callee arm alternative.getCode &&
        BodyModule.validateCountedShapedAltsAtWith objectCases tails leaf profile module layer
          armShapes P callee arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

/-- `module.validateCountedShapedOnWith objectCases tails leaf profile layer shapes P callee witness
code`: `BodyModule.validateCountedShapedAtWith` over `module` without its ground statics and once
cells. -/
def BodyModule.validateCountedShapedOnWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool :=
  BodyModule.validateCountedShapedAtWith objectCases tails leaf profile
    { module with statics := [], onces := [] } layer shapes P callee

/-- `module.validateCountedShapedAltsOnWith objectCases tails leaf profile layer armShapes P callee
arms alternatives`: `BodyModule.validateCountedShapedAltsAtWith` over `module` without its ground
statics and once cells. -/
def BodyModule.validateCountedShapedAltsOnWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (armShapes : Alt .impure → ShapeContext) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool :=
  BodyModule.validateCountedShapedAltsAtWith objectCases tails leaf profile
    { module with statics := [], onces := [] } layer armShapes P callee

/-- `module.validateCountedShapedWith tails leaf profile layer shapes P callee witness code`: the
validator of counted bodies whose object `cases` are on discriminants of constructor or tree
shapes, `BodyModule.validateCountedShapedOnWith` at the object check `checkObjectCases`. -/
def BodyModule.validateCountedShapedWith (tails : Bool) (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool :=
  module.validateCountedShapedOnWith checkObjectCases tails leaf profile layer shapes P callee

/-- `module.validateCountedShapedArmsWith tails leaf profile layer shapes P callee arms
alternatives`: one witness of `arms` for each alternative of `alternatives`, in order, and each
passes `BodyModule.validateCountedShapedWith tails leaf` under the same witness `shapes`
(`BodyModule.validateCountedShapedAltsOnWith` at `checkObjectCases` and `fun _ => shapes`). -/
def BodyModule.validateCountedShapedArmsWith (tails : Bool) (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool :=
  BodyModule.validateCountedShapedAltsOnWith checkObjectCases tails leaf profile module layer
    (fun _ => shapes) P callee

/-- `module.validateCountedShaped profile layer shapes P callee witness code`: the validator of
counted bodies with object `cases` and no self tail call,
`BodyModule.validateCountedShapedWith false` with the leaf check `setsGuarded true [] []`. -/
def BodyModule.validateCountedShaped
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool :=
  module.validateCountedShapedWith false (fun c => Runtime.setsGuarded true [] [] c) profile layer
    shapes P callee

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext}

/-- `checkFieldProjection` is sound: a `let` whose value passes `BodyProfile.checkValue` and
`checkFieldProjection`, followed by a body certified at the tables `pointers` and `cells` and the
claims `claims`, is certified there (`fieldProjection`). -/
theorem checkFieldProjection_sound {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf : Code .impure → Prop}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValue declaration = true)
    (held : checkFieldProjection shapes declaration = true)
    (nextReady :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf next) :
    CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
      pointers cells claims shapes tails leaf (.let declaration next) := by
  unfold checkFieldProjection at held
  split at held
  · rename_i valueShape
    simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true, Option.isSome_iff_exists]
      at checked
    obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩, objectType⟩ :=
      checked
    exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType held
      nextReady
  · cases held

mutual

/-- **The soundness of the validator of counted bodies with object `cases` and self tail calls, at
every object check and every table.** For every claims predicate `claims`, object check
`objectCases` that is sound for `claims` at the emitter context of `callee` (`objectSound`: a
discriminant that passes `objectCases` has an object type there, and the shape context implies a
shape `claimed` of it with `claims claimed`), value of `tails`, leaf check `leaf`, profile, call
table `module` (with its ground statics and once cells), object-tag layer, shape context, module
`P`, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateCountedShapedAtWith objectCases tails leaf` certifies `code` at the tables
`module.statics` and `module.cells`, `claims`, `tails` and the leaf predicate `leaf · = true`
(`CountedShapedReadyAt`): a `body` node by
`BodyModule.validateAt_sound` or, at `tails = true`, by `BodyModule.checkAt_sound_selfTails`, an
`objectTag` node by `objectSound` and `BodyModule.validateCountedShapedAltsAtWith_sound`, and a
`value` node by `checkFieldProjection_sound`. -/
theorem BodyModule.validateCountedShapedAtWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {shapes : ShapeContext} {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedShapedAtWith objectCases tails leaf profile layer shapes P callee
          witness code = true →
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        module.statics module.cells claims shapes tails (fun code => leaf code = true) code
  | .body witness, code, checked => by
      simp only [BodyModule.validateCountedShapedAtWith, Bool.or_eq_true, Bool.and_eq_true]
        at checked
      rcases checked with ⟨lined, valid | ⟨tails_eq, valid, tailsChecked⟩⟩
      · exact .body (BodyModule.validateAt_sound (witness := witness) valid) lined
      · subst tails_eq
        exact .body (BodyModule.checkAt_sound_selfTails valid tailsChecked) lined
  | .objectTag arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateCountedShapedAtWith, Bool.and_eq_true] at checked
          obtain ⟨⟨layerSome, objectChecked⟩, armsChecked⟩ := checked
          obtain ⟨objectLayer, _⟩ := Option.isSome_iff_exists.mp layerSome
          obtain ⟨_, _, lookup, objectType, claim, shape⟩ := objectSound objectChecked
          exact .objectTag objectLayer lookup objectType claim shape
            (BodyModule.validateCountedShapedAltsAtWith_sound objectSound arms alternatives
              armsChecked)
      | _ => simp [BodyModule.validateCountedShapedAtWith] at checked
  | .value next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateCountedShapedAtWith, Bool.and_eq_true] at checked
          obtain ⟨⟨valueChecked, shapeChecked⟩, nextChecked⟩ := checked
          exact checkFieldProjection_sound valueChecked shapeChecked
            (BodyModule.validateCountedShapedAtWith_sound objectSound next rest nextChecked)
      | _ => simp [BodyModule.validateCountedShapedAtWith] at checked
  | .call _ _, _, checked => by simp [BodyModule.validateCountedShapedAtWith] at checked
  | .rc _, _, checked => by simp [BodyModule.validateCountedShapedAtWith] at checked
  termination_by structural witness => witness

/-- `BodyModule.validateCountedShapedAltsAtWith objectCases tails leaf` is sound at an object check
`objectCases` that is sound for `claims`: alternatives that pass the check against the witnesses
`arms` under the witnesses `armShapes` have bodies certified at the tables `module.statics` and
`module.cells`, `claims`, their witnesses `armShapes alternative`, `tails` and
`leaf · = true`. -/
theorem BodyModule.validateCountedShapedAltsAtWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {armShapes : Alt .impure → ShapeContext} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateCountedShapedAltsAtWith objectCases tails leaf profile layer armShapes P
          callee arms alternatives = true →
      ∀ alternative ∈ alternatives,
        CountedShapedReadyAt certified program runtime projectionIds P primitives functions
          callee module.statics module.cells claims (armShapes alternative) tails
          (fun code => leaf code = true) alternative.getCode
  | [], [], _ => fun _ member => nomatch member
  | [], _ :: _, checked => by simp [BodyModule.validateCountedShapedAltsAtWith] at checked
  | _ :: _, [], checked => by simp [BodyModule.validateCountedShapedAltsAtWith] at checked
  | arm :: arms, first :: alternatives, checked => by
      simp only [BodyModule.validateCountedShapedAltsAtWith, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact BodyModule.validateCountedShapedAtWith_sound objectSound arm alternative.getCode
          checked.1
      · exact BodyModule.validateCountedShapedAltsAtWith_sound objectSound arms alternatives
          checked.2 alternative member
  termination_by structural arms => arms

end

/-- **The soundness of the validator of counted bodies with object `cases` and self tail calls, at
every object check** (`BodyModule.validateCountedShapedAtWith_sound` over the module without its
ground statics and once cells): a witness that passes
`BodyModule.validateCountedShapedOnWith objectCases tails leaf` at an object check `objectCases`
that is sound for `claims` certifies `code` at `claims`, `tails` and the leaf predicate
`leaf · = true` (`CountedShapedReadyOn`). -/
theorem BodyModule.validateCountedShapedOnWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {shapes : ShapeContext} {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedShapedOnWith objectCases tails leaf profile layer shapes P callee
          witness code = true →
      CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
        claims shapes tails (fun code => leaf code = true) code :=
  BodyModule.validateCountedShapedAtWith_sound
    (module := { module with statics := [], onces := [] }) objectSound

/-- `BodyModule.validateCountedShapedAltsOnWith objectCases tails leaf` is sound at an object check
`objectCases` that is sound for `claims` (`BodyModule.validateCountedShapedAltsAtWith_sound` over
the module without its ground statics and once cells): alternatives that pass the check against
the witnesses `arms` under the witnesses `armShapes` have bodies certified at `claims`, their
witnesses `armShapes alternative`, `tails` and `leaf · = true`. -/
theorem BodyModule.validateCountedShapedAltsOnWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {armShapes : Alt .impure → ShapeContext} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateCountedShapedAltsOnWith objectCases tails leaf profile layer armShapes P
          callee arms alternatives = true →
      ∀ alternative ∈ alternatives,
        CountedShapedReadyOn certified program runtime projectionIds P primitives functions
          callee claims (armShapes alternative) tails (fun code => leaf code = true)
          alternative.getCode :=
  BodyModule.validateCountedShapedAltsAtWith_sound
    (module := { module with statics := [], onces := [] }) objectSound


/-- `checkObjectCases` is sound for the constructor claims of `CountedShapedReadyWith`: a
discriminant that passes it has an object type in `directContext`, and the shape context implies a
constructor shape of it (`checkObjectCases_sound`). -/
theorem checkObjectCases_sound_claims {directContext : Direct.Context} {shapes : ShapeContext}
    {discriminant : FVarId}
    (checked : checkObjectCases directContext shapes discriminant = true) :
    ∃ (discriminantType : Expr) (claimed : ObjectShape),
      directContext.localType discriminant = some discriminantType ∧
        Direct.isObjectType discriminantType = true ∧
        (∃ layouts, claimed = .constructor layouts) ∧
        ShapeImplies (shapes discriminant) (some claimed) = true :=
  have ⟨discriminantType, _, lookup, objectType, shape⟩ := checkObjectCases_sound checked
  ⟨discriminantType, _, lookup, objectType, ⟨_, rfl⟩, shape⟩

/-- **The soundness of the validator of counted bodies with object `cases` and self tail calls.**
For every value of `tails`, leaf check `leaf`, profile, call table, object-tag layer, shape
context, module `P`, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateCountedShapedWith tails leaf` certifies `code` at `tails` and the leaf
predicate `leaf · = true` (`CountedShapedReadyWith`): `BodyModule.validateCountedShapedOnWith_sound`
at `checkObjectCases` (`checkObjectCases_sound_claims`). -/
theorem BodyModule.validateCountedShapedWith_sound {shapes : ShapeContext} {tails : Bool}
    {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedShapedWith tails leaf profile layer shapes P callee witness code =
          true →
      CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (fun code => leaf code = true) code :=
  BodyModule.validateCountedShapedOnWith_sound checkObjectCases_sound_claims

/-- `BodyModule.validateCountedShapedArmsWith tails leaf` is sound: alternatives that pass the
check against the witnesses `arms` have bodies certified at `tails` and `leaf · = true`
(`BodyModule.validateCountedShapedAltsOnWith_sound` at `checkObjectCases` and `fun _ => shapes`). -/
theorem BodyModule.validateCountedShapedArmsWith_sound {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateCountedShapedArmsWith tails leaf profile layer shapes P callee arms
          alternatives = true →
      ∀ alternative ∈ alternatives,
        CountedShapedReadyWith certified program runtime projectionIds P primitives functions
          callee shapes tails (fun code => leaf code = true) alternative.getCode :=
  BodyModule.validateCountedShapedAltsOnWith_sound (armShapes := fun _ => shapes)
    checkObjectCases_sound_claims

/-- **The soundness of the validator of counted bodies with object `cases`.** For every profile,
call table, object-tag layer, shape context, module `P`, generated callee `callee` and body
`code`, a witness that passes `BodyModule.validateCountedShaped` certifies `code`
(`CountedShapedReady`): `BodyModule.validateCountedShapedWith_sound` at `tails = false` and the
leaf check `setsGuarded true [] []`. -/
theorem BodyModule.validateCountedShaped_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedShaped profile layer shapes P callee witness code = true →
      CountedShapedReady certified program runtime projectionIds P primitives functions callee
        shapes code := fun witness code checked =>
  BodyModule.validateCountedShapedWith_sound witness code checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
