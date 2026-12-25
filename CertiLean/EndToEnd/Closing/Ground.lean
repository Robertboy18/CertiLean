/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Callee
import CertiLean.Program.InitMem.Clight1
import CertiLean.Source.ClosureApplication.Shared

/-!
# The claim of a body that reads statics

A body that reads an ordinary or static `_closed_N` constant (`CalleeBodyReadyAt … pointers`, the
`groundRead` case) loads the global of the constant, so its call refines only in the caller worlds
that place the static table. The global of a constant at IR type `object` or of a `_closed_N`
static holds a pointer to a heap object; the global of a constant at IR type `tobject` holds
either such a pointer or a boxed scalar `lean_box n`. This module states that claim and proves it
for bodies certified at the function map of a list of header links (`Header.ExternLink`), whose
`call` nodes call the linked functions of `lean.h`, and with no names when the list is empty:

* `StaticCallRefines`: `CallRefines` over the primitives whose reads of the table return the
  source value of each name, a tagged scalar or a heap address
  (`Primitives.withWarmCells StaticValues.stored`), for every caller world that places the table
  (`StaticValues.Placed`: the global of each name holds the word related to its value);
* `Closing.Input.CalleeEntryReady.staticLinkedCallRefines`: the claim from a certificate at the
  table and the function map of the links (`CalleeBodyReadyAt.framedLocatedRecursive`, with the
  calls of the linked functions refined by `Closing.Input.CalleeEntryReady.callsRefine_links`),
  through the call at one caller world (`GeneratedCallee.callRun_at`), for every value of each
  name; `Closing.Input.CalleeEntryReady.staticCallRefines` is its instance with no link;
* `GroundCallRefines`: `StaticCallRefines` at heap values: `CallRefines` over the primitives that
  read the table's addresses (`Primitives.withGroundStatics`), for every caller world that places
  the table (`GroundStatics.Placed`); `groundCallRefines_iff` states the equivalence, and
  `Closing.Input.CalleeEntryReady.groundLinkedCallRefines` and
  `Closing.Input.CalleeEntryReady.groundCallRefines` are the instances.

`GroundStatics.placed_avoids_initialMemory` places the table of an LP64 program in its initial
memory, in a world that avoids the pointer globals. The last section states the claim at the
initial memory of the program:

* `GroundInitialRefines`: the initial memory of the program exists, and it places the table at
  valid pointer blocks in a world that avoids them, which relates a source state whose object of
  every static is uncounted to that memory (`AllocationStateRelation`), and from which the call
  refines (`GroundCallRefinesFrom`, the claim at one caller world without the placement
  premises);
* `Closing.Input.CalleeEntryReady.groundInitialRefines`: that claim from a certificate at the
  table whose pointer globals the kernel checks (`Closing.Input.groundReadCheck`);
* `Closing.Input.findSymbol_pointerTarget`: in a world that places such a table in the initial
  memory, the block of the address of each name is the block of the global its pointer global
  points to (`ToClight.pointerTarget?`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed, over the ground statics `statics`:
in the model of the top-half primitives whose calls of the names of `statics` read their static
objects (`Primitives.withGroundStatics statics.staticAddress`) and whose calls of `declaration`
run its body (`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with
arguments of the parameter types of `declaration`, bound in the frame `Source.Model.enter state`,
to `result` in `bodyState` gives the conclusion of a `ClightCallRun` of `function` in
`clightModel program (dispatcher program)` at the projection identifiers `dispatcherIds`, from
`state` to `Source.Model.leave state bodyState` with `result` of the generated type of the result
type of `declaration`, for every caller world in which the table is placed at the `reserved`
blocks (`GroundStatics.Placed`).
-/
def GroundCallRefines (program : CheckedProgram) (statics : GroundStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.Placed program.input reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed, over the statics `statics` with
source values: as `GroundCallRefines`, in the model of the top-half primitives whose calls of the
names of `statics` return their values (`Primitives.withWarmCells statics.stored`: no arguments,
the state unchanged, a persistent value) and whose calls of `declaration` run its body, for every
caller world in which the global of each entry holds a word related to the value of its name, a
tagged scalar or a heap address (`StaticValues.Placed`). `GroundCallRefines` is its instance at
the heap values of the addresses of a `GroundStatics` (`groundCallRefines_iff`).
-/
def StaticCallRefines (program : CheckedProgram) (statics : StaticValues)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.Placed program.input reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/--
`StaticCallRefines` at the placement of the statics at the signatures of the direct context
`context`: the Clight function `function` refines the body `code` of `declaration` with its calls
closed over the statics `statics` with source values, as `StaticCallRefines`, for every caller
world in which the global of each entry holds, at the chunk of the value of its name, a value
related to it, and that value has the IR type of the signature of every function that `context`
gives the name (`StaticValues.PlacedAt`): a word of a `lean_object *` global or a C scalar.
`StaticCallRefines` is its corollary when `context` gives the names only object signatures
(`StaticCallRefinesAt.staticCallRefines`).
-/
def StaticCallRefinesAt (program : CheckedProgram) (context : Direct.Context)
    (statics : StaticValues) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.PlacedAt context program.input reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/-- `StaticCallRefinesAt` gives `StaticCallRefines` when the context `context` gives each name of
the table only functions at an object type (`objects`): a table placed with object values is then
placed at the signatures of `context` (`StaticValues.Placed.placedAt`). -/
theorem StaticCallRefinesAt.staticCallRefines {program : CheckedProgram}
    {context : Direct.Context} {statics : StaticValues} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : StaticCallRefinesAt program context statics function declaration code)
    (objects :
      ∀ entry ∈ statics.pointers, ∀ info, Direct.requireFunction context entry.1 = .ok info →
        Direct.isObjectType info.signature.type = true) :
    StaticCallRefines program statics function declaration code :=
  fun arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation
      reservedValid placed =>
    refines arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation
      reservedValid (placed.placedAt objects)

/-- The read of a ground static at the address `address` is the warm read of the stored value
`.heap address`: both take no arguments, leave the state unchanged and return the address, at
which the heap holds an uncounted object (`State.Persistent` of a heap value). -/
theorem _root_.CertiLean.Runtime.Primitives.withGroundStatics_eq_withWarmCells
    (primitives : CertiLean.Runtime.Primitives)
    (statics : Name → Option CertiLean.Runtime.Address) :
    primitives.withGroundStatics statics =
      primitives.withWarmCells fun name => (statics name).map .heap := by
  have reads : ∀ name arguments state state' result,
      CertiLean.Runtime.GroundStaticRead statics name arguments state state' result ↔
        CertiLean.Runtime.WarmCellRead (fun name => (statics name).map .heap) name arguments
          state state' result := by
    intro name arguments state state' result
    constructor
    · intro read
      cases read with
      | read static lookup uncounted =>
          refine .read (by simp [static]) fun address equal => ?_
          cases equal
          exact ⟨_, lookup, uncounted⟩
    · intro read
      cases read with
      | read stored persistent =>
          obtain ⟨address, static, rfl⟩ := Option.map_eq_some_iff.mp stored
          obtain ⟨object, lookup, uncounted⟩ := persistent address rfl
          exact .read static lookup uncounted
  simp only [CertiLean.Runtime.Primitives.withGroundStatics,
    CertiLean.Runtime.Primitives.withWarmCells, Option.isSome_map]
  congr
  funext name arguments state state' result
  split
  · exact propext (reads name arguments state state' result)
  · rfl

/-- The stored values of the table of a `GroundStatics` with the heap values of its addresses are
the heap values of its static addresses. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.GroundStatics.values_stored
    (statics : GroundStatics) :
    statics.values.stored = fun name => (statics.staticAddress name).map .heap := by
  funext name
  unfold StaticValues.stored GroundStatics.staticAddress GroundStatics.values
  split <;> rfl

/-- `GroundCallRefines` is `StaticCallRefines` at the heap values of the addresses of the table
(`GroundStatics.values`): the primitives are the same
(`Primitives.withGroundStatics_eq_withWarmCells`), and so is the placement
(`GroundStatics.placed_iff`). -/
theorem groundCallRefines_iff {program : CheckedProgram} {statics : GroundStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} :
    GroundCallRefines program statics function declaration code ↔
      StaticCallRefines program statics.values function declaration code := by
  unfold GroundCallRefines StaticCallRefines
  rw [CertiLean.Runtime.Primitives.withGroundStatics_eq_withWarmCells,
    ← GroundStatics.values_stored]
  simp only [GroundStatics.placed_iff]

/--
A body certified over the primitives `primitives` is certified over the primitives
`{ primitives with call := call, applyClosure := applyClosure }`, whose calls are those of
`primitives` at every name outside `replaced` (`other`), when the context of the callee calls no
name of `replaced` as a standard extern (`externs`) and `functions` maps no name of `replaced`
(`unmapped`): the two sets differ only in their calls and in their applications of closures, which
no premise of `CalleeBodyReadyWith` reads, and the premises on the calls are those of
`externCall`, `arrayCall` and `natCall`, at names that the context calls as standard externs, and of
`rowCall`, at names that `functions` maps. `CalleeBodyReadyWith.withCall` and
`CalleeBodyReadyWith.withApplyClosure` are its instances.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withCallApply
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    {drops : Bool}
    {code : Code .impure}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (replaced : Name → Bool)
    (other :
      ∀ name, replaced name = false → ∀ arguments state state' result,
        call name arguments state state' result →
          primitives.call name arguments state state' result)
    (externs :
      ∀ name info cName, replaced name = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, replaced name = true → functions name = none)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops code) :
    CalleeBodyReadyWith certified program runtime projectionIds P
      { primitives with call := call, applyClosure := applyClosure } functions callee counted
      pointers cells tails drops code := by
  induction ready with
  | externCall call notTail parameterTypes variables externCalls resultType _ nextReady =>
      refine .externCall call notTail parameterTypes variables
        (fun arguments state finalState result step => ?_) resultType nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact externCalls _ _ _ _ (other _ replacedName _ _ _ _ step)
  | arrayCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextReady =>
      refine .arrayCall op call named symbol notTail outside
        (fun arguments state finalState result step => ?_) dropped variables resultTyped
        nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact stuck _ _ _ _ (other _ replacedName _ _ _ _ step)
  | box includes header boxing littleEndian valueShape _ next =>
      exact .box includes header ⟨boxing.box, boxing.unbox⟩ littleEndian valueShape next
  | unboxUInt32 projectionIds_eq certificate boxing valueShape declarationType _ next =>
      exact .unboxUInt32 projectionIds_eq certificate ⟨boxing.box, boxing.unbox⟩ valueShape
        declarationType next
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow _ next =>
      exact .unboxNarrow projectionIds_eq certificate ⟨boxing.box, boxing.unbox⟩ valueShape narrow
        next
  | persistentDec decrement _ next =>
      exact .persistentDec ⟨decrement.decrement, decrement.delete⟩ next
  | rowCall call notTail outside variables resultTyped _ nextReady =>
      refine .rowCall call notTail outside variables
        (fun arguments state finalState result step => ?_) nextReady
      cases replacedName : replaced call.name with
      | true => exact nomatch (unmapped _ replacedName).symm.trans call.functionLookup
      | false =>
          rcases step with step | array
          · exact resultTyped _ _ _ _ (.inl (other _ replacedName _ _ _ _ step))
          · exact resultTyped _ _ _ _ (.inr array)
  | checkedDec allowed counted_eq runtime_eq includes release projectionIds_eq objectLayout
      decrement _ next =>
      exact .checkedDec allowed counted_eq runtime_eq includes release projectionIds_eq
        objectLayout ⟨decrement.decrement, decrement.delete⟩ next
  | mixedDec allowed counted_eq runtime_eq includes site helper decrement _ next =>
      exact .mixedDec allowed counted_eq runtime_eq includes site helper
        ⟨decrement.decrement, decrement.delete⟩ next
  | externalDec allowed counted_eq includes header decrement _ next =>
      exact .externalDec allowed counted_eq includes header
        ⟨decrement.decrement, decrement.delete⟩ next
  | apply allowed => exact absurd allowed Bool.false_ne_true
  | natCall op call named symbol notTail outside stuck present variables resultTyped _
      nextReady =>
      refine .natCall op call named symbol notTail outside
        (fun arguments state finalState result step => ?_) present variables resultTyped
        nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact stuck _ _ _ _ (other _ replacedName _ _ _ _ step)
  | presentedPrimitiveCall allowed counted_eq call notTail outside variables semantic _ nextReady =>
      refine .presentedPrimitiveCall allowed counted_eq call notTail outside variables
        { semantic.mono fun arguments state finalState result step => ?_ with } nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact other _ replacedName _ _ _ _ step
  | exactCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextReady =>
      refine .exactCall op call named symbol notTail outside
        (fun arguments state finalState result step => ?_) dropped variables resultTyped
        nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact stuck _ _ _ _ (other _ replacedName _ _ _ _ step)
  | runtimeCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextReady =>
      refine .runtimeCall op call named symbol notTail outside
        (fun arguments state finalState result step => ?_) dropped variables resultTyped
        nextReady
      cases replacedName : replaced call.name with
      | true => exact absurd call.callMode (externs _ _ _ replacedName call.infoRequired)
      | false => exact stuck _ _ _ _ (other _ replacedName _ _ _ _ step)
  | _ =>
      first
        | exact .return _
        | (apply BodyReadyWith.unreachable <;> assumption)
        | (apply BodyReadyWith.erased <;> assumption)
        | (apply BodyReadyWith.scalarConstructor <;> assumption)
        | (apply BodyReadyWith.natural <;> assumption)
        | (apply BodyReadyWith.scalarLiteral <;> assumption)
        | (apply BodyReadyWith.constructor <;> assumption)
        | (apply BodyReadyWith.constructorSetters <;> assumption)
        | (apply BodyReadyWith.projection <;> assumption)
        | (apply BodyReadyWith.call <;> assumption)
        | (apply BodyReadyWith.persistentInc <;> assumption)
        | (apply BodyReadyWith.scalarIf <;> assumption)
        | (apply BodyReadyWith.scalarSwitch <;> assumption)
        | (apply BodyReadyWith.inc <;> assumption)
        | (apply BodyReadyWith.pap <;> assumption)
        | (apply BodyReadyWith.groundRead <;> assumption)
        | (apply BodyReadyWith.onceRead <;> assumption)
        | (apply BodyReadyWith.selfTail <;> assumption)
        | (apply BodyReadyWith.scalarGroundRead <;> assumption)
        | (apply BodyReadyWith.selfTailBuffered <;> assumption)
        | (apply BodyReadyWith.isShared <;> assumption)
        | (apply BodyReadyWith.setTag <;> assumption)
        | (apply BodyReadyWith.objectSet <;> assumption)
        | (apply BodyReadyWith.ordinaryMemberCall <;> assumption)

/--
A body certified over the primitives `primitives` is certified over the primitives
`{ primitives with call := call }`, whose calls are those of `primitives` at every name outside
`replaced` (`other`), when the context of the callee calls no name of `replaced` as a standard
extern (`externs`) and `functions` maps no name of `replaced` (`unmapped`): an instance of
`CalleeBodyReadyWith.withCallApply`. `CalleeBodyReadyWith.withWarmCells` is an instance of it.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withCall
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    {drops : Bool}
    {code : Code .impure}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (replaced : Name → Bool)
    (other :
      ∀ name, replaced name = false → ∀ arguments state state' result,
        call name arguments state state' result →
          primitives.call name arguments state state' result)
    (externs :
      ∀ name info cName, replaced name = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, replaced name = true → functions name = none)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops code) :
    CalleeBodyReadyWith certified program runtime projectionIds P { primitives with call := call }
      functions callee counted pointers cells tails drops code :=
  ready.withCallApply replaced other externs unmapped

/--
A body certified over the primitives `primitives` is certified over the primitives with other
applications of closures: an instance of `CalleeBodyReadyWith.withCallApply`.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withApplyClosure
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    {drops : Bool}
    {code : Code .impure}
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops code) :
    CalleeBodyReadyWith certified program runtime projectionIds P
      (primitives.withApplyClosure applyClosure) functions callee counted pointers cells tails
      drops code :=
  ready.withCallApply (call := primitives.call) (fun _ => false)
    (fun _ _ _ _ _ _ step => step) (fun _ _ _ => nofun) fun _ => nofun

/--
A body certified over the primitives `primitives` is certified over the primitives that read the
warm cells with the stored values `stored` (`Primitives.withWarmCells`), when the context of the
callee calls no name with a stored value as a standard extern (`externs`) and `functions` maps no
name with a stored value (`unmapped`): an instance of `CalleeBodyReadyWith.withCall`.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withWarmCells
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops : Bool}
    {code : Code .impure}
    {stored : Name → Option CertiLean.Runtime.Value}
    (externs :
      ∀ name info cName, (stored name).isSome = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops code) :
    CalleeBodyReadyWith certified program runtime projectionIds P
      (primitives.withWarmCells stored) functions callee counted pointers cells tails drops code :=
  ready.withCall (call := (primitives.withWarmCells stored).call)
    (fun name => (stored name).isSome)
    (fun name other _ _ _ _ step =>
      CertiLean.Runtime.Primitives.withWarmCells_call_other (primitives := primitives)
        (cells := stored) (name := name) (by cases found : stored name <;> simp_all) ▸ step)
    externs unmapped

namespace Closing.Input

variable {input : Input}

/-- The check of a table of statics `pointers` for the declaration of `input`: no name of the
table is the declaration's, and the context of the declaration calls none as a standard extern. -/
def staticTableCheck (input : Input) (pointers : List (Name × Clight.Ident)) : Bool :=
  pointers.all fun entry =>
    entry.1 != input.declaration.name &&
      match Direct.requireFunction input.directContext entry.1 with
      | .ok info =>
          match info.callMode with
          | .standardExtern _ => false
          | _ => true
      | .error _ => true

/-- The check of a table of ground statics `pointers` for the declaration of `input`: the table
passes `staticTableCheck`, the context of the declaration gives each of its names only
functions at an object type, and no parameter of the declaration has the void type
(`nonvoidCheck`), so that its C definition takes every argument. -/
def groundTableCheck (input : Input) (pointers : List (Name × Clight.Ident)) : Bool :=
  input.staticTableCheck pointers &&
    (pointers.all fun entry =>
      match Direct.requireFunction input.directContext entry.1 with
      | .ok info => Direct.isObjectType info.signature.type
      | .error _ => true) &&
    input.nonvoidCheck

/-- `staticTableCheck` is sound: no name of the table is the declaration's, and the context of the
declaration calls none as a standard extern. -/
theorem of_staticTableCheck {pointers : List (Name × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true) :
    (∀ entry ∈ pointers, entry.1 ≠ input.declaration.name) ∧
      ∀ entry ∈ pointers, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName := by
  have entries := List.all_eq_true.mp checked
  refine ⟨fun entry member named => ?_, fun entry member info cName required mode => ?_⟩
  · have := entries entry member
    simp [named] at this
  · have := entries entry member
    rw [required] at this
    simp [mode] at this

/-- A table that passes `groundTableCheck` passes `staticTableCheck`, and the context of the
declaration gives each of its names only functions at an object type. -/
theorem objects_of_groundTableCheck {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true) :
    input.staticTableCheck pointers = true ∧
      ∀ entry ∈ pointers, ∀ info,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          Direct.isObjectType info.signature.type = true := by
  simp only [groundTableCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨static, objects⟩, _⟩ := checked
  refine ⟨static, fun entry member info required => ?_⟩
  have := List.all_eq_true.mp objects entry member
  rw [required] at this
  exact this

/-- A table that passes `groundTableCheck` is a table of a declaration with no parameter of the
void type (`nonvoidCheck`). -/
theorem nonvoid_of_groundTableCheck {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true) :
    ∀ parameter ∈ input.parameters, parameter.type.isVoid = false := by
  simp only [groundTableCheck, Bool.and_eq_true] at checked
  exact nonvoid_of_nonvoidCheck checked.2

/-- `groundTableCheck` is sound: no name of the table is the declaration's, and the context of the
declaration calls none as a standard extern (`of_staticTableCheck`). -/
theorem of_groundTableCheck {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true) :
    (∀ entry ∈ pointers, entry.1 ≠ input.declaration.name) ∧
      ∀ entry ∈ pointers, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName :=
  of_staticTableCheck (objects_of_groundTableCheck checked).1

/--
**The body of a declaration that reads statics and calls header-table functions refines under its
closed calls (compiler IR → C refinement under the premise `StaticValues.PlacedAt` of the caller world).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), and a table `pointers` of statics that passes `staticTableCheck` and
none of whose names is a name of `links` (`apart`), at the runtime
`EndToEnd.dispatcher input.program`, if the body `input.code` is certified at the table over the
generated callee `ready.callee body` of the declaration for the top-half primitives with the
partial applications at the arities of the declaration and the function map of the lookup of
`links` (`CalleeBodyReadyAt`, which `BodyModule.validate_sound` gives for a call table with the
header targets of `links` and the statics `pointers`), then for every source value of each name of
the table, the Clight function `input.function` refines the body over the table with those values
from every caller world that places them at the signatures of the context of the declaration
(`StaticCallRefinesAt`). The certificate holds over the primitives
that read the table (`CalleeBodyReadyWith.withWarmCells`); the body simulation is rooted at the
caller's world, where the table is placed, and the closed calls refine over the lookup of `links`
(`CalleeEntryReady.callsRefine_links`): a linked name has no stored value, so its call is a call of
the source model.
-/
theorem CalleeEntryReady.staticLinkedCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true)
    (apart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers input.code)
    (value : Name → SourceValue) :
    StaticCallRefinesAt input.program input.directContext ⟨pointers, value⟩ input.function
      input.declaration input.code := by
  obtain ⟨own, externs⟩ := of_staticTableCheck checked
  have staticReady := CalleeBodyReadyWith.withWarmCells
    (stored := (StaticValues.mk pointers value).stored) (fun name info cName found => by
      obtain ⟨identifier, member⟩ := StaticValues.exists_mem_of_stored found
      exact externs _ member info cName)
    (fun name found => by
      obtain ⟨identifier, member⟩ := StaticValues.exists_mem_of_stored found
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp apart _ member))
    bodyReady
  have refined := ready.callsRefine_links linked
    (dispatcher input.program) dispatcherIds
    (primitives := (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls [input.declaration])).withWarmCells
        (StaticValues.mk pointers value).stored)
    fun name arguments state finalState result isLinked call => by
      have unplaced : (StaticValues.mk pointers value).stored name = none := by
        cases found : (StaticValues.mk pointers value).stored name with
        | none => rfl
        | some _ =>
          obtain ⟨identifier, member⟩ := StaticValues.exists_mem_of_stored
            (show ((StaticValues.mk pointers value).stored name).isSome = true by rw [found]; rfl)
          have unlinked := List.all_eq_true.mp apart _ member
          rw [Option.isNone_iff_eq_none] at unlinked
          rw [unlinked] at isLinked
          cases isLinked
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unplaced] at call
      exact call
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid placed related casted
  exact (ready.callee body input.program (dispatcher input.program)).callRun_at
    (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
    (fun _ _ rootAllocation extension =>
      (CalleeBodyReadyAt.framedLocatedRecursive (staticValue := value) rfl rfl
        (fun _ _ _ _ _ call => call)
        refined
          (fun _ _ => CallsRefineWith.entries_of_unmapped
            (Header.lookup_eq_none_of_externLinks linked ready.undeclared)
            refined)
        staticReady
        (ready.callee body input.program (dispatcher input.program)).returnTypesReady
        (placed.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
        fun entry member _ _ _ _ call => by
          obtain ⟨name, identifier⟩ := entry
          rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
          · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
              (StaticValues.stored_of_mem member) prim
          · rw [List.mem_singleton] at dMember
            subst dMember
            exact absurd named.symm (own _ member)).on _)
    bound
    (SourceStateTyped.of_bindParams
      (ready.callee body input.program (dispatcher input.program)).parameterTypes typed
      (SourceStateTyped.enter _ state) bound)
    trivial execution relation reservedValid
    (related.nonvoid (bindParams_length_eq_of_some bound)
      (ready.callee body input.program (dispatcher input.program)).parameters_length casted)
    casted

/--
**The body of a declaration that reads statics and calls header-table functions refines under its
closed calls (compiler IR → C refinement under the premise `StaticValues.Placed` of the caller world).**

`CalleeEntryReady.staticLinkedCallRefinesAt` at a table that passes `groundTableCheck`, whose
names the context of the declaration gives only object signatures
(`objects_of_groundTableCheck`): under the premises of that theorem, for every source value of
each name of the table, a tagged scalar or a heap address, the Clight function `input.function`
refines the body over the table with those values (`StaticCallRefines`,
`StaticCallRefinesAt.staticCallRefines`).
-/
theorem CalleeEntryReady.staticLinkedCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (apart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers input.code)
    (value : Name → SourceValue) :
    StaticCallRefines input.program ⟨pointers, value⟩ input.function input.declaration
      input.code :=
  (ready.staticLinkedCallRefinesAt body links linked (objects_of_groundTableCheck checked).1 apart
    bodyReady value).staticCallRefines (objects_of_groundTableCheck checked).2

/--
**The body of a declaration that reads statics refines under its closed calls (compiler IR → C refinement under
the premise `StaticValues.Placed` of the caller world).**

`CalleeEntryReady.staticLinkedCallRefines` with no link: for an input whose `CalleeEntryReady`
holds, the facts `body` of its body (`CalleeBody`) and a table `pointers` of statics that passes
`groundTableCheck`, at the runtime `EndToEnd.dispatcher input.program`, if the body `input.code` is
certified at the table over the generated callee `ready.callee body` of the declaration for the
top-half primitives with the partial applications at the arities of the declaration and the
function map with no names (`CalleeBodyReadyAt`, which `BodyModule.validate_sound` gives for a
call table with no target and the statics `pointers`), then for every source value of each name of
the table, a tagged scalar or a heap address, the Clight function `input.function` refines the body
over the table with those values (`StaticCallRefines`).
-/
theorem CalleeEntryReady.staticCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    (value : Name → SourceValue) :
    StaticCallRefines input.program ⟨pointers, value⟩ input.function input.declaration
      input.code :=
  ready.staticLinkedCallRefines body [] (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    checked (List.all_eq_true.mpr fun _ _ => rfl) bodyReady value

/--
**The body of a declaration that reads statics refines under its closed calls (compiler IR → C refinement under
the premise `StaticValues.PlacedAt` of the caller world).**

`CalleeEntryReady.staticLinkedCallRefinesAt` with no link: for an input whose `CalleeEntryReady`
holds, the facts `body` of its body (`CalleeBody`) and a table `pointers` of statics that passes
`staticTableCheck`, if the body `input.code` is certified at the table as in
`CalleeEntryReady.staticCallRefines`, then for every source value of each name of the table, the
Clight function `input.function` refines the body over the table with those values from every
caller world that places them at the signatures of the context of the declaration
(`StaticCallRefinesAt`).
-/
theorem CalleeEntryReady.staticCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true)
    (bodyReady : CalleeBodyReadyAt input.programCertificate input.program
      (dispatcher input.program) dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])) (fun _ => none)
      (ready.callee body input.program (dispatcher input.program)) false pointers input.code)
    (value : Name → SourceValue) : StaticCallRefinesAt input.program input.directContext
      ⟨pointers, value⟩ input.function input.declaration input.code :=
  ready.staticLinkedCallRefinesAt body [] (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    checked (List.all_eq_true.mpr fun _ _ => rfl) bodyReady value

/--
**The body of a declaration that reads ground statics and calls header-table functions refines
under its closed calls (compiler IR → C refinement under the premise `GroundStatics.Placed` of the caller
world).**

`CalleeEntryReady.staticLinkedCallRefines` at the heap values of the addresses
(`groundCallRefines_iff`): under the premises of that theorem, for every source address of the
names of the table, the Clight function `input.function` refines the body over the table with those
addresses (`GroundCallRefines`).
-/
theorem CalleeEntryReady.groundLinkedCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (apart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers input.code)
    (address : Name → SourceAddress) :
    GroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
      input.code :=
  groundCallRefines_iff.mpr
    (ready.staticLinkedCallRefines body links linked checked apart bodyReady _)

/--
**The body of a declaration that reads ground statics refines under its closed calls (claim level
1 under the premise `GroundStatics.Placed` of the caller world).**

`CalleeEntryReady.staticCallRefines` at the heap values of the addresses
(`groundCallRefines_iff`): under the premises of that theorem, for every source address of the
names of the table, the Clight function `input.function` refines the body over the table with those
addresses (`GroundCallRefines`).
-/
theorem CalleeEntryReady.groundCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    (address : Name → SourceAddress) :
    GroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
      input.code :=
  groundCallRefines_iff.mpr (ready.staticCallRefines body checked bodyReady _)

end Closing.Input

/-!
## The claim at the initial memory of the program

`GroundCallRefines` holds from every caller world that places the ground statics. The program
places them itself: in its initial memory, the pointer global of each static holds the pointer to
its static object (`GroundStatics.placed_avoids_initialMemory`). `GroundInitialRefines` states the
claim at that one caller world, with the placement, the validity of the reserved blocks, the
avoidance of the reserved blocks and the frontier of the world proved, and with a source state in
`AllocationStateRelation` with the world whose object of every static is uncounted
(`GroundStatics.initialSource`, `AllocationStateRelation.ofInitialSource`), so the claim holds
from at least one source state at which the body reads its statics.
`Closing.Input.CalleeEntryReady.groundInitialRefines` proves it for every input whose statics pass
the kernel's check of their pointer globals (`Closing.Input.groundReadCheck`).
-/

/--
`GroundCallRefines` at one caller world: the Clight function `function` of `program` refines the
impure LCNF body `code` of `declaration` with its calls closed over the ground statics `statics`,
as in `GroundCallRefines`, from the world `allocation` with the reserved blocks `reserved` in the
memory `memory`: every terminating run of `code` entered with arguments of the parameter types of
`declaration`, bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, for
every source state `state` in `AllocationStateRelation` with that world and every argument values
that the world relates to the arguments and that are cast to the parameter types of `function`,
gives the conclusion of `GroundCallRefines` from `memory`.
-/
def GroundCallRefinesFrom (program : CheckedProgram) (statics : GroundStatics)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ClightCallReturns program (dispatcher program) dispatcherIds reserved reserved function
          argumentValues caller callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/-- `GroundCallRefines` gives `GroundCallRefinesFrom` at every caller world whose reserved blocks
are valid and that places the statics. -/
theorem GroundCallRefines.from_placed {program : CheckedProgram} {statics : GroundStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : GroundCallRefines program statics function declaration code)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : statics.Placed program.input reserved allocation memory) :
    GroundCallRefinesFrom program statics reserved allocation memory function declaration code :=
  fun arguments state entryState result bodyState typed bound execution argumentValues caller
      callerLocals callerTemps continuation temporary relation related casted =>
    refines arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation valid
      placed related casted

/--
The claim of a body that reads the ground statics `pointers`, at the initial memory of the
program: `program` has an initial memory `memory`, and for some source address of each name of
`pointers` and some world `allocation`, with the pointer blocks of the table as the reserved set,
the table is placed in `memory` (`GroundStatics.Placed`), the pointer blocks are valid blocks of
`memory`, the world avoids them and its frontier is that of `memory`, some source state is in
`AllocationStateRelation` with the world and `memory` and holds an uncounted object at the source
address of every name of `pointers`, and the Clight function `function` refines the body `code`
of `declaration` over the table from that world (`GroundCallRefinesFrom`): for every source state
in `AllocationStateRelation` with the world and every argument values related to the arguments.
-/
def GroundInitialRefines (program : CheckedProgram) (pointers : List (Name × Clight.Ident))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation),
      (GroundStatics.mk pointers address).Placed program.input
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory ∧
        (∀ block, (GroundStatics.mk pointers address).PointerBlock program.input block →
          memory.validBlock block) ∧
        allocation.embedding.Avoids
          ((GroundStatics.mk pointers address).PointerBlock program.input) ∧
        allocation.targetNext = memory.nextBlock ∧
        (∃ state, AllocationStateRelation dispatcherIds
            ((GroundStatics.mk pointers address).PointerBlock program.input) allocation state
            memory ∧
          ∀ entry ∈ pointers, ∃ object, state.heap (address entry.1) = some object ∧
            object.header.references = .uncounted) ∧
        GroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          function declaration code

/-- An LP64 complete-program certificate with the header of `Config.lp64WithFacts inlineClosure`
has an initial memory: by `Program.Certificate.lp64Clight1_initialMemory_exists` for the Clight1
header and `Program.Certificate.lp64_initialMemory_exists` for the inline-closure header. -/
theorem Config.lp64WithFacts_initialMemory_exists (inlineClosure : Bool)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context (Config.lp64WithFacts inlineClosure).header main) :
    ∃ memory, Global.initialMemory certificate.program = some memory := by
  cases inlineClosure with
  | false =>
      exact certificate.lp64Clight1_initialMemory_exists [] (Config.lp64WithFacts false).header_eq
  | true =>
      exact certificate.lp64_initialMemory_exists [] (Config.lp64WithFacts true).header_eq

namespace Closing.Input

variable {input : Input}

/-- The program of every input has an initial memory: by
`Config.lp64WithFacts_initialMemory_exists` when the input is not `filtered`, and otherwise (at
the Clight1 header, `Closing.Input.clight1`) as every definition of `input.header` is one of the
header (`Closing.Input.mem_of_mem_header`), which is initializer-ready
(`Clight1.RuntimeHeader.build_initializersReady`). -/
theorem initialMemory_exists (input : Input) :
    ∃ memory, Global.initialMemory input.program.input = some memory := by
  cases filtered : input.filtered with
  | false =>
      obtain ⟨memory, initial⟩ := Config.lp64WithFacts_initialMemory_exists input.inlineClosure
        (input.valid.definedCertificate (Config.lp64WithFacts input.inlineClosure) input.checks
          (input.kept filtered))
      refine ⟨memory, ?_⟩
      show Global.initialMemory (Program.assembled _ input.header _ _ _) = some memory
      rw [input.header_of_unfiltered filtered]
      exact initial
  | true =>
      have built : Clight1.RuntimeHeader.build LP64ClightContext.context [] =
          .ok (Config.lp64WithFacts input.inlineClosure).header := by
        rw [input.clight1 filtered]
        exact (Config.lp64WithFacts false).header_eq
      exact Global.initialMemory_exists input.programCertificate.program <|
        Global.assemble_initialMemoryReady_of_context LP64ClightContext.context input.header
          input.programCertificate.surfaceUnit input.programCertificate.clight.lowered
          input.programCertificate.strings Config.lp64.main input.programCertificate.program
          (by
            simpa [Program.Certificate.surfaceUnit] using
              input.programCertificate.clight.lower_eq)
          (fun entry member => Clight1.RuntimeHeader.build_initializersReady _ _ _ _ built entry
            (input.mem_of_mem_header member))
          Global.lp64ClightContext_initializersAligned input.programCertificate.assemble_eq

/-- The check of the pointer globals of the ground statics `names` (each name with the C name of
its pointer global) of `input`: no two have the same name, and the pointer global of each holds
the address of a global (`ToClight.pointerTarget?`, among the items of the translation unit of
`input.programCertificate`) that is the pointer global of none of them. -/
noncomputable def groundReadCheck (input : Input) (names : List (Name × String)) : Bool :=
  decide ((names.map Prod.fst).Nodup) &&
    names.all fun entry =>
      match ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 with
      | some target => !(names.map Prod.snd).contains target
      | none => false

/-- `groundReadCheck` is sound: the table of the names with the LP64 identifiers of their C names
has no two entries with the same name, and the identifier of each entry is the source identifier
of a C name whose pointer global holds the address of a global whose source identifier is the
identifier of no entry. -/
theorem of_groundReadCheck {names : List (Name × String)}
    (checked : input.groundReadCheck names = true) :
    ((names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)).map
        Prod.fst).Nodup ∧
      ∀ entry ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
        ∃ cName target, entry.2 = LP64ClightContext.sourceIdentifier cName ∧
          ToClight.pointerTarget? input.programCertificate.surfaceUnit.items cName =
            some target ∧
          ∀ other ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
            other.2 ≠ LP64ClightContext.sourceIdentifier target := by
  simp only [groundReadCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨distinct, reads⟩ := checked
  refine ⟨by rw [List.map_map]; exact distinct, ?_⟩
  intro entry member
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
  have read := reads source sourceMember
  split at read
  · rename_i target found
    refine ⟨source.2, target, rfl, found, ?_⟩
    intro other otherMember same
    obtain ⟨otherSource, otherSourceMember, rfl⟩ := List.mem_map.mp otherMember
    have present : target ∈ names.map Prod.snd :=
      List.mem_map.mpr ⟨otherSource, otherSourceMember,
        LP64ClightContext.sourceIdentifier_injective same⟩
    simp [present] at read
  · cases read

/-- The pointer global of every name of a table that `groundReadCheck` accepts and that is placed
in the initial memory points to the block of the address of the name, which is the block of the
C name it points to (`ToClight.pointerTarget?`). -/
theorem findSymbol_pointerTarget {names : List (Name × String)}
    {memory : Memory.State}
    (initialized : Global.initialMemory input.programCertificate.program = some memory)
    {address : Name → SourceAddress} {reserved : Block → Prop} {allocation : BlockAllocation}
    (placed : (GroundStatics.mk (names.map fun entry =>
        (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address).Placed
      input.programCertificate.program reserved allocation memory)
    (reads : ∀ entry ∈ names.map fun entry =>
        (entry.1, LP64ClightContext.sourceIdentifier entry.2),
      ∃ cName target, entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items cName = some target ∧
        ∀ other ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
          other.2 ≠ LP64ClightContext.sourceIdentifier target) :
    ∀ entry ∈ names, ∃ cTarget,
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some cTarget ∧
      (Global.ofProgram input.programCertificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier cTarget) =
        some (allocation.embedding.toBlock (address entry.1)) := by
  intro entry member
  have tableMember := List.mem_map_of_mem
    (f := fun entry : Name × String => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    member
  obtain ⟨cName, cTarget, identifier_eq, pointer, -⟩ := reads _ tableMember
  cases LP64ClightContext.sourceIdentifier_injective identifier_eq
  obtain ⟨block, targetBlock, symbol, -, targetSymbol, -, load⟩ :=
    input.programCertificate.pointerTarget?_load initialized pointer
  obtain ⟨placedBlock, placedSymbol, -, -, placedLoad⟩ := placed _ tableMember
  cases symbol.symm.trans placedSymbol
  have words := load.symm.trans placedLoad
  injection words with words
  injection words with blocks
  exact ⟨cTarget, pointer, blocks ▸ targetSymbol⟩

/--
**The body of a declaration that reads ground statics refines under its closed calls at the
initial memory of its program (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck`, and the certificate
`bodyReady` of `groundCallRefines`, the program `input.program` has an initial memory in which,
for some source address of each name and some world at the frontier of that memory that avoids
the valid pointer blocks of the table, the table is placed, the source state
`GroundStatics.initialSource` at the source frontier of the world, with the empty text at every
address, is related to that memory and holds an uncounted object at the address of every name
(`AllocationStateRelation.ofInitialSource`), and the Clight function `input.function` refines the
body from that world (`GroundInitialRefines`): `groundCallRefines` at that world, which
`GroundStatics.placed_avoids_initialMemory` gives.
-/
theorem CalleeEntryReady.groundInitialRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) :
    GroundInitialRefines input.program pointers input.function input.declaration input.code := by
  obtain ⟨distinct, reads⟩ := of_groundReadCheck read
  subst table
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, -⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct
      reads
  refine ⟨memory, initialized, address, allocation, placed, valid, avoids, frontier,
    ⟨GroundStatics.initialSource allocation.sourceNext fun _ => "",
      AllocationStateRelation.ofInitialSource avoids frontier _, fun entry member => ?_⟩,
    (ready.groundCallRefines body checked bodyReady address).from_placed valid placed⟩
  obtain ⟨_, _, _, below, _⟩ := placed entry member
  exact ⟨_, GroundStatics.initialSource_heap below, rfl⟩

end Closing.Input

end CertiLean.EndToEnd
