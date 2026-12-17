/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureStaticReached
import CertiLean.EndToEnd.Closing.CountedContractReached
import CertiLean.Runtime.Contract.DropsOnceModule

/-!
# The counted drops claims with table reads at memories reached from a world with statics

The claims of the modules with checked drops whose callers meet a premise `warm` at their reserved
blocks (`CountedDropsWarmModuleCallRefinesOn pre`, the form of the modules that read a table of
ground statics or once cells: `CountedDropsTablesModuleCallRefines`, its arithmetic and marked
forms) conclude a `ClightCallRunAtWarm` under `WithCounts 0 (MpzTied ghost entry)`, for every
entry world and entry heap. A memory reached from an initial world with statics by emitted closure
placements, constructor objects and stores into the reserved blocks (`ClosureStaticReached`) has a
source heap of ground strings,
constructor objects and closures only, so with the entry world the caller's world and the entry
heap the caller's heap every caller condition but `warm` holds there:

* `ClosureStaticReached.payload_ne`: no object of a reached source heap has a payload that differs
  from every ground string, constructor and closure payload;
* `ClosureStaticReached.mpzTied`: every ghost ties a reached source state (no MPZ object);
* `CountedStaticReachedRuns`: the run from every reached memory that meets `warm` at its reserved
  blocks, with no other premise on that memory;
* `CountedStaticReachedRuns.of_drops`: every `CountedDropsWarmModuleCallRefinesOn pre` gives it,
  under the premise `pre` of the claim on its arguments; `CountedStaticReachedRuns.of_dropsAt`:
  the same at `CountedDropsWarmModuleCallRefinesAtPrims` (`pre = countedBigArguments P`).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **Reached source heaps hold ground strings, constructor objects and closures only.** In every
source state reached from an initial world with statics by emitted closure placements, constructor
objects and stores into the reserved blocks (`ClosureStaticReached`), no object of the heap has the
payload `payload` when no ground string object (`HeapObject.groundString`), no constructor object of
a constructor static (`constructorStaticObject`), no closure and no constructor object has it: the
objects of the initial world are ground strings and constructor statics
(`GroundValueInitialWorld.payload_ne`), each placement allocates one closure or one constructor
object, and a store keeps the heap. For every program, code map, reserved set and payload. -/
theorem ClosureStaticReached.payload_ne {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    {payload : CertiLean.Runtime.Payload}
    (string : ∀ text, (CertiLean.Runtime.HeapObject.groundString text).payload ≠ payload)
    (constructorStatic : ∀ address tag fields,
      (constructorStaticObject address tag fields).payload ≠ payload)
    (closure : ∀ function arity fixedArgs,
      CertiLean.Runtime.Payload.closure function arity fixedArgs ≠ payload)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      CertiLean.Runtime.Payload.constructor objectFields usizeFields scalarBytes ≠ payload) :
    ∀ address object, state.heap address = some object → object.payload ≠ payload := by
  induction reached with
  | initial _ world _ =>
      intro source object lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
          cases lookup
          exact world.payload_ne string (constructorStatic _) source below
      · cases lookup
  | @place allocation state _ _ _ function arity fixedArgs _ _ _ _ _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        exact closure _ _ _
      · simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh] at lookup
        exact heap address object lookup
  | @construct allocation state _ _ info fields _ _ _ _ _ _ _ _ heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_self,
          Option.some.injEq] at lookup
        subst lookup
        exact constructor _ _ _
      · simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        exact heap address object lookup
  | store _ _ _ heap => exact heap

/-- **Every ghost ties a source state reached from a world with statics.** At every world, source
state and memory reached from an initial world with statics (`ClosureStaticReached`), every ghost
meets `MpzTied` with the world as the entry world: the source heap holds no MPZ object
(`ClosureStaticReached.payload_ne`). For every program, code map, reserved set and ghost. -/
theorem ClosureStaticReached.mpzTied {program : CheckedProgram} {code : Name → Value}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (ghost : MpzGhost) :
    MpzTied ghost allocation allocation state memory :=
  ⟨BlockAllocation.Extends.refl allocation, fun address object _ _ lookup payload =>
    (reached.payload_ne (fun _ same => by cases same) (fun _ _ _ same => by cases same)
      (fun _ _ _ same => by cases same) (fun _ _ _ same => by cases same) address object lookup
      payload).elim⟩

/--
`CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
declaration code pre`: every terminating run of `code` in the model of `primitives`, entered with
arguments `arguments` of the parameter types of `declaration` that meet `pre arguments state`,
bound in the frame `Source.Model.enter state`, to `result` in `bodyState` gives the Clight call of
`function` in the model of the runtime `runtime allocation state.heap`, from the Clight arguments
`entries arguments`, from every code map, reserved set `reserved`, world and memory reached from
an initial world with statics at the reserved blocks `reserved` (`ClosureStaticReached`)
that meet `warm` at `reserved`, with argument values related to the Clight arguments and cast to
the parameter types, at every caller frame: it steps back to the caller with the result in the
temporary, in a world extending the caller's whose final memory keeps the `reserved` blocks and
is related to `Source.Model.leave state bodyState` at `reserved` (`AllocationStateRelation` at
`projectionIds`), with the result value related to `result` of the generated type of the result
type of `declaration`. Its premise on the caller's memory is that the memory is reached
(`ClosureStaticReached`): the counts, the tie and the relation of the caller's memory are derived
for those construction histories, not assumed.
-/
def CountedStaticReachedRuns (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre arguments state →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    ∀ (codeMap : Name → Value) (reserved : Block → Prop) (allocation : BlockAllocation)
      (memory : Memory.State) (argumentValues : List Value),
      ClosureStaticReached program codeMap reserved allocation state memory →
      warm reserved allocation memory →
      allocation.ArgumentsRelation (entries arguments) argumentValues →
      ArgumentsCasted program (runtime allocation state.heap) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (runtime allocation state.heap)))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (runtime allocation state.heap)))
        (continuation : ClightSemantics.Continuation
          (clightModel program (runtime allocation state.heap)))
        (temporary : Clight.Ident),
        ∃ resultValue finalMemory finalAllocation traces,
          ClightSemantics.Steps (clightModel program (runtime allocation state.heap))
            (Clight1FunctionEntry program (runtime allocation state.heap))
            (.calling (.internal function) argumentValues
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary resultValue) finalMemory) ∧
          allocation.Extends finalAllocation ∧
          memory.PreservesReservedBlocks reserved finalMemory ∧
          AllocationStateRelation projectionIds reserved finalAllocation
            (Source.Model.leave state bodyState) finalMemory ∧
          finalAllocation.ValueRelation result resultValue ∧
          GeneratedValueType result declaration.type

/-- **The counted drops claims with a caller premise at memories reached from a world with
statics.** `CountedDropsWarmModuleCallRefinesOn pre primitives base ghostOf` at the caller premise
`warm` gives `CountedStaticReachedRuns` at the runtime map of the layer of the headed ghost
(`ContractLayer.extend (base g) g` at `g = (ghostOf entry entryHeap).headed`), in the model
`primitives.closeCalls P`, from the arguments of the parameters that are not void, at the caller
premise `warm` and under the premise of the claim on its arguments (`pre declaration.name`): at a
reached memory, with the entry world the caller's world and the entry heap the caller's heap,
`ClosureStaticReached.ready` gives the relation at the reserved blocks, `CountsReady 0` and the
validity of the reserved blocks, and `ClosureStaticReached.mpzTied` the tie. For every premise,
source primitives, runtime, ghost map, program, projection identifiers, caller premise, module,
function and body. -/
theorem CountedStaticReachedRuns.of_drops
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedDropsWarmModuleCallRefinesOn pre primitives base ghostOf program
      projectionIds warm P function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList) warm
      function declaration code (pre declaration.name) := by
  intro arguments state entryState result bodyState typed premise bound execution codeMap reserved
    allocation memory argumentValues reached held related casted caller callerLocals callerTemps
    continuation temporary
  obtain ⟨⟨relation, counts, -⟩, valid⟩ := reached.ready projectionIds
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, -,
      value, resultTyped⟩ :=
    refines allocation state.heap arguments state entryState result bodyState typed premise bound
      execution reserved allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary relation ⟨counts, reached.mpzTied _⟩ valid held related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, value,
    resultTyped⟩

/-- **The counted drops claims at the big-number premise at memories reached from a world with
statics.** `CountedDropsWarmModuleCallRefinesAtPrims` (the claim of `CountedDropsTablesModuleCall
Refines` and its arithmetic forms) gives `CountedStaticReachedRuns` under the premise
`countedBigArguments P declaration.name` (`CountedStaticReachedRuns.of_drops`). For every source
primitives, runtime, ghost map, program, projection identifiers, caller premise, module, function
and body. -/
theorem CountedStaticReachedRuns.of_dropsAt {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedDropsWarmModuleCallRefinesAtPrims primitives base ghostOf program
      projectionIds warm P function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList) warm
      function declaration code (countedBigArguments P declaration.name) :=
  CountedStaticReachedRuns.of_drops (pre := countedBigArguments P) refines

/-- **A static reached claim of a body that drops and passes no parameter has no premise on its
arguments.** `CountedStaticReachedRuns` at the premise `countedBigArguments P name` gives
`CountedStaticReachedRuns` at the premise `True` when `bigArgumentsFree P name` holds
(`countedBigArguments_of_free`). -/
theorem CountedStaticReachedRuns.of_free {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {P : List (Decl .impure)} {name : Name}
    (runs : CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code (countedBigArguments P name))
    (free : bigArgumentsFree P name = true) :
    CountedStaticReachedRuns program runtime projectionIds primitives entries warm function
      declaration code fun _ _ => True :=
  fun arguments state entryState result bodyState typed _ =>
    runs arguments state entryState result bodyState typed
      (countedBigArguments_of_free free arguments state)

end CertiLean.EndToEnd
