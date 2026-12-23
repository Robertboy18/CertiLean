/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureReached
import CertiLean.EndToEnd.Closing.CountedReached
import CertiLean.Runtime.Contract.BigSizeToInt
import CertiLean.Runtime.Contract.CountedDropsModule
import CertiLean.Runtime.Contract.FieldsModule
import CertiLean.Runtime.Contract.SourceBig
import CertiLean.Tactic.Certify.ReleasedModule

/-!
# The counted contract claims at reached memories

The counted contract claims (`CountedContractCallRefines`, `CountedNatArithCallRefines`,
`CountedIntArithCallRefines`, `CountedNatAbsCallRefines` and the module claims
`CountedContractModuleCallRefinesOver base`, with their header forms), the claims of the modules
with checked drops (`CountedDropsModuleCallRefinesAtPrims` and its instances), of the modules with
projected parameter fields (`ContractModuleCallRefinesOn` and its instances
`DeepSetsContractModuleCallRefinesOver`) and of the modules with reads of the `Array` table
(`CountedContractArrayModuleCallRefinesOver`) conclude a `ClightCallRunAt` under
`WithCounts 0 (tie entry entryHeap)` at the runtime `runtime entry entryHeap`, for every entry
world and entry heap, where the tie is `MpzTied` at a ghost of the entry, with the read tie of the
array route (`ArrayCall.ReadTie`) for the `Array` claims. A memory reached from the initial memory
by emitted closure placements and constructor objects (`ClosureEntryReached`) has a source heap of
closures and constructor objects only (`ClosureEntryReached.payload_placed`): it holds no MPZ,
array, string or thunk object. So with the entry world the caller's world and the entry heap the
caller's heap both caller conditions hold there: the counts by `ClosureEntryReached.ready`, the tie
at every ghost by `ClosureEntryReached.mpzTied` and the read tie at every count by
`ClosureEntryReached.routeTieAt`. Each such claim gives `CountedReachedRuns` at the runtime map
`runtime`, the run from every reached memory, where the caller conditions are derived for
those construction histories, not assumed (`CountedReachedRuns.of_good`, for every caller
condition that holds at every reached memory, runtime map, program and function, and its
corollary `CountedReachedRuns.of_tied` for the conditions `WithCounts 0 tie`):

* `CountedReachedRuns.of_contract`: the counted contract claims, at the ghost
  `MpzGhost.withWord`, from the source arguments themselves and with no premise on them;
* `CountedReachedRuns.of_drops`: the claims of the modules with checked drops, at the headed ghost,
  from the arguments of the parameters that are not void and under the premise of the claim on its
  arguments, `countedBigArguments`;
* `CountedReachedRuns.of_fields`: the claims `ContractModuleCallRefinesOn pre` (the modules with
  projected parameter fields at `pre = deepSetsArguments P sets.deep`), likewise under the
  premise `pre`;
* `CountedReachedRuns.of_array`: the claims of the modules with reads of the `Array` table, at the
  headed ghost of `MpzGhost.withMalloc`, from the source arguments themselves and under the premise
  `countedBigArgumentsAt` at the marking of the claim;
* `CountedReachedRuns.of_released`: the claims of the modules that release owned objects of any
  kind, from the arguments of the parameters that are not void and with no premise on them: the tie
  of the releases holds at every reached memory (`ClosureEntryReached.releasedTie`);
* `CountedReachedRuns.of_reps`, `CountedReachedRuns.of_repsNil`: each of these claims from values of
  the source types that imply its premise, and with no premise at no source type.

A reached source heap holds no MPZ object, so there the arguments that `countedBigArguments` asks
to be big numbers (`State.BigAt`) are scalars or addresses below the frontier that hold no object.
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
open CertiLean.Tactic.Certify.ArrayCall (ReadTie RouteTieAt StringsDefined)

/-- **Reached source heaps hold closures and constructor objects only.** In every source state
reached from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached`), every object of the heap has a closure or a constructor payload: the
initial world has no static, so its source heap is empty, and each step allocates one closure
(`HeapObject.initialClosure`) or one constructor object (`HeapObject.initialConstructor`). A placed
closure has fewer than `2 ^ 16` fixed arguments. For every program and code map. -/
theorem ClosureEntryReached.payload_fits {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    ∀ address object, state.heap address = some object →
      (∃ function arity fixedArgs, object.payload = .closure function arity fixedArgs ∧
          fixedArgs.length < 2 ^ 16) ∨
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes := by
  induction reached with
  | @initial memory address allocation objects _ world =>
      intro source object lookup
      simp only [GroundStatics.initialSourceOf] at lookup
      split at lookup
      · next below =>
          obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
          cases member
      · cases lookup
  | @place allocation state _ _ _ function arity fixedArgs _ _ _ _ arityFit numFixedFit _ _ _ _ _ _
      heap =>
      intro address object lookup
      by_cases fresh : address = state.next
      · subst fresh
        simp only [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
          CertiLean.Runtime.Heap.insert_self, Option.some.injEq] at lookup
        subst lookup
        exact .inl ⟨_, _, _, rfl, Nat.lt_trans numFixedFit arityFit⟩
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
        exact .inr ⟨_, _, _, rfl⟩
      · simp only [CertiLean.Runtime.State.allocateConstructor,
          CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh]
          at lookup
        exact heap address object lookup
  | setScalar _ step heap =>
      intro address object lookup
      rcases step.object_cases lookup with old | ⟨_, _, _, _, _, _, _, _, _, after⟩
      · exact heap address object old
      · exact .inr ⟨_, _, _, after⟩

/-- **Reached source heaps hold closures and constructor objects only**
(`ClosureEntryReached.payload_fits` without the bound). -/
theorem ClosureEntryReached.payload_placed {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    ∀ address object, state.heap address = some object →
      (∃ function arity fixedArgs, object.payload = .closure function arity fixedArgs) ∨
        ∃ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes :=
  fun address object lookup => (reached.payload_fits address object lookup).imp_left
    fun ⟨_, _, _, payload, _⟩ => ⟨_, _, _, payload⟩

/-- **A reached memory meets the tie of the releases** (`ReleasedTie`): every object is
single-threaded of count 1 (`ClosureEntryReached.heap_singleThreaded_one`) and a closure or a
constructor object (`ClosureEntryReached.payload_fits`), so there is no string and no scalar array,
and the closures are related to their blocks (`ClosureEntryReached.ready`). For every program and
code map. -/
theorem ClosureEntryReached.releasedTie {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    ReleasedTie allocation state memory := by
  refine ⟨.of_releasedHeap (fun address object lookup =>
      .inr (.inr ⟨1, (reached.heap_singleThreaded_one address object lookup).1, ?_⟩)) _ _,
    fun address object kind lookup selected _ _ => ?_,
    code, (reached.ready dispatcherIds).2.2⟩
  · rcases reached.payload_fits address object lookup with
      ⟨_, _, _, payload, fits⟩ | ⟨_, _, _, payload⟩
    · exact .inr (.inl ⟨rfl, _, _, _, payload, fits⟩)
    · exact .inl ⟨_, _, _, payload⟩
  · rcases reached.payload_placed address object lookup with
      ⟨_, _, _, payload⟩ | ⟨_, _, _, payload⟩ <;>
    · rw [payload] at selected
      rcases selected with ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩ <;> cases same

/-- **Every ghost ties a reached source state.** At every world, source state and memory reached
from the initial memory (`ClosureEntryReached`), every ghost meets `MpzTied` with the world as the
entry world: the source heap holds no MPZ object (`ClosureEntryReached.payload_placed`). For every
program, code map and ghost. -/
theorem ClosureEntryReached.mpzTied {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory) (ghost : MpzGhost) :
    MpzTied ghost allocation allocation state memory := by
  refine ⟨BlockAllocation.Extends.refl allocation, fun address object _ _ lookup payload => ?_⟩
  rcases reached.payload_placed address object lookup with ⟨_, _, _, placed⟩ | ⟨_, _, _, placed⟩ <;>
    rw [placed] at payload <;> cases payload

/-- **The tie of the array route holds at a reached source state.** At every world, source state
and memory reached from the initial memory (`ClosureEntryReached`), the array tie at every count
and, under every `strings`, the string and thunk ties hold (`ArrayCall.RouteTieAt`): the source
heap holds no array, string or thunk object (`ClosureEntryReached.payload_placed`). So the read
tie `ArrayCall.ReadTie strings` holds there. For every program, code map, count and `strings`. -/
theorem ClosureEntryReached.routeTieAt {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program code allocation state memory)
    (count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount) (strings : Prop) :
    RouteTieAt count strings allocation state memory := by
  refine ⟨fun address object _ _ _ lookup payload => ?_,
    fun _ => ⟨fun address object _ _ _ _ lookup payload => ?_,
      fun address object _ _ lookup payload => ?_⟩⟩ <;>
  rcases reached.payload_placed address object lookup with ⟨_, _, _, placed⟩ | ⟨_, _, _, placed⟩ <;>
    rw [placed] at payload <;> cases payload

/-- **The claims at reached memories.** A claim whose runs are `ClightCallRunAt (good entry
entryHeap)` at the runtime `runtime entry entryHeap`, from the Clight arguments `entries
arguments`, at every typed terminating source run in the model of `primitives` whose arguments and
state meet `pre`, for every entry world and entry heap, gives `CountedReachedRuns` at the runtime
map `runtime` and the premise `pre` when the caller condition holds at every reached memory with
the entry world its world and the entry heap its source heap (`holds`), at the entry world and
heap of the caller: at a reached memory `ClosureEntryReached.ready` gives the relation with no
reserved block, and `holds` the caller condition. For every caller condition, runtime map,
program, projection identifiers, source primitives, argument map, premise, function and body. -/
theorem CountedReachedRuns.of_good
    {good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (holds : ∀ {codeMap allocation state memory},
      ClosureEntryReached program codeMap allocation state memory →
        good allocation state.heap allocation state memory)
    (refines :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state
        entryState result bodyState,
        ParametersTyped declaration.params.toList arguments → pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAt (good entry entryHeap)
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration code
      pre := by
  intro arguments state entryState result bodyState typed premise bound execution codeMap
    allocation memory argumentValues reached related casted caller callerLocals callerTemps
    continuation temporary
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation,
      -, value, resultTyped⟩ :=
    refines allocation state.heap arguments state entryState result bodyState typed premise bound
      execution (fun _ => False) allocation memory argumentValues caller callerLocals callerTemps
      continuation temporary (reached.ready projectionIds).1 (holds reached) (fun _ => False.elim)
      related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation, value,
    resultTyped⟩

/-- **The tied claims at reached memories.** A claim whose runs are
`ClightCallRunAt (WithCounts 0 (tie entry entryHeap))` at the runtime `runtime entry entryHeap`
gives `CountedReachedRuns` at the runtime map `runtime` and the premise `pre` when the tie holds at
every reached memory with the entry world its world and the entry heap its source heap (`tied`):
`CountedReachedRuns.of_good`, with the counts `CountsReady 0` of `ClosureEntryReached.ready`. For
every tie, runtime map, program, projection identifiers, source primitives, argument map, premise,
function and body. -/
theorem CountedReachedRuns.of_tied
    {tie : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (tied : ∀ {codeMap allocation state memory},
      ClosureEntryReached program codeMap allocation state memory →
        tie allocation state.heap allocation state memory)
    (refines :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state
        entryState result bodyState,
        ParametersTyped declaration.params.toList arguments → pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAt (WithCounts 0 (tie entry entryHeap))
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration code
      pre :=
  CountedReachedRuns.of_good
    (good := fun entry entryHeap => WithCounts 0 (tie entry entryHeap))
    (fun reached => ⟨(reached.ready projectionIds).2.1, tied reached⟩) refines

/-- **The counted contract claims at reached memories.** A counted contract claim (its runs are
`ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` at the
runtime `runtime entry entryHeap`, for every entry world and entry heap) gives
`CountedReachedRuns` at the runtime map `runtime`, in the model `Source.Model.prims.closeCalls P`,
from the source arguments themselves, with no premise on them (`CountedReachedRuns.of_tied` at the
tie of the ghost `MpzGhost.withWord`, `ClosureEntryReached.mpzTied`). For every runtime map,
program, projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_contract
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state
        entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
            declaration.params.toList arguments (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
          program (runtime entry entryHeap) projectionIds function
          (GeneratedValueType · declaration.type) arguments state
          (Source.Model.leave state bodyState) result) :
    CountedReachedRuns program runtime projectionIds (Source.Model.prims.closeCalls P) id function
      declaration code :=
  CountedReachedRuns.of_tied
    (tie := fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
    (fun reached => reached.mpzTied _)
    fun entry entryHeap arguments state entryState result bodyState typed _ =>
      refines entry entryHeap arguments state entryState result bodyState typed

/-- **The claims of the modules with checked drops at reached memories.**
`CountedDropsModuleCallRefinesAtPrims primitives base ghostOf` gives `CountedReachedRuns` at the
runtime map of the layer of the headed ghost (`ContractLayer.extend (base g) g` at
`g = (ghostOf entry entryHeap).headed`), in the model `primitives.closeCalls P`, from the
arguments of the parameters that are not void, under the premise of the claim on its arguments
(`countedBigArguments P declaration.name`) and from every reached memory, where the tie is
derived (`CountedReachedRuns.of_tied` at the tie of the headed ghost). For every source primitives,
runtime, ghost map, program, projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_drops {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : CountedDropsModuleCallRefinesAtPrims primitives base ghostOf program projectionIds P
      function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList) function
      declaration code (countedBigArguments P declaration.name) :=
  CountedReachedRuns.of_tied
    (tie := fun entry entryHeap => MpzTied (ghostOf entry entryHeap).headed entry)
    (fun reached => reached.mpzTied _) refines

/-- **The claims of the modules with projected parameter fields at reached memories.**
`ContractModuleCallRefinesOn pre base ghostOf` (at `pre = deepSetsArguments P sets.deep` the claim
`DeepSetsContractModuleCallRefinesOver` of a module with projected parameter fields) gives
`CountedReachedRuns` at the runtime map of the layer of the headed ghost, in the model
`Source.Model.prims.closeCalls P`, from the arguments of the parameters that are not void, under
the premise of the claim on its arguments (`pre declaration.name`) and from every reached
memory, where the tie is derived (`CountedReachedRuns.of_tied` at the tie of the headed ghost).
For every premise, runtime, ghost map, program, projection identifiers, module, function and
body. -/
theorem CountedReachedRuns.of_fields
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ContractModuleCallRefinesOn pre base ghostOf program projectionIds P function
      declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
      projectionIds (Source.Model.prims.closeCalls P) (nonvoidEntries declaration.params.toList)
      function declaration code (pre declaration.name) :=
  CountedReachedRuns.of_tied
    (tie := fun entry entryHeap => MpzTied (ghostOf entry entryHeap).headed entry)
    (fun reached => reached.mpzTied _) refines

/-- **The claims of the modules with reads of the `Array` table at reached memories.**
`CountedContractArrayModuleCallRefinesOver marks base` gives `CountedReachedRuns` at the runtime map
`contractArrayRuntimeOver base` of the headed ghost of `MpzGhost.withMalloc`, in the model
`Source.Model.prims.withArrayCalls.closeCalls P`, from the source arguments themselves, under the
premise of the claim on its arguments (`countedBigArgumentsAt P marks declaration.name`) and from
every reached memory, where both ties are derived: `CountedReachedRuns.of_tied` at the tie of the
headed ghost (`ClosureEntryReached.mpzTied`) with the read tie (`ClosureEntryReached.routeTieAt`).
For every base runtime, program, projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_array {marks : Name → Option (List Nat)} {base : Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : CountedContractArrayModuleCallRefinesOver marks base program projectionIds P
      function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (Source.Model.prims.withArrayCalls.closeCalls P) id function declaration code
      (countedBigArgumentsAt P marks declaration.name) :=
  CountedReachedRuns.of_tied
    (tie := fun entry entryHeap allocation state memory =>
      MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
        ReadTie (StringsDefined program) allocation state memory)
    (fun reached => ⟨reached.mpzTied _, reached.routeTieAt _ _⟩) refines

/-- **The claims of the modules with releases of owned objects of any kind at reached memories.**
`ReleasedModuleCallRefinesOver arrays base` gives `CountedReachedRuns` at the runtime map
`contractArrayRuntimeOver base` of the headed ghost of `MpzGhost.withMalloc`, in the model
`(releasedPrimitives arrays).closeCalls P`, from the arguments of the parameters that are not void,
with no premise on them, and from every reached memory, where the ties are derived
(`ClosureEntryReached.mpzTied`, `.releasedTie`, `.routeTieAt`). A reached heap holds only
single-threaded constructor objects and closures (`ClosureEntryReached.payload_fits`), so the run
releases no array, string or big number that the caller made, and at `arrays = true` an argument
that is an array is not in the heap. For every flag, base runtime, program, projection identifiers,
module, function and body. -/
theorem CountedReachedRuns.of_released {arrays : Bool} {base : Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ReleasedModuleCallRefinesOver arrays base program projectionIds P function
      declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds ((releasedPrimitives arrays).closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  CountedReachedRuns.of_tied
    (tie := fun entry entryHeap =>
      ReleasedRouteTie arrays program (MpzGhost.withMalloc entry entryHeap).headed entry)
    (fun reached => ⟨⟨reached.mpzTied _, reached.releasedTie⟩, fun _ => reached.routeTieAt _ _⟩)
    fun entry entryHeap arguments state entryState result bodyState typed _ =>
      refines entry entryHeap arguments state entryState result bodyState typed

/-- **The claims at reached memories from values of the source types.** `CountedReachedRuns` at a
premise `pre` that values of `SourceReps types` meet in every state below its heap frontier holds at
the premise `SourceReps types`: a reached memory is related to its source state
(`ClosureEntryReached.ready`), which is then below its heap frontier. The premises of the claims are
`countedBigArguments` (`countedBigArguments_of_sourceReps`), `countedBigArgumentsAt` at a marking
(`countedBigArgumentsAt_of_sourceReps`) and `deepSetsArguments`
(`deepSetsArguments_of_sourceReps`). For every program, runtime map, projection identifiers, model,
argument map, premise, source types, function and body. -/
theorem CountedReachedRuns.of_reps {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {types : List CertiLean.Runtime.SourceType}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code pre)
    (implies : ∀ values state, CertiLean.Runtime.SourceReps types values state →
      state.HeapBelowNext → pre values state) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code (CertiLean.Runtime.SourceReps types) :=
  fun arguments state entryState result bodyState typedArguments reps bound execution codeMap
      allocation memory argumentValues reached =>
    runs arguments state entryState result bodyState typedArguments
      (implies _ _ reps (reached.ready projectionIds).1.sourceWellFormed.heapBelowNext)
      bound execution codeMap allocation memory argumentValues reached

/-- **A reached claim at no source type has no premise on its arguments**: every list of values meets
`SourceReps []`. -/
theorem CountedReachedRuns.of_repsNil {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code (CertiLean.Runtime.SourceReps [])) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code :=
  fun arguments state entryState result bodyState typedArguments _ =>
    runs arguments state entryState result bodyState typedArguments fun _ member => nomatch member

/-- `bigArgumentsFree P name`: no declaration of `P` named `name` with a body `code` has a
parameter with the name of a local that `code` drops or passes to a call of `P`
(`countedDecIds code ++ countedCallIds P code`): `bigArgumentsTyped` at no source type. Then
`countedBigArguments P name` restricts no argument (`countedBigArguments_of_free`). It is linear in
the bodies of `P` times the parameters. -/
def bigArgumentsFree (P : List (Decl .impure)) (name : Name) : Bool :=
  bigArgumentsTyped P name []

/-- **Bodies that drop and pass no parameter restrict no argument.** When `bigArgumentsFree P
name` holds, every list of values is `countedBigArguments P name` in every state
(`countedBigArguments_of_typed` at no source type). For every module, name, values and state. -/
theorem countedBigArguments_of_free {P : List (Decl .impure)} {name : Name}
    (free : bigArgumentsFree P name = true) (values : List CertiLean.Runtime.Value)
    (state : CertiLean.Runtime.State) : countedBigArguments P name values state :=
  countedBigArguments_of_typed free fun _ member => nomatch member

/-- **The claims at reached memories from values of the source types.** `CountedReachedRuns` under
the premise `countedBigArguments P name` (`CountedReachedRuns.of_drops`,
`CountedReachedRuns.of_array`) holds under the premise `SourceReps types` when
`bigArgumentsTyped P name types` holds: a reached memory is related to its source state
(`ClosureEntryReached.ready`), which is then below its heap frontier, so there values of their source types are
`countedBigArguments P name` (`countedBigArguments_of_sourceReps`). For every program, runtime
map, projection identifiers, model, argument map, module, name, source types, function and body. -/
theorem CountedReachedRuns.of_sourceReps {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {P : List (Decl .impure)} {name : Name} {types : List CertiLean.Runtime.SourceType}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code (countedBigArguments P name))
    (typed : bigArgumentsTyped P name types = true) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code (CertiLean.Runtime.SourceReps types) :=
  CountedReachedRuns.of_reps runs fun _ _ => countedBigArguments_of_sourceReps typed

/-- **The claims at reached memories with no premise on free arguments.** `CountedReachedRuns`
under the premise `countedBigArguments P name` (`CountedReachedRuns.of_drops`,
`CountedReachedRuns.of_array`) holds with no premise on the arguments when `bigArgumentsFree P
name` holds (`countedBigArguments_of_free`). For every program, runtime map, projection
identifiers, model, argument map, module, name, function and body
(`CountedReachedRuns.of_sourceReps` at no source type). -/
theorem CountedReachedRuns.of_free {program : CheckedProgram}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {P : List (Decl .impure)} {name : Name}
    (runs : CountedReachedRuns program runtime projectionIds primitives entries function
      declaration code (countedBigArguments P name))
    (free : bigArgumentsFree P name = true) :
    CountedReachedRuns program runtime projectionIds primitives entries function declaration
      code :=
  CountedReachedRuns.of_repsNil (CountedReachedRuns.of_sourceReps runs free)

/-- An instance of `bigArgumentsFree`: the empty module. -/
example (name : Name) : bigArgumentsFree [] name = true := rfl

end CertiLean.EndToEnd
