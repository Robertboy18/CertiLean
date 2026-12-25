/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Counted.LetSteps
import CertiLean.Runtime.SetGuard
import CertiLean.Simulation.Concrete.Heap.Counted.Keeping

/-!
# Counted steps of the certified body constructors

The counted forms (`CountedLocatedRecursiveWith`, `Heap/Run.lean`) of the steps of
`CalleeBodyReady.framedLocatedRecursive` (`Body/Callee.lean`), at every result relation:

* the `let` and scalar setter steps of `Heap/CountedLetSteps.lean`;
* `guardedAt_strip`: the facts of the setter check at a code hold after its leading `sset` and
  `uset` steps on one local;
* `selfTailRestart_of_true`: a restart of a self tail call under the premises `[first, True]` is one
  under `[first, second]` for every `second`.

With these steps:

* `CountedCallsRefine program runtime projectionIds P functions headroom calls`: every typed call
  of the relation `calls` keeps the caller's locals and is a `CountedClightCallRun` of the function
  `functions name` from `headroom` to `headroom`;
* `CountedCallsRefine.of_eq_none`: a call relation none of whose calls names a function of the
  function map satisfies it, and `CountedCallsRefine.of_none` for the map that maps no name;
* `DeclaredNonvoid P calls`: every call of `calls` at the name of a declaration of `P` is at
  declarations none of whose parameters is void; it holds when no call of `calls` has the name of
  a declaration of `P` (`DeclaredNonvoid.of_outside`) and when no declaration of `P` has a void
  parameter (`DeclaredNonvoid.of_nonvoid`), and a run from all the arguments of such a call is an
  `EntriesRun` (`EntriesRun.of_declaredNonvoid`);
* `CalleeBodyReadyWith.countedReturnRecursiveGuarded`: the counted simulation of every body with
  `CalleeBodyReadyWith` at the fact `Q → GuardedAt calls sourceJoins state code` of the setter
  check (`Runtime.setsGuarded calls`), for every proposition `Q` under which the steps keep counted
  objects counted, calls and closure applications too at `calls = true`;
  `CalleeBodyReadyWith.countedReturnRecursiveAbove` is its case at `Q := counted = true` and
  `calls = true` when the calls keep counted objects counted and the body passes the setter check,
  both only at `counted = true`;
* `CalleeBodyReady.countedReturnRecursive`: the counted form of
  `CalleeBodyReady.framedLocatedRecursive`. Every body with `CalleeBodyReady` has a counted
  simulation from `headroom` to every `finalHeadroom ≤ headroom` with `1 + headroom < 2 ^ 31` at
  the fact `True`, at the returned source results, when the call relation is `CountedCallsRefine`
  at `headroom`. The proof is an induction on the derivation with one counted step for each
  constructor (an extern call `let` is `countedCallLetRecursive_of_lowering` with the lowering
  `ExternCallLet.lowering_setup`); no floor is assumed on the counts of the caller's heap.

The knot of `Heap/CountedCalls.lean` closes the call premise for a module whose signatures are
certified bodies and whose other members come with their refinements:

* `CountedBodyRefines … primitives function declaration code headroom`: every terminating run of
  `code` over `primitives` from typed arguments is a `CountedClightCallRun` of `function` from
  `headroom` to `headroom`; `GivenCountedAt … P primitives functions signatures headroom`: every
  declaration of `P` with a body and no signature that `functions` maps has one C parameter per
  parameter that is not void and is `CountedBodyRefines` under the closed calls of `P`, which the
  closed calls give when they are `CountedCallsRefineEntries`
  (`GivenCountedAt.of_countedCallsRefineEntries`);
* `CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
  signatures`: every signature has cost `0` and a generated callee of `P` with a
  `CalleeBodyReadyAt … counted` body that `functions` maps its name to; the typed primitive calls
  are `CountedCallsRefine` at every headroom with `HeadroomFits`; `ReadySignaturesAt` adds that
  `functions` maps no other declaration of `P` with a body (`ReadySignaturesAt.givenCountedAt`);
* `CertifiedSignaturesAt.exists_of_chosen`: a module with distinct names whose chosen declarations
  have generated callees with certified bodies has certified signatures at the chosen
  declarations; `ReadySignaturesAt.exists_of_mapped` and `ReadySignaturesAt.exists_of_callees` are
  its cases at the mapped declarations and at all of them;
* `CertifiedSignaturesAt.countedCallsRefine_of_countedCallsOn`: under such signatures and given
  members, a call relation of closed calls that is `CountedCallsOn … headrooms` is
  `CountedCallsRefine` at every admitted headroom with room;
* `CertifiedSignaturesAt.countedBodiesOn`: the module has `CountedBodiesOn` at every headroom set,
  at headroom `0` alone when `counted = true`, by `CalleeBodyReadyWith.countedReturnRecursive` for
  each signature, when every primitive call at the name of a declaration of `P` is at declarations
  without void parameters (`DeclaredNonvoid`), which holds when no primitive call has the name of a
  declaration of `P` and when no declaration of `P` has a void parameter;
* `CertifiedSignaturesAt.countedCallsRefine`: the typed closed calls of `P` are
  `CountedCallsRefine` at every headroom with `HeadroomFits` at which the members are given,
  headroom `0` included and alone when `counted = true`, by the knot `CountedBodiesOn.countedCalls`
  at that headroom. No floor is assumed on the counts of the caller's heap;
  `CertifiedSignaturesAt.countedCallsRefineEntries` is the same from the arguments that the C
  functions take (`CountedCallsRefineEntries`). The `ReadySignaturesAt` theorems of the same names
  are their cases without given members.

All results are operational refinement statements (compiler IR → C refinement).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain

/--
`CountedCallsRefine program runtime projectionIds P functions headroom calls`: `CallsRefine` with
counts. Every typed call for the module `P` of the call relation `calls` (`typedCalls P calls`) of
a name that `functions` maps to the Clight function `function` keeps every local read of the
caller and is a `CountedClightCallRun` of `function` from `headroom` to `headroom` whose result
has the type of a declaration of `P` of that name (`ModuleResultTyped`). Names that `functions`
does not map impose nothing.
-/
def CountedCallsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (headroom : Nat)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ∀ function, functions name = some function →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRun program runtime projectionIds function (ModuleResultTyped P name)
            headroom headroom arguments state finalState result

/-- A call relation none of whose calls names a function of `functions` is `CountedCallsRefine`
over `functions` at every headroom. -/
theorem CountedCallsRefine.of_eq_none {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (unmapped : ∀ name arguments state finalState result,
      calls name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds P functions headroom calls := by
  intro name arguments state finalState result call function mapped
  rw [unmapped name arguments state finalState result call.2] at mapped
  cases mapped

/-- Every call relation is `CountedCallsRefine` over the function map that maps no name
(`CountedCallsRefine.of_eq_none`). -/
theorem CountedCallsRefine.of_none {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop} :
    CountedCallsRefine program runtime projectionIds P (fun _ => none) headroom calls :=
  CountedCallsRefine.of_eq_none fun _ _ _ _ _ _ => rfl

/--
`CountedCallsRefineAbove above program runtime projectionIds P functions headroom calls`:
`CountedCallsRefine` from the caller worlds of `above`. Every typed call for the module `P` of the
call relation `calls` of a name that `functions` maps to the Clight function `function` keeps
every local read of the caller and is a `CountedClightCallRunAbove above` of `function` from
`headroom` to `headroom` whose result has the type of a declaration of `P` of that name. Every
`CountedCallsRefine` relation is one at every premise (`CountedCallsRefine.above`).
-/
def CountedCallsRefineAbove
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (headroom : Nat)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  ∀ name arguments state finalState result,
    typedCalls P calls name arguments state finalState result →
      ∀ function, functions name = some function →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            function (ModuleResultTyped P name) headroom headroom arguments state finalState
            result

/-- A `CountedCallsRefine` call relation is `CountedCallsRefineAbove` at every premise `above`
(`CountedClightCallRun.above`). -/
theorem CountedCallsRefine.above {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom calls) :
    CountedCallsRefineAbove above program runtime projectionIds P functions headroom calls :=
  fun _ _ _ _ _ typed function lookup =>
    ⟨(refined _ _ _ _ _ typed function lookup).1, (refined _ _ _ _ _ typed function lookup).2.above⟩

/--
`CountedCallsRefineEntries program runtime projectionIds P functions headroom calls`:
`CountedCallsRefine` from the arguments that the C functions take. Every typed call for the module
`P` of the call relation `calls` of a name that `functions` maps to the Clight function `function`
keeps every local read of the caller and is a `CountedClightCallRun` of `function` from `headroom`
to `headroom` whose result has the type of a declaration of `P` of that name, on the arguments at
the parameters that are not void of a declaration of `P` with that name (`EntriesRun`), and on
all the arguments at a name that no declaration of `P` has.
-/
def CountedCallsRefineEntries
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (headroom : Nat)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith
    (fun name =>
      EntriesRun
        (fun function resultTyped arguments state finalState result =>
          CountedClightCallRun program runtime projectionIds function resultTyped headroom
            headroom arguments state finalState result)
        P name)
    P functions calls

/-- `CountedCallsRefineEntriesAbove above …`: `CountedCallsRefineEntries` with runs from the
caller worlds of the premise `above` (`CountedClightCallRunAbove`), as `CountedCallsRefineAbove`
is `CountedCallsRefine` with such runs. -/
def CountedCallsRefineEntriesAbove
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (headroom : Nat)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith
    (fun name =>
      EntriesRun
        (fun function resultTyped arguments state finalState result =>
          CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds
            function resultTyped headroom headroom arguments state finalState result)
        P name)
    P functions calls

/-- A `CountedCallsRefineEntries` call relation runs from the caller worlds of every premise
`above` (`CountedClightCallRun.above`). -/
theorem CountedCallsRefineEntries.above {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions headroom calls) :
    CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom calls :=
  CallsRefineWith.imp entries fun _ _ _ _ _ _ _ run =>
    EntriesRun.imp run fun _ counted => counted.above

/-- A `CountedCallsRefine` call relation whose calls are of names that no declaration of `P` has
(`outside`) is `CountedCallsRefineEntries` (`CallsRefineWith.entries`). -/
theorem CountedCallsRefine.entries {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (outside :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom calls) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom calls :=
  CallsRefineWith.entries
    (run := fun function resultTyped arguments state finalState result =>
      CountedClightCallRun program runtime projectionIds function resultTyped headroom headroom
        arguments state finalState result)
    outside refined

/-- `DeclaredNonvoid P calls`: every call of the call relation `calls` at the name of a
declaration of `P` is at declarations none of whose parameters is void, whose C functions take all
the arguments. -/
def DeclaredNonvoid (P : List (Decl .impure))
    (calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ name arguments state finalState result, calls name arguments state finalState result →
    ∀ d ∈ P, d.name = name → ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false

/-- A call relation none of whose calls has the name of a declaration of `P` (`outside`) is
`DeclaredNonvoid P`. -/
theorem DeclaredNonvoid.of_outside {P : List (Decl .impure)}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (outside :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name) :
    DeclaredNonvoid P calls :=
  fun _ _ _ _ _ call d member named => absurd named (outside _ _ _ _ _ call d member)

/-- Every call relation is `DeclaredNonvoid P` when no declaration of `P` has a void parameter
(`nonvoid`). -/
theorem DeclaredNonvoid.of_nonvoid {P : List (Decl .impure)}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false) :
    DeclaredNonvoid P calls :=
  fun _ _ _ _ _ _ d member _ => nonvoid d member

/-- At a name none of whose declarations in `P` has a void parameter (`nonvoid`), a run of `run`
from all the arguments is `EntriesRun run P`: from the non-void entries of the arguments at a
declaration of that name, which are all the arguments (`nonvoidEntries_of_nonvoid`), or from all
the arguments when no declaration of `P` has that name. -/
theorem EntriesRun.of_declaredNonvoid
    {run :
      Clight.Function → (CertiLean.Runtime.Value → Prop) → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {P : List (Decl .impure)} {name : Name} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (nonvoid :
      ∀ d ∈ P, d.name = name → ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false)
    (ran : run function resultTyped arguments state finalState result) :
    EntriesRun run P name function resultTyped arguments state finalState result := by
  by_cases declared : ∃ d ∈ P, d.name = name
  · obtain ⟨d, member, named⟩ := declared
    exact .inl ⟨d, member, named, by
      rw [nonvoidEntries_of_nonvoid (nonvoid d member named)]
      exact ran⟩
  · exact .inr ⟨fun d member named => declared ⟨d, member, named⟩, ran⟩

/-- The facts at a code hold at the code after its leading `sset` and `uset` steps on `target`. -/
theorem guardedAt_strip {calls : Bool} {joins : JoinEnv} {state : CertiLean.Runtime.State}
    (target : FVarId) :
    ∀ {code : Code .impure}, CertiLean.Runtime.GuardedAt calls joins state code →
      CertiLean.Runtime.GuardedAt calls joins state (ScalarSetChain.strip target code)
  | .sset _ _ _ _ _ _ _, guarded => by
      unfold ScalarSetChain.strip
      split
      · exact guardedAt_strip target guarded.passScalarSet
      · exact guarded
  | .uset _ _ _ _ _, guarded => by
      unfold ScalarSetChain.strip
      split
      · exact guardedAt_strip target guarded.passUSizeSet
      · exact guarded
  | .let _ _, guarded | .fun _ _ _, guarded | .jp _ _, guarded | .jmp _ _, guarded
  | .cases _, guarded | .return _, guarded | .unreach _, guarded | .oset _ _ _ _ _, guarded
  | .setTag _ _ _ _, guarded | .inc _ _ _ _ _ _, guarded | .dec _ _ _ _ _ _ _, guarded
  | .del _ _ _, guarded => by unfold ScalarSetChain.strip; exact guarded

/-- A restart of a self tail call under `[first, True]` is one under `[first, second]`, for every
further premise `second`. -/
theorem selfTailRestart_of_true {program : CheckedProgram}
    {runtime : Runtime.Interface} {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {rootCode : Code .impure}
    {placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context lowered
        executionContinuation}
    {argumentArray : Array (Arg .impure)} {resultId : FVarId}
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
        argumentArray resultId [first, fun _ _ _ => True] resultRelation) :
    SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
      argumentArray resultId [first, second] resultRelation := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
  · dsimp only [SelfTailRestartWith, RootFrame.withPremises] at restart ⊢
    intros
    intro _ _
    apply restart <;> first | assumption | trivial

namespace CalleeBodyReadyWith

section CountedReturnRecursiveGuarded

variable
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
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program runtime projectionIds P primitives functions callee

/--
**The counted simulation of a certified body to its return, from the caller worlds of a
premise, with the facts of the setter check.**

`framedLocatedRecursive` (`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified` (`checkedProgramInput`),
emitted in the context of the function section `resolved` (`baseContext_eq`). For every call
relation `R` contained in the closed calls of `P` over `primitives` whose typed calls are counted
runs from `headroom` to `headroom` from the caller worlds of `above` (`CountedCallsRefineAbove
above P functions headroom R`), when the callee's name is the name of a declaration of `P` and
another declaration of `P` has a different name also from the arguments that the C functions take
(`entries`), where `above` holds at every world and memory reached from the root
with the entry locals added to the `reserved` blocks (`aboveAt`) and a new object's count `1` has
room for `headroom` (`room`), every body `code` certified by
`CalleeBodyReadyWith … counted statics.pointers cells tails false` whose returns have the
representation of `returnType`, at headroom `0` when `counted = true` (`atZero`), has a counted
simulation in `callee.lowered` from `headroom` to every final headroom `finalHeadroom ≤ headroom` at
the fact `Q → GuardedAt calls sourceJoins state code`, for every proposition `Q` under which the
steps of the primitives with calls `R` keep counted objects counted, calls and closure
applications too at `calls = true` (`keepsOf`, `Runtime.Primitives.KeepsCountedAt`): the facts of
the setter check (`Runtime.setsGuarded calls`) at the entry hold at every step of the run, and the
steps keep them (`GuardedAt.letStep`, `GuardedAt.cases`, `GuardedAt.write`, `GuardedAt.setTag`,
`GuardedAt.objectSet`, `GuardedAt.increment`), whose result relation keeps the counts
(`CountedReturnRecursive`), over the primitives with calls `R`, for every returned source result, at
every function and execution continuation, entry locals, root world, `reserved` blocks, root memory
and join environment, when for every entry `(c, type, slot, cell)` of the table `cells` and source
values `value`, the value of `c` has the IR type `type` (`valueTyped`), the cell is filled with it
at the root frame of `reserved` and `rootMemory` for every initializer symbol of the program
(`RootFrame.OnceFilled`, `filled`), and every call of `c` under `R` leaves the state unchanged and
returns it (`onceReads`), and the table `statics` is placed at the root frame
(`StaticValues.PlacedAt`, `placed`) and every call of the name of one of its entries under `R`
leaves the state unchanged and returns its value in `statics` (`staticReads`); at the empty table
both hold. The steps are the counted forms of the steps of `framedLocatedRecursive`; a call `let` is
the counted call `let` from the caller worlds of `above` (`countedCallLetRecursive`,
`countedCallLetRecursive_of_lowering`); `unreach` has no run to a returned
result (`countedUnreachableRecursive`); a nonpersistent increment, which only `counted = true`
admits, is the counted step at headroom `0` (`countedIncRecursive_zero`), where a count without
room saturates to `RefCount.stuck`; a partial application, which only `counted = true` admits, is
the counted step that writes the fresh closure's count `1` (`countedPapLetRecursive`); a once read
is the counted read of its filled cell (`countedOnceReadLetRecursive`); a ground read and a scalar
ground read are the counted reads of the global of their static (`countedGroundReadLetRecursive`,
`countedScalarGroundReadLetRecursive`); a tag update and an object store, which only
`counted = true` admits, are the counted calls of the header's `lean_ctor_set_tag` and
`lean_ctor_set` (`countedSetTagRecursive`, `countedObjectSetRecursive` for a local value,
`countedErasedObjectSetRecursive` for the erased value); a call of another declaration of `P` with
a void parameter (`ordinaryMemberCall`) is the counted call `let` from the arguments that its C
function takes (`countedOrdinaryCallLetRecursive`, from `entries`). When `tails = true`, a self
tail call (direct or buffered) is `JoinedCallee.selfTailLetWith` (`selfTailBufferedLetWith`) at
the counted frame, from the restarts of the self tail calls at `_start` at every continuation under
`CountsReady headroom` at the call, to the counted result relation (`restarts`,
`SelfTailRestartWith`); at `tails = false` there is no self tail call and `restarts` holds by
default.
-/
theorem countedReturnRecursiveGuarded
    {Q : Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {calls : Bool}
    (keepsOf : Q → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    {headroom finalHeadroom : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (refined : CountedCallsRefineAbove above program runtime projectionIds P functions headroom R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    (qOf : counted = true → Q)
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells tails false code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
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
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [CountsReady headroom, fun _ _ _ => True]
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime { primitives with call := R } projectionIds
                continuation.callContinuation targetLocals rootAllocation finalHeadroom)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun state => Q → Runtime.GuardedAt calls sourceJoins state code)
      code := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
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
  | «return» fvarId =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId returnsReady.returned le
  | unreachable type _ =>
      exact LocatedEntryRelation.countedUnreachableRecursive type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedErasedLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement valueShape objectType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape _ nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape room
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursive
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference room (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | @constructorSetters declaration next _ _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.countedOfTrueStep
        (LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveWith
          (certified := certified) (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes setterIncludes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setterHeader setters
          littleEndian valueShape reference room
          (nextFact := fun state => Q →
            Runtime.GuardedAt calls sourceJoins state
              (ScalarSetChain.strip declaration.fvarId next))
          (extra := fun _ _ _ => True)
          (fun holds _ evaluation q =>
            guardedAt_strip _ ((holds q).letStep (keepsOf q) evaluation))
          (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
          (fun holds set q => (holds q).keep (Runtime.ScalarSet.keepsCounted set))
          (fun holds set q => (holds q).keep (Runtime.USizeSet.keepsCounted set)))
          (nextRecursive
            ((ScalarSetChain.strip_chain declaration.fvarId next).codeReady_tail
              returnsReady.letDecl_next))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursive
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fun holds _ _ q => (holds q).write _ (by intro _ h; rw [valueShape] at h; cases h)
            (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _))
          (nextRecursive returnsReady.letDecl_next)
  | unboxUInt32 projectionIds_eq certificate boxingRefinement valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ .uint32 valueShape declarationType
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | unboxNarrow projectionIds_eq certificate boxingRefinement valueShape narrow _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ (.narrow narrow) valueShape rfl
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive aboveAt call notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono (CallResultType.of_checkModule resultType _) (Nat.le_refl _)
                  (Nat.le_refl _)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive_of_lowering aboveAt call.toCallLetTarget
          notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono
                  (fun _ =>
                    CallResultType.of_checkExtern resultType externCalls
                      (closed _ _ _ _ _ called))
                  (Nat.le_refl _) (Nat.le_refl _)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentIncRecursive
          (nextRecursive returnsReady.increment_next)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPersistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive returnsReady.decrement_next)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility
          discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))
          fun _ _ _ _ holds read selection q =>
            (holds q).cases read (by simp [Runtime.Value.caseTag?, Runtime.Scalar.caseTag?])
            selection
  | scalarSwitch route discriminantLookup uint8 armsReady armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchSelectedRecursive route
          discriminantLookup uint8
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member armContinuation armReturn => by
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady.alternative member)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
          fun _ _ _ _ holds read selection q =>
            (holds q).cases read (by simp [Runtime.Value.caseTag?, Runtime.Scalar.caseTag?])
            selection
  | inc counted_eq includes header small _ nextRecursive =>
      obtain rfl := atZero counted_eq
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact
        LocatedEntryRelation.countedIncRecursive_zero (certified := certified) includes
          checkedProgramInput header directTarget callee.functionNames small
          (fun holds _ step q => (holds q).increment step)
          (nextRecursive returnsReady.increment_next)
  | pap _ includes header allocationAbsent setterAbsent papCallee partialApply valueShape
      objectResult erasedBox _ nextRecursive =>
      exact
        LocatedEntryRelation.countedPapLetRecursive
          (primitives := { primitives with call := R })
          ⟨checkedProgramInput, includes, header, compatibility, allocationAbsent, setterAbsent⟩
          papCallee partialApply valueShape objectResult
          (fun member =>
            let ⟨boxHeader⟩ := erasedBox member
            ⟨boxHeader,
              callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
                boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
                boxHeader.runtime.initialization.boxIdentifier_eq⟩)
          room
          (fun holds evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      exact
        LocatedEntryRelation.countedGroundReadLetRecursive valueShape objectType notCurrent
          infoRequired callMode referenceMode parameters signatureObject identifierResolution
          notLocal member placed (staticReads _ member)
          (fun holds q => (holds q).write _ (by intro _ h; rw [valueShape] at h; cases h)
            (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _))
          (nextRecursive returnsReady.letDecl_next)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact
        LocatedEntryRelation.countedOnceReadLetRecursive valueShape (valueTyped _ member)
          surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
          parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
          notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
          (onceReads _ member)
          (fun holds q => (holds q).write _ (by intro _ h; rw [valueShape] at h; cases h)
            (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _))
          (nextRecursive returnsReady.letDecl_next)
  | arrayCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | selfTail allowed site header =>
      exact callee.selfTailLetWith checkedProgramInput baseContext_eq site header
        (selfTailRestart_of_true (restarts allowed _ _ _))
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarGroundReadLetRecursive valueShape surfaceEmission
          slotLowering notCurrent infoRequired callMode referenceMode parameters signature
          identifierResolution notLocal member placed (staticReads _ member)
          (fun holds q => (holds q).write _ (by intro _ h; rw [valueShape] at h; cases h)
            (by intro _ _ h; rw [valueShape] at h; cases h) (.refl _))
          (nextRecursive returnsReady.letDecl_next)
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      exact
        LocatedEntryRelation.countedCallLetRecursive aboveAt call notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              refined _ _ _ _ _
                (CallParameterTypes.typedCall
                  (fun d member same => absurd same (outside d member)) sourceTyped evaluation
                  called)
                _ call.functionLookup
            exact
              ⟨reads,
                run.mono
                  (fun _ => resultTyped _ _ _ _
                    (.inl (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))))
                  (Nat.le_refl _) (Nat.le_refl _)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | selfTailBuffered allowed site =>
      exact callee.selfTailBufferedLetWith site (selfTailRestart_of_true (restarts allowed _ _ _))
  | checkedDec allowed => exact absurd allowed Bool.false_ne_true
  | mixedDec allowed | externalDec allowed | apply allowed =>
      exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      exact
        LocatedEntryRelation.countedOrdinaryCallLetRecursive aboveAt call internal notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ sourceTyped evaluation called => by
            obtain ⟨reads, run⟩ :=
              entries caller
                (declared.imp fun _ ⟨member, named⟩ =>
                  ⟨member, fun same => other (named.symm.trans same)⟩) _ _ _ _ _
                (CallParameterTypes.typedCall (CallParameterTypes.of_checkModule parameterTypes)
                  sourceTyped evaluation called)
                _ found
            exact
              ⟨reads,
                CountedClightCallRunAboveTo.mono (CallResultType.of_checkModule resultType _)
                  (Nat.le_refl _) (Nat.le_refl _) (EntriesRun.present declared mask run)⟩)
          (fun holds _ evaluation q => (holds q).letStep (keepsOf q) evaluation)
          (nextRecursive returnsReady.letDecl_next)
  | isShared _ ids projectionIds_eq exclusive objectLayout namesNodup valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedIsSharedLetRecursive checkedProgramInput exclusive objectLayout
          namesNodup callee.functionNames valueShape declarationType
          (fun holds read shared q => (holds q).letStep (keepsOf q) (by
            rw [valueShape]
            exact (EvalLet.isShared_iff _ _ _ _ _ _).mpr ⟨_, read, shared⟩))
          (nextRecursive returnsReady.letDecl_next)
  | setTag countedEq includes header _ nextRecursive =>
      exact
        LocatedEntryRelation.countedOfTrueStep
          (LocatedEntryRelation.countedSetTagRecursive (certified := certified)
            (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) includes
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
            (fun holds _ set q => ((holds q).setTag set).2)
            (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
              simpa [Runtime.setsGuarded] using checked) (by intros; trivial))
          (nextRecursive (by cases returnsReady; assumption))
  | @objectSet _ _ value _ countedEq includes header _ nextRecursive =>
      cases value with
      | erased =>
          exact
            LocatedEntryRelation.countedOfTrueStep
              (LocatedEntryRelation.countedErasedObjectSetRecursive (certified := certified)
                (primitives := { primitives with call := R })
                (functionDeclaration := callee.declaration) includes
                ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
                (fun holds _ set q => ((holds q).objectSet set).2)
                (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
                  simpa [Runtime.setsGuarded] using checked)
                (by unfold KeepsPreserveTarget; intros; trivial)
                (by intros; trivial))
              (nextRecursive (by cases returnsReady; assumption))
      | fvar =>
          exact
            LocatedEntryRelation.countedOfTrueStep
              (LocatedEntryRelation.countedObjectSetRecursive (certified := certified)
                (primitives := { primitives with call := R })
                (functionDeclaration := callee.declaration) includes
                ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header
                (fun holds _ _ set q => ((holds q).objectSet set).2)
                (fun holds => (holds (qOf countedEq)).counted fun _ _ checked => by
                  simpa [Runtime.setsGuarded] using checked) (by intros; trivial))
              (nextRecursive (by cases returnsReady; assumption))
      | type _ impure => cases impure
  | natCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | presentedPrimitiveCall allowed => exact absurd allowed Bool.false_ne_true
  | exactCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | runtimeCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))

/--
**The counted simulation of a certified body to its return, from the caller worlds of a
premise.** `countedReturnRecursiveGuarded` at `Q := counted = true`, whose fact holds at the
entry with no open setter guard when the body passes the setter check at `counted = true`
(`guarded`, the check `setsGuarded calls`), when the steps under `R` keep counted objects
counted at `counted = true`, calls and closure applications too at `calls = true` (`keeps`,
`Runtime.Primitives.KeepsCountedAt calls`).

`framedLocatedRecursive` (`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified` (`checkedProgramInput`),
emitted in the context of the function section `resolved` (`baseContext_eq`). For every call
relation `R` contained in the closed calls of `P` over `primitives` whose typed calls are counted
runs from `headroom` to `headroom` from the caller worlds of `above` (`CountedCallsRefineAbove
above P functions headroom R`), when the callee's name is the name of a declaration of `P` and
another declaration of `P` has a different name also from the arguments that the C functions take
(`entries`), where `above` holds at every world and memory reached from the root
with the entry locals added to the `reserved` blocks (`aboveAt`) and a new object's count `1` has
room for `headroom` (`room`), every body `code` certified by
`CalleeBodyReadyWith … counted statics.pointers cells tails false` whose returns have the
representation of `returnType`, at headroom `0` when `counted = true` (`atZero`), has a counted
simulation in `callee.lowered` from `headroom` to every final headroom `finalHeadroom ≤ headroom` at
the fact `True`, whose result relation keeps the counts (`CountedReturnRecursive`), over the
primitives with calls `R`, for every returned source result, at every function and execution
continuation, entry locals, root world, `reserved` blocks, root memory and join environment, when
for every entry `(c, type, slot, cell)` of the table `cells` and source values `value`, the value of
`c` has the IR type `type` (`valueTyped`), the cell is filled with it at the root frame of
`reserved` and `rootMemory` for every initializer symbol of the program (`RootFrame.OnceFilled`,
`filled`), and every call of `c` under `R` leaves the state unchanged and returns it (`onceReads`),
and the table `statics` is placed at the root frame (`StaticValues.PlacedAt`, `placed`) and every
call of the name of one of its entries under `R` leaves the state unchanged and returns its value in
`statics` (`staticReads`); at the empty table both hold. The steps are
the counted forms of the steps of `framedLocatedRecursive`; a call `let` is the counted call `let`
from the caller worlds of `above` (`countedCallLetRecursive`,
`countedCallLetRecursive_of_lowering`); `unreach` has no run to a returned
result (`countedUnreachableRecursive`); a nonpersistent increment, which only `counted = true`
admits, is the counted step at headroom `0` (`countedIncRecursive_zero`), where a count without
room saturates to `RefCount.stuck`; a partial application, which only `counted = true` admits, is
the counted step that writes the fresh closure's count `1` (`countedPapLetRecursive`); a once read
is the counted read of its filled cell (`countedOnceReadLetRecursive`); a ground read and a scalar
ground read are the counted reads of the global of their static (`countedGroundReadLetRecursive`,
`countedScalarGroundReadLetRecursive`); a tag update and an object store, which only
`counted = true` admits, are the counted calls of the header's `lean_ctor_set_tag` and
`lean_ctor_set` (`countedSetTagRecursive`, `countedObjectSetRecursive` for a local value,
`countedErasedObjectSetRecursive` for the erased value); a call of another declaration of `P` with
a void parameter (`ordinaryMemberCall`) is the counted call `let` from the arguments that its C
function takes (`countedOrdinaryCallLetRecursive`, from `entries`). When `tails = true`, a self
tail call (direct or buffered) is `JoinedCallee.selfTailLetWith` (`selfTailBufferedLetWith`) at
the counted frame, from the restarts of the self tail calls at `_start` at every continuation under
`CountsReady headroom` at the call, to the counted result relation (`restarts`,
`SelfTailRestartWith`); at `tails = false` there is no self tail call and `restarts` holds by
default.
-/
theorem countedReturnRecursiveAbove
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (refined : CountedCallsRefineAbove above program runtime projectionIds P functions headroom R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells tails false code)
    {calls : Bool}
    (keeps :
      counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (guarded : counted = true → Runtime.setsGuarded calls [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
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
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [CountsReady headroom, fun _ _ _ => True]
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime { primitives with call := R } projectionIds
                continuation.callContinuation targetLocals rootAllocation finalHeadroom)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code := by
  intro valid avoids below unreserved _ _ _ _ _ located counts _
  exact countedReturnRecursiveGuarded (Q := counted = true) checkedProgramInput
    baseContext_eq closed keeps refined entries room le atZero id ready returnsReady valueTyped
    filled onceReads placed staticReads aboveAt restarts valid avoids below unreserved located
    counts fun allowed => ⟨[], [], trivial, guarded allowed, fun _ absent => nomatch absent⟩

/--
**The counted simulation of a certified body that reads statics and once cells, to its return.**

`framedLocatedRecursive` (`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified` (`checkedProgramInput`),
emitted in the context of the function section `resolved` (`baseContext_eq`). For every call
relation `R` contained in the closed calls of `P` over `primitives` whose typed calls are counted
runs from `headroom` to `headroom` (`CountedCallsRefine P functions headroom R`), when the
callee's name is the name of a declaration of `P` and another declaration of `P` has a different
name also from the arguments that the C functions take (`entries`), where a new object's count `1`
has room for `headroom` (`room`), every body `code` certified by
`CalleeBodyReadyWith … counted statics.pointers cells false false` whose returns have the
representation of `returnType`, at headroom `0` when `counted = true` (`atZero`), has a counted
simulation in `callee.lowered` from `headroom` to every final headroom `finalHeadroom ≤ headroom` at
the fact `True`, whose result relation keeps the counts (`CountedReturnRecursive`), over the
primitives with calls `R`, for every returned source result, at every function and execution
continuation, entry locals, root world, `reserved` blocks, root memory and join environment, when
for every entry `(c, type, slot, cell)` of the table `cells` and source values `value`, the value of
`c` has the IR type `type` (`valueTyped`), the cell is filled with it at the root frame of
`reserved` and `rootMemory` for every initializer symbol of the program (`RootFrame.OnceFilled`,
`filled`), and every call of `c` under `R` leaves the state unchanged and returns it (`onceReads`),
and the table `statics` is placed at the root frame (`StaticValues.PlacedAt`, `placed`) and every
call of the name of one of its entries under `R` leaves the state unchanged and returns its value in
`statics` (`staticReads`); at the empty table both hold. The steps are
the counted forms of the steps of `framedLocatedRecursive`; `unreach` has no run to a returned
result (`countedUnreachableRecursive`); a nonpersistent increment, which only `counted = true`
admits, is the counted step at headroom `0` (`countedIncRecursive_zero`), where a count without
room saturates to `RefCount.stuck`; a partial application, which only `counted = true` admits, is
the counted step that writes the fresh closure's count `1` (`countedPapLetRecursive`); a once read
is the counted read of its filled cell (`countedOnceReadLetRecursive`); a ground read and a scalar
ground read are the counted reads of the global of their static (`countedGroundReadLetRecursive`,
`countedScalarGroundReadLetRecursive`); a tag update and an object store, which only
`counted = true` admits, are the counted calls of the header's `lean_ctor_set_tag` and
`lean_ctor_set` (`countedSetTagRecursive`, `countedObjectSetRecursive` for a local value,
`countedErasedObjectSetRecursive` for the erased value).
It is `countedReturnRecursiveAbove` at the premise that always holds (`CountedCallsRefine.above`).
-/
theorem countedReturnRecursive
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CountedCallsRefineEntries program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells false false code)
    {calls : Bool}
    (keeps :
      counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (guarded : counted = true → Runtime.setsGuarded calls [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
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
          finalState = state ∧ result = statics.value entry.1) :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code :=
  countedReturnRecursiveAbove (above := fun _ _ _ => True) checkedProgramInput baseContext_eq
    closed refined.above (fun caller others => (entries caller others).above) room le atZero ready
    keeps guarded returnsReady valueTyped filled
    onceReads placed staticReads (fun _ _ => trivial)

end CountedReturnRecursiveGuarded

end CalleeBodyReadyWith

namespace CalleeBodyReady

/--
**The counted simulation of a certified body to its return.**

`CalleeBodyReadyWith.countedReturnRecursive` at `counted = false`: `framedLocatedRecursive`
(`Body/Callee.lean`) with counts: let `callee` be a generated function of
the module `P` in the checked program `program` assembled from `certified`
(`checkedProgramInput`), emitted in the context of the function section `resolved`
(`baseContext_eq`). For every call relation `R` contained in the closed calls of `P` over
`primitives` whose typed calls are counted runs from `headroom` to `headroom`
(`CountedCallsRefine P functions headroom R`), where a new object's count `1` has room for
`headroom` (`room`), every body `code` certified by `CalleeBodyReady` whose returns have the
representation of `returnType` has a counted simulation in `callee.lowered` from `headroom` to
every final headroom `finalHeadroom ≤ headroom` at the fact `True`, whose result relation keeps
the counts (`CountedReturnRecursive`), over the primitives with calls `R`, for every returned
source result, at every function and execution continuation, entry locals, root world, `reserved`
blocks, root memory and join environment. The steps are the counted forms of the steps of
`framedLocatedRecursive`; `unreach` has no run to a returned result
(`countedUnreachableRecursive`).
-/
theorem countedReturnRecursive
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
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CountedCallsRefine program runtime projectionIds P functions headroom R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions headroom R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    CountedReturnRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins (.returned result bodyState)
      headroom finalHeadroom (fun _ => True) code :=
  CalleeBodyReadyWith.countedReturnRecursive checkedProgramInput baseContext_eq closed refined
    (fun _ _ => entries) room le (fun counted_eq => absurd counted_eq Bool.false_ne_true) ready
    (calls := true) (fun counted_eq => absurd counted_eq Bool.false_ne_true)
    (fun counted_eq => absurd counted_eq Bool.false_ne_true) returnsReady
    (statics := ⟨[], fun _ => .tagged 0⟩) (value := fun _ => .tagged 0)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member)

end CalleeBodyReady

/--
`CountedBodyRefines program runtime projectionIds primitives function declaration code headroom`:
the Clight function `function` refines the impure LCNF body `code` of the declaration
`declaration` over the primitives `primitives`, with the counts at both ends: every terminating
run of `code` over `primitives`, entered with arguments of the parameter types of `declaration`
bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, is a
`CountedClightCallRun` of `function` from `headroom` to `headroom` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`), the arguments that the C
function takes, from `state` to `Source.Model.leave state bodyState`, whose result has the
generated type of the result type of `declaration`: from every caller memory related to `state`
with `CountsReady headroom`, the call returns to the caller's frame in a memory related to the
final state with `CountsReady headroom`. Over the primitives whose calls are the closed calls of a
module it is the claim that a member certified by another route brings to the knot
(`GivenCountedAt`).
-/
def CountedBodyRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom : Nat) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (Runtime.model primitives) .empty entryState code (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) headroom headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`GivenCountedAt program runtime projectionIds P primitives functions signatures headroom`: every
declaration `d` of the module `P` with a body `body` and no signature, whose name `functions` maps
to the Clight function `function`, comes with its refinement: `function` has one C parameter per
parameter of `d` that is not void, and refines `body` under the closed calls of `P` over
`primitives.call` (`Source.closedCall`) with the counts at both ends at `headroom`
(`CountedBodyRefines`). It holds when `functions` maps no such declaration
(`ReadySignaturesAt.givenCountedAt`).
-/
def GivenCountedAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (signatures : Name → Option (CallSignature program runtime)) (headroom : Nat) : Prop :=
  ∀ d ∈ P, ∀ body, d.value = .code body → signatures d.name = none →
    ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length ∧
        CountedBodyRefines program runtime projectionIds
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave }
          function d body headroom

/--
**Closed calls that refine from their entries give the members (compiler IR → C refinement).**

When the typed closed calls of the module `P` over `primitives.call`, whose names are distinct
(`nodup`), are `CountedCallsRefineEntries` at `headroom` for `functions` (`refines`, which
`CertifiedSignaturesAt.countedCallsRefineEntries` gives), and `functions` maps the names of the
declarations of `P` to functions with one C parameter per parameter that is not void (`lengths`),
every declaration of `P` is given at `headroom` for all signatures (`GivenCountedAt`): a run of its
body is a closed call of its name (`Source.closedCall_body`), a counted run from the entries of the
arguments at its parameters that are not void. A module certified by the knot gives its members to
the knot of the same module.
-/
theorem GivenCountedAt.of_countedCallsRefineEntries {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function} {headroom : Nat}
    (nodup : (P.map (·.name)).Nodup)
    (refines :
      CountedCallsRefineEntries program runtime projectionIds P functions headroom
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (lengths :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (signatures : Name → Option (CallSignature program runtime)) :
    GivenCountedAt program runtime projectionIds P primitives functions signatures headroom := by
  intro d member body value _ function lookup
  refine ⟨lengths d member function lookup, ?_⟩
  intro arguments state entryState result bodyState typed bound execution
  have named : ∀ {other}, other ∈ P → other.name = d.name → other = d := fun otherMem named =>
    Source.eq_of_mem_of_name_eq nodup otherMem member named
  obtain ⟨_, run⟩ :=
    refines d.name arguments state (Source.Model.leave state bodyState) result
      ⟨fun _ otherMem otherNamed => by cases named otherMem otherNamed; exact typed,
        Source.closedCall_body member value
          ((Source.bindParams_withCall (rt := Runtime.model primitives)
            (Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave) _ _ _).symm.trans bound)
          execution⟩
      function lookup
  rcases run with ⟨other, otherMem, otherNamed, run⟩ | ⟨undeclared, _⟩
  · cases named otherMem otherNamed
    exact run.mono
      (fun typedResult => by
        obtain ⟨other, otherMem, otherNamed, typedResult⟩ := typedResult ⟨_, member, rfl⟩
        cases named otherMem otherNamed
        exact typedResult)
      (Nat.le_refl _) (Nat.le_refl _)
  · exact absurd rfl (undeclared d member)

/--
`CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
signatures`: the signatures `signatures` of the module `P` are generated callees with certified
bodies at cost `0`, and the typed primitive calls are counted runs:

* the program is the one assembled from `certified` (`checkedProgramInput`);
* every signature has cost `0` (`cost_eq`); its callee's declaration is a declaration of `P` with
  its name (`member`, `name_eq`) and every declaration of `P` with that name
  (`declaration_eq`); `functions` maps its name to the callee's lowered function
  (`functionLookup`); the callee is emitted in the context of the function section of `certified`
  (`baseContext_eq`) and its body is certified (`ready`, `BodyReadyWith … counted [] [] false false
  applies`: `CalleeBodyReadyAt … counted` at the default `applies = false`,
  and a body that may apply
  closures at `applies = true`, whose calls refine at the closure heap relation only,
  `ReadySignaturesAt.countedCallsAt`);
* no primitive call answers the name of a signature (`primitive`);
* the typed calls of `primitives.call` are `CountedCallsRefine` at every headroom with
  `HeadroomFits` (`primitiveRuns`).

The declarations of `P` without a signature are not constrained here: `ReadySignaturesAt` adds that
`functions` maps none of them with a body, and the knot of the signatures with the other mapped
declarations takes their refinements as `GivenCountedAt`.

The counted bodies of the signatures (`countedBodiesOn`, `countedCallsRefine`,
`countedCallsRefineEntries`) also ask that every primitive call at the name of a declaration of `P`
be at declarations without void parameters (`DeclaredNonvoid P primitives.call`): a declaration
without a signature and with a void parameter may have a C function that takes fewer arguments
than the call has, so a primitive run of it from all the arguments is not a run from the arguments
that the C function takes.

A definition of the interface, no compilation claim.
-/
structure CertifiedSignaturesAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (counted : Bool) (signatures : Name → Option (CallSignature program runtime))
    (applies : Bool := false) : Prop where
  /-- The program is the one assembled from `certified`. -/
  checkedProgramInput : program.input = certified.program
  /-- Every signature has cost `0`. -/
  cost_eq : ∀ {name signature}, signatures name = some signature → signature.cost = 0
  /-- The callee's declaration of a signature is a declaration of `P`. -/
  member :
    ∀ {name signature}, signatures name = some signature → signature.callee.declaration ∈ P
  /-- The callee's declaration of a signature has the signature's name. -/
  name_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.declaration.name = name
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- `functions` maps the name of a signature to its callee's lowered function. -/
  functionLookup :
    ∀ {name signature}, signatures name = some signature →
      functions name = some signature.callee.lowered.function
  /-- The callee of a signature is emitted in the context of the function section. -/
  baseContext_eq :
    ∀ {name signature}, signatures name = some signature →
      signature.callee.baseContext = resolved.context runtimeBoundary
  /-- The body of the callee of a signature is certified. -/
  ready :
    ∀ {name signature}, signatures name = some signature →
      BodyReadyWith certified program runtime projectionIds P primitives functions
        signature.callee counted [] [] false false applies signature.callee.code
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The typed primitive calls are counted runs at every headroom with room. -/
  primitiveRuns :
    ∀ headroom, HeadroomFits headroom →
      CountedCallsRefine program runtime projectionIds P functions headroom primitives.call
  /-- At `counted = true`, for some flag `calls`, the primitives keep counted objects counted,
  calls and closure applications too at `calls = true` (`Primitives.KeepsCountedAt`), and the body
  of the callee of every signature passes the setter check `setsGuarded calls`. -/
  guarded :
    counted = true → ∃ calls, primitives.KeepsCountedAt calls ∧
      ∀ {name signature}, signatures name = some signature →
        Runtime.setsGuarded calls [] [] signature.callee.code = true :=
    by exact fun allowed => absurd allowed Bool.false_ne_true

/--
`ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
signatures`: the signatures `signatures` of the module `P` are generated callees with certified
bodies at cost `0` (`CertifiedSignaturesAt`), and `functions` maps no declaration of `P` with a
body and no signature (`unmapped`), so the calls that `functions` maps are the calls of the
signatures and the primitive calls, which are counted runs. A definition of the interface, no claim
level.
-/
structure ReadySignaturesAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (counted : Bool) (signatures : Name → Option (CallSignature program runtime))
    (applies : Bool := false) : Prop
    extends
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies where
  /-- `functions` maps no declaration of `P` with a body and no signature. -/
  unmapped :
    ∀ d ∈ P, ∀ body, d.value = .code body → signatures d.name = none → functions d.name = none

/--
**Signatures of the generated callees of a module, for all programs and every predicate.** Let
every declaration `d` of the module `P`, whose names are distinct (`nodup`), have a generated
callee of `d` emitted in the context of the function section, whose lowered function `functions`
maps the name of `d` to, and which satisfies `good` (`callees`). Then the signatures that map the
name of each declaration of `P` to such a callee at cost `0`, and no other name, have cost `0`,
callees whose declarations are the declarations of `P` with their names, the functions of
`functions`, the context of the function section and `good`; they map the names of the
declarations of `P` and no other name.
-/
theorem CallSignature.exists_of_callees {program : CheckedProgram} {runtime : Runtime.Interface}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    (good : GeneratedCallee program runtime → Prop)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧ good callee)
    (nodup : (P.map (·.name)).Nodup) :
    ∃ signatures : Name → Option (CallSignature program runtime),
      (∀ {name signature}, signatures name = some signature →
        signature.cost = 0 ∧ signature.callee.declaration ∈ P ∧
          signature.callee.declaration.name = name ∧
          (∀ d ∈ P, d.name = name → d = signature.callee.declaration) ∧
          functions name = some signature.callee.lowered.function ∧
          signature.callee.baseContext = resolved.context runtimeBoundary ∧
          good signature.callee) ∧
      (∀ name, (∀ d ∈ P, d.name ≠ name) → signatures name = none) ∧
      ∀ d ∈ P, signatures d.name = none → False := by
  classical
  have choice := fun d (mem : d ∈ P) => Classical.choose_spec (callees d mem)
  obtain ⟨signatures, signatures_eq⟩ :
      ∃ signatures : Name → Option (CallSignature program runtime), ∀ name,
        signatures name =
          if named : ∃ d, d ∈ P ∧ d.name = name then
            some ⟨Classical.choose (callees _ (Classical.choose_spec named).1), 0⟩
          else none :=
    ⟨_, fun _ => rfl⟩
  have signature_eq : ∀ {name signature}, signatures name = some signature →
      ∃ (d : Decl .impure) (mem : d ∈ P), d.name = name ∧
        signature = ⟨Classical.choose (callees d mem), 0⟩ := by
    intro name signature some_eq
    rw [signatures_eq] at some_eq
    split at some_eq
    · next named =>
        exact ⟨Classical.choose named, (Classical.choose_spec named).1,
          (Classical.choose_spec named).2, (Option.some.inj some_eq).symm⟩
    · cases some_eq
  refine ⟨signatures, fun some_eq => ?_, fun name unnamed => ?_, fun d mem none_eq => ?_⟩
  · obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    dsimp only
    refine ⟨rfl, ?_, ?_, fun other otherMem named => ?_, (choice d mem).2.2.1, (choice d mem).2.1,
      (choice d mem).2.2.2⟩
    · rw [(choice d mem).1]
      exact mem
    · rw [(choice d mem).1]
    · rw [(choice d mem).1]
      exact Source.eq_of_mem_of_name_eq nodup otherMem mem named
  · rw [signatures_eq, dite_eq_right]
    rintro ⟨d, mem, named⟩
    exact unnamed d mem named
  · rw [signatures_eq, dite_eq_left ⟨d, mem, rfl⟩] at none_eq
    cases none_eq

namespace CertifiedSignaturesAt

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}

/--
**A module whose chosen declarations have certified callees has certified signatures.**

Let the program be assembled from `certified` (`checkedProgramInput`), and let every declaration
`d` of the module `P`, whose names are distinct (`nodup`), that satisfies `chosen` have a
generated callee of `d` emitted in the context of the function section, whose lowered function
`functions` maps the name of `d` to and whose body is `CalleeBodyReadyAt … counted` (`callees`).
Let no primitive call answer the name of a declaration of `P` (`primitive`), let the typed
primitive calls be `CountedCallsRefine` at every headroom with `HeadroomFits` (`primitiveRuns`),
and at `counted = true` let the primitives keep counted objects counted at some flag `calls` and
the bodies of the chosen declarations pass the setter check `setsGuarded calls` (`guarded`). Then
the signatures that map the name of each chosen declaration of `P` to a callee of it at cost `0`,
and no other name, are certified (`CertifiedSignaturesAt … counted`), and no declaration of `P`
whose name has no signature is chosen, by `CallSignature.exists_of_callees` at the chosen
declarations. No claim level: the interface holds.
-/
theorem exists_of_chosen
    (checkedProgramInput : program.input = certified.program)
    {applies : Bool} (chosen : Decl .impure → Prop)
    (callees :
      ∀ d ∈ P, chosen d → ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          BodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted [] [] false false applies callee.code)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefine program runtime projectionIds P functions headroom primitives.call)
    (guarded :
      counted = true → ∃ calls, primitives.KeepsCountedAt calls ∧
        ∀ d ∈ P, chosen d → ∀ body, d.value = .code body →
          Runtime.setsGuarded calls [] [] body = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ∃ signatures,
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
          signatures applies ∧
        ∀ d ∈ P, signatures d.name = none → ¬chosen d := by
  classical
  have mem_chosen : ∀ {d}, d ∈ P.filter (fun d => decide (chosen d)) ↔ d ∈ P ∧ chosen d := by
    intro d
    simp only [List.mem_filter, decide_eq_true_eq]
  obtain ⟨signatures, facts, unnamed, named⟩ :=
    CallSignature.exists_of_callees
      (fun callee : GeneratedCallee program runtime => BodyReadyWith certified program runtime
        projectionIds P primitives functions callee counted [] [] false false applies callee.code)
      (fun d mem => callees d (mem_chosen.1 mem).1 (mem_chosen.1 mem).2)
      ((List.Sublist.map (fun d : Decl .impure => d.name) List.filter_sublist).nodup nodup)
  exact ⟨signatures,
    { checkedProgramInput := checkedProgramInput
      cost_eq := fun some_eq => (facts some_eq).1
      member := fun some_eq => (mem_chosen.1 (facts some_eq).2.1).1
      name_eq := fun some_eq => (facts some_eq).2.2.1
      declaration_eq := fun _ _ some_eq d mem named =>
        Source.eq_of_mem_of_name_eq nodup mem (mem_chosen.1 (facts some_eq).2.1).1
          (named.trans (facts some_eq).2.2.1.symm)
      functionLookup := fun some_eq => (facts some_eq).2.2.2.2.1
      baseContext_eq := fun some_eq => (facts some_eq).2.2.2.2.2.1
      ready := fun some_eq => (facts some_eq).2.2.2.2.2.2
      primitive := fun name arguments state finalState result call =>
        unnamed name fun d mem =>
          primitive name arguments state finalState result call d (mem_chosen.1 mem).1
      primitiveRuns := primitiveRuns
      guarded := fun allowed =>
        let ⟨calls, keeps, checked⟩ := guarded allowed
        ⟨calls, keeps, fun {_ signature} some_eq =>
          checked _ (mem_chosen.1 (facts some_eq).2.1).1 (mem_chosen.1 (facts some_eq).2.1).2 _
            signature.callee.value⟩ },
    fun d mem none_eq isChosen => named d (mem_chosen.2 ⟨mem, isChosen⟩) none_eq⟩

/--
**Counted calls at the signatures give `CountedCallsRefine` (compiler IR → C refinement).**

For certified signatures (`CertifiedSignaturesAt`) whose other declarations of `P` that `functions`
maps refine with counts at `headroom` (`given`, `GivenCountedAt`), and a call relation `R` of
closed calls of `P` over `primitives.call` that is `CountedCallsOn … headrooms signatures`, the
typed calls of `R` are `CountedCallsRefine` at `headroom` when `headrooms headroom` and
`HeadroomFits headroom`: a call of the name of a signature is a counted run of its callee from
`headroom + 0` to `headroom`; another call that `functions` maps is a primitive call
(`Source.closedCall_cases`), a counted run by `primitiveRuns`, or a run of the body of a
declaration of `P` without a signature under the closed calls, a counted run by `given` from the
arguments that its C function takes, which are all the arguments when it has no void parameter
(`CountedClightCallRun.allArguments`).
-/
theorem countedCallsRefine_of_countedCallsOn
    (signed :
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    {headroom : Nat}
    (given :
      GivenCountedAt program runtime projectionIds P primitives functions signatures headroom)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headrooms : Nat → Prop}
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures)
    (admitted : headrooms headroom) (fits : HeadroomFits headroom) :
    CountedCallsRefine program runtime projectionIds P functions headroom R := by
  intro name arguments state finalState result typedCall function lookup
  obtain ⟨typed, call⟩ := typedCall
  cases signature_eq : signatures name with
  | some signature =>
      have cost := signed.cost_eq signature_eq
      obtain ⟨reads, runs⟩ :=
        calls signature_eq (typed _ (signed.member signature_eq) (signed.name_eq signature_eq))
          call
      rw [signed.functionLookup signature_eq] at lookup
      cases lookup
      have run := runs headroom admitted (by rw [cost, Nat.add_zero]; exact fits)
      rw [cost, Nat.add_zero] at run
      exact
        ⟨reads,
          (run.allArguments
            (typed _ (signed.member signature_eq) (signed.name_eq signature_eq))
            signature.callee.parameters_length).mono
            (fun typedResult _ =>
              ⟨_, signed.member signature_eq, signed.name_eq signature_eq, typedResult⟩)
            (Nat.le_refl _) (Nat.le_refl _)⟩
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ call) with
        primitive | ⟨d, member, rfl, body, value, entryState, bodyState, bound, execution, rfl⟩
      · exact signed.primitiveRuns headroom fits _ _ _ _ _ ⟨typed, primitive⟩ function lookup
      · obtain ⟨length, refines⟩ := given d member body value signature_eq function lookup
        exact
          ⟨fun _ => rfl,
            ((refines _ _ _ _ _ (typed d member rfl)
              ((Source.bindParams_withCall (rt := Runtime.model primitives)
                (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave) _ _ _).trans bound)
              execution).allArguments (typed d member rfl) length).mono
              (fun typedResult _ => ⟨d, member, rfl, typedResult⟩) (Nat.le_refl _)
              (Nat.le_refl _)⟩

/--
**Counted calls at the signatures give `CountedCallsRefineEntries` (compiler IR → C refinement).**

`countedCallsRefine_of_countedCallsOn` from the arguments that the C functions take: a call of
the name of a signature is a counted run of its callee from the entries of the arguments at the
parameters of its declaration that are not void, the declaration of `P` with that name; a call of
another declaration of `P` that `functions` maps is a counted run from the same entries by
`given`; another call that `functions` maps is a primitive call, a counted run from all the
arguments by `primitiveRuns`, which are the arguments that the C function takes since the
declarations of `P` with its name have no void parameter (`nonvoid`,
`EntriesRun.of_declaredNonvoid`).
-/
theorem countedCallsRefineEntries_of_countedCallsOn
    (signed :
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headrooms : Nat → Prop} {headroom : Nat}
    (given :
      GivenCountedAt program runtime projectionIds P primitives functions signatures headroom)
    (admitted : headrooms headroom) (fits : HeadroomFits headroom)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom R := by
  intro name arguments state finalState result typedCall function lookup
  obtain ⟨typed, call⟩ := typedCall
  cases signature_eq : signatures name with
  | some signature =>
      have cost := signed.cost_eq signature_eq
      obtain ⟨reads, runs⟩ :=
        calls signature_eq (typed _ (signed.member signature_eq) (signed.name_eq signature_eq))
          call
      rw [signed.functionLookup signature_eq] at lookup
      cases lookup
      have run := runs headroom admitted (by rw [cost, Nat.add_zero]; exact fits)
      rw [cost, Nat.add_zero] at run
      exact
        ⟨reads,
          .inl ⟨_, signed.member signature_eq, signed.name_eq signature_eq,
            run.mono
              (fun typedResult _ =>
                ⟨_, signed.member signature_eq, signed.name_eq signature_eq, typedResult⟩)
              (Nat.le_refl _) (Nat.le_refl _)⟩⟩
  | none =>
      rcases Source.closedCall_cases (closed _ _ _ _ _ call) with
        primitive | ⟨d, member, rfl, body, value, entryState, bodyState, bound, execution, rfl⟩
      · obtain ⟨reads, run⟩ :=
          signed.primitiveRuns headroom fits _ _ _ _ _ ⟨typed, primitive⟩ function lookup
        exact ⟨reads, EntriesRun.of_declaredNonvoid (nonvoid _ _ _ _ _ primitive) run⟩
      · obtain ⟨_, refines⟩ := given d member body value signature_eq function lookup
        exact
          ⟨fun _ => rfl,
            .inl ⟨d, member, rfl,
              (refines _ _ _ _ _ (typed d member rfl)
                ((Source.bindParams_withCall (rt := Runtime.model primitives)
                  (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                    Source.Model.enter Source.Model.leave) _ _ _).trans bound)
                execution).mono
                (fun typedResult _ => ⟨d, member, rfl, typedResult⟩) (Nat.le_refl _)
                (Nat.le_refl _)⟩⟩

/--
**A module with certified signatures has counted bodies (compiler IR → C refinement).**

For certified signatures (`CertifiedSignaturesAt … counted`) whose other declarations of `P` that
`functions` maps refine with counts at every headroom of `headrooms` (`given`), the module `P` over
`primitives` has counted bodies at `headrooms` for `signatures` (`CountedBodiesOn`), whose
headrooms are `0` when `counted = true` (`atZero`): under a call relation `R` of closed calls that
is `CountedCallsOn … headrooms`, its typed calls are `CountedCallsRefine` at every admitted
headroom with room (`countedCallsRefine_of_countedCallsOn`), and `CountedCallsRefineEntries` when
the primitive calls at the names of declarations of `P` are at declarations without void
parameters (`nonvoid`, `countedCallsRefineEntries_of_countedCallsOn`), so the certified body of
each signature has a counted simulation from that headroom to itself
(`CalleeBodyReadyWith.countedReturnRecursive`), a `CountedBodyOn`
(`CountedBodyOn.of_countedReturnRecursive`).
-/
theorem countedBodiesOn
    (signed :
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    (headrooms : Nat → Prop)
    (given :
      ∀ headroom, headrooms headroom →
        GivenCountedAt program runtime projectionIds P primitives functions signatures headroom)
    (atZero : counted = true → ∀ headroom, headrooms headroom → headroom = 0) :
    CountedBodiesOn program runtime projectionIds primitives P headrooms signatures where
  declaration_eq := signed.declaration_eq
  primitive := signed.primitive
  body R closed calls _ signature signature_eq :=
    CountedBodyOn.of_countedReturnRecursive fun _ _ headroom admitted fits _ _ _ _ _ => by
      rw [signed.cost_eq signature_eq, Nat.add_zero] at fits ⊢
      obtain ⟨guardCalls, keeps, checked⟩ :
          ∃ guardCalls, (counted = true → primitives.KeepsCountedAt guardCalls) ∧
            (counted = true →
              Runtime.setsGuarded guardCalls [] [] signature.callee.code = true) := by
        cases counted
        · exact ⟨true, fun allowed => absurd allowed Bool.false_ne_true,
            fun allowed => absurd allowed Bool.false_ne_true⟩
        · obtain ⟨guardCalls, keeps, checked⟩ := signed.guarded rfl
          exact ⟨guardCalls, fun _ => keeps, fun _ => checked signature_eq⟩
      exact
        CalleeBodyReadyWith.countedReturnRecursive signed.checkedProgramInput
          (signed.baseContext_eq signature_eq) closed
          (signed.countedCallsRefine_of_countedCallsOn (given headroom admitted) closed calls
            admitted fits)
          (fun _ _ =>
            signed.countedCallsRefineEntries_of_countedCallsOn nonvoid (given headroom admitted)
              admitted fits closed calls)
          fits
          (Nat.le_refl _) (fun counted_eq => atZero counted_eq headroom admitted)
          (signed.ready signature_eq) (calls := guardCalls)
          (fun allowed => (keeps allowed).closedCall closed) checked
          signature.callee.returnTypesReady (statics := ⟨[], fun _ => .tagged 0⟩)
          (value := fun _ => .tagged 0)
          (fun _ member => nomatch member) (fun member => nomatch member)
          (fun _ member => nomatch member) (fun _ member => nomatch member)
          (fun _ member => nomatch member)

/--
**The closed calls of a module of certified and given members refine with counts (claim
compiler IR → C refinement).**

For certified signatures (`CertifiedSignaturesAt … counted`) whose other declarations of `P` that
`functions` maps refine with counts at `headroom` under the closed calls (`given`,
`GivenCountedAt`), the typed closed calls of `P` over `primitives.call` (`Source.closedCall`) are
`CountedCallsRefine` at `headroom` when `HeadroomFits headroom`, and at headroom `0` when
`counted = true` (`atZero`), when the primitive calls at the names of declarations of `P` are at
declarations without void parameters (`nonvoid`): the knot `CountedBodiesOn.countedCalls` (by
`Source.closedCall_induction`) on `countedBodiesOn` at the single headroom `headroom`, then
`countedCallsRefine_of_countedCallsOn`. A caller is certified this way from the refinements of
its callees, given with the counts at both ends. No floor is assumed on the counts of the caller's
heap: at headroom `0` the entry asks `CountsReady 0`, where a full count saturates to
`RefCount.stuck`.
-/
theorem countedCallsRefine
    (signed :
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call) {headroom : Nat}
    (given :
      GivenCountedAt program runtime projectionIds P primitives functions signatures headroom)
    (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefine program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  signed.countedCallsRefine_of_countedCallsOn given (fun _ _ _ _ _ call => call)
    (signed.countedBodiesOn nonvoid (· = headroom) (fun _ admitted => admitted ▸ given)
      fun counted_eq _ admitted => admitted.trans (atZero counted_eq)).countedCalls rfl fits

/--
**The closed calls of a module of certified and given members refine from their entries (claim
compiler IR → C refinement).**

`countedCallsRefine` from the arguments that the C functions take: for certified signatures whose
other mapped declarations of `P` refine with counts at `headroom` (`given`), the typed closed calls
of `P` over `primitives.call` are `CountedCallsRefineEntries` at `headroom` when
`HeadroomFits headroom`, and at headroom `0` when `counted = true` (`atZero`), when the primitive
calls at the names of declarations of `P` are at declarations without void parameters
(`nonvoid`), by the same knot and `countedCallsRefineEntries_of_countedCallsOn`.
-/
theorem countedCallsRefineEntries
    (signed :
      CertifiedSignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call) {headroom : Nat}
    (given :
      GivenCountedAt program runtime projectionIds P primitives functions signatures headroom)
    (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  signed.countedCallsRefineEntries_of_countedCallsOn nonvoid (headrooms := (· = headroom)) given
    rfl fits (fun _ _ _ _ _ call => call)
    (signed.countedBodiesOn nonvoid (· = headroom) (fun _ admitted => admitted ▸ given)
      fun counted_eq _ admitted => admitted.trans (atZero counted_eq)).countedCalls

end CertifiedSignaturesAt

namespace ReadySignaturesAt

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}

/--
**A module whose mapped declarations have certified callees has ready signatures.**

Let the program be assembled from `certified` (`checkedProgramInput`), and let every declaration
`d` of the module `P`, whose names are distinct (`nodup`), whose name `functions` maps, have a
generated callee of `d` emitted in the context of the function section, whose lowered function
`functions` maps the name of `d` to and whose body is `CalleeBodyReadyAt … counted` (`callees`).
Let no primitive call answer the name of a declaration of `P` (`primitive`), and let the typed
primitive calls be `CountedCallsRefine` at every headroom with `HeadroomFits` (`primitiveRuns`).
Then the signatures that map the name of each declaration of `P` that `functions` maps to a callee
of it at cost `0`, and no other name, are ready (`ReadySignaturesAt … counted`), by
`CertifiedSignaturesAt.exists_of_chosen` at those declarations. The declarations of `P` whose names
`functions` does not map are the callees of other routes. No claim level: the interface holds.
-/
theorem exists_of_mapped {applies : Bool}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, functions d.name ≠ none → ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          BodyReadyWith certified program runtime projectionIds P primitives functions callee
            counted [] [] false false applies callee.code)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefine program runtime projectionIds P functions headroom primitives.call)
    (guarded :
      counted = true → ∃ calls, primitives.KeepsCountedAt calls ∧
        ∀ d ∈ P, functions d.name ≠ none → ∀ body, d.value = .code body →
          Runtime.setsGuarded calls [] [] body = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ∃ signatures,
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures applies :=
  let ⟨signatures, signed, unchosen⟩ :=
    CertifiedSignaturesAt.exists_of_chosen checkedProgramInput (fun d => functions d.name ≠ none)
      callees nodup primitive primitiveRuns guarded
  ⟨signatures,
    { signed with
      unmapped := fun d mem _ _ none_eq => Classical.byContradiction (unchosen d mem none_eq) }⟩

/--
**A module whose declarations have certified callees has ready signatures.**

Let the program be assembled from `certified` (`checkedProgramInput`), and let every declaration
`d` of the module `P`, whose names are distinct (`nodup`), have a generated callee of `d` emitted
in the context of the function section, whose lowered function `functions` maps the name of `d`
to and whose body is `CalleeBodyReadyAt … counted` (`callees`). Let no primitive call answer the
name of a declaration of `P` (`primitive`), and let the typed primitive calls be
`CountedCallsRefine` at every headroom with `HeadroomFits` (`primitiveRuns`). Then the signatures
that map the name of each declaration of `P` to a callee of it at cost `0`, and no other name, are
ready (`ReadySignaturesAt … counted`): `exists_of_mapped`, where `functions` maps every
declaration. No claim level: the interface holds.
-/
theorem exists_of_callees
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
            counted [] callee.code)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      ∀ headroom, HeadroomFits headroom →
        CountedCallsRefine program runtime projectionIds P functions headroom primitives.call)
    (keeps : counted = true → primitives.KeepsCounted :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (guarded :
      counted = true → ∀ d ∈ P, ∀ body, d.value = .code body →
        Runtime.setsGuarded true [] [] body = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ∃ signatures,
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures :=
  exists_of_mapped checkedProgramInput (fun d mem _ => callees d mem) nodup primitive primitiveRuns
    fun allowed => ⟨true, keeps allowed, fun d mem _ => guarded allowed d mem⟩

/--
**Ready signatures leave no member to give (no compilation claim).**

For ready signatures (`ReadySignaturesAt`), `functions` maps no declaration of `P` with a body and
no signature (`unmapped`), so `GivenCountedAt` holds at every headroom: the knot of
`CertifiedSignaturesAt` needs no given member.
-/
theorem givenCountedAt
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (headroom : Nat) :
    GivenCountedAt program runtime projectionIds P primitives functions signatures headroom :=
  fun d member body value none_eq _ lookup => by
    rw [readies.unmapped d member body value none_eq] at lookup
    cases lookup

/--
**Counted calls at the signatures give `CountedCallsRefine` (compiler IR → C refinement).**

`CertifiedSignaturesAt.countedCallsRefine_of_countedCallsOn` for ready signatures
(`ReadySignaturesAt`), which leave no member to give (`givenCountedAt`): for a call relation `R` of
closed calls of `P` over `primitives.call` that is `CountedCallsOn … headrooms signatures`, the
typed calls of `R` are `CountedCallsRefine` at every headroom of `headrooms` with
`HeadroomFits headroom`.
-/
theorem countedCallsRefine_of_countedCallsOn
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headrooms : Nat → Prop}
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures)
    {headroom : Nat} (admitted : headrooms headroom) (fits : HeadroomFits headroom) :
    CountedCallsRefine program runtime projectionIds P functions headroom R :=
  readies.toCertifiedSignaturesAt.countedCallsRefine_of_countedCallsOn
    (readies.givenCountedAt headroom) closed calls admitted fits

/--
**Counted calls at the signatures give `CountedCallsRefineEntries` (compiler IR → C refinement).**

`CertifiedSignaturesAt.countedCallsRefineEntries_of_countedCallsOn` for ready signatures
(`givenCountedAt`), when the primitive calls at the names of declarations of `P` are at
declarations without void parameters (`nonvoid`).
-/
theorem countedCallsRefineEntries_of_countedCallsOn
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headrooms : Nat → Prop} {headroom : Nat} (admitted : headrooms headroom)
    (fits : HeadroomFits headroom)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom R :=
  readies.toCertifiedSignaturesAt.countedCallsRefineEntries_of_countedCallsOn nonvoid
    (readies.givenCountedAt headroom) admitted fits closed calls

/--
**A module with ready signatures has counted bodies (compiler IR → C refinement).**

`CertifiedSignaturesAt.countedBodiesOn` for ready signatures (`givenCountedAt`): the module `P`
over `primitives` has counted bodies at every headroom set `headrooms` for `signatures`
(`CountedBodiesOn`), whose headrooms are `0` when `counted = true` (`atZero`), when the primitive
calls at the names of declarations of `P` are at declarations without void parameters (`nonvoid`).
-/
theorem countedBodiesOn
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    (headrooms : Nat → Prop)
    (atZero : counted = true → ∀ headroom, headrooms headroom → headroom = 0) :
    CountedBodiesOn program runtime projectionIds primitives P headrooms signatures :=
  readies.toCertifiedSignaturesAt.countedBodiesOn nonvoid headrooms
    (fun headroom _ => readies.givenCountedAt headroom) atZero

/--
**The closed calls of a module with ready signatures refine with counts (compiler IR → C refinement).**

`CertifiedSignaturesAt.countedCallsRefine` for ready signatures (`givenCountedAt`): the typed
closed calls of `P` over `primitives.call` (`Source.closedCall`) are `CountedCallsRefine` at every
headroom with `HeadroomFits headroom`, headroom `0` included, and at headroom `0` when
`counted = true` (`atZero`), when the primitive calls at the names of declarations of `P` are at
declarations without void parameters (`nonvoid`).
-/
theorem countedCallsRefine
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefine program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.toCertifiedSignaturesAt.countedCallsRefine nonvoid (readies.givenCountedAt headroom) fits
    atZero

/--
**The closed calls of a module with ready signatures refine from their entries (compiler IR → C refinement).**

`CertifiedSignaturesAt.countedCallsRefineEntries` for ready signatures (`givenCountedAt`): the
typed closed calls of `P` over `primitives.call` are `CountedCallsRefineEntries` at every headroom
with `HeadroomFits headroom`, and at headroom `0` when `counted = true` (`atZero`), when the
primitive calls at the names of declarations of `P` are at declarations without void parameters
(`nonvoid`).
-/
theorem countedCallsRefineEntries
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (nonvoid : DeclaredNonvoid P primitives.call)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.toCertifiedSignaturesAt.countedCallsRefineEntries nonvoid
    (readies.givenCountedAt headroom) fits atZero

end ReadySignaturesAt

end CertiLean.CompCert.V318.Concrete.Runtime
