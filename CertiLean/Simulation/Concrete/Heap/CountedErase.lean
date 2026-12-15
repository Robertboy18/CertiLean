/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CallLet
import CertiLean.Simulation.Concrete.Heap.ModuleCallRec

/-!
# Counted runs and calls as runs of the erasure

A counted run (`CountedRunReady`) is count-erasable (`CountedRunReady.countErasable`), so in the
counted model `Runtime.model primitives.withConcreteReferenceEffects` its source runs are runs of
its erasure `Source.eraseRC` (`CountErasable.eraseRC`, through `CountErasable.ghost` and
`Source.exec_eraseRC_of_ghost`) with the same returned value, and final states equal up to counts
and freed objects (`State.CountErasure`):

* `CountedRunReady.eraseRC`: the erased run of a counted body.
* `CountedCallees.eraseRC_of_closedCall`: a closed call of a counted callee of the module `P` is a
  closed call of the erased module `P.map Source.eraseRCDecl`, from the same caller state, with the
  same result.
* `CountedCallees.countedClightCallRun_eraseRC_of_closedCall`: the counted Clight call of the
  callee's generated function (`CountedCallees.countedClightCallRun_of_closedCall`) returns a
  value related to the result of that erased closed call.
* `CountedRunReady.callErasable`: a counted run is `CallErasable` (`Heap/Ghost.lean`) for every
  set of called names; `CountedCallees.eraseRC_of_closedCall` is
  `CallErasable.eraseRC_of_closedCall` at the counted callees.
* `CountedCallRunReady.callErasable`: a counted run with calls of the signatures of a module is
  `CallErasable` when the unbox of the primitives is `UnboxEvaluation`.
* `CountedModule.eraseRC_of_closedCall`: for a counted module (`CountedModule`), whose callees call
  each other to any depth, a closed call of a name with a signature is a closed call of the erased
  module, from every state related by `State.CountErasure`, with the same result
  (`CallErasable.eraseRC_of_closedCall`). With `CountedModule.heapBoundary_of_closedCall` on the
  same closed call, the C call of the generated function returns a value related to that result.

Here the direction is from the counted run to the erased one: the result of a counted execution is
a result of the reference-count-free specification. The converse, from a terminating run of the
erasure to a counted run, is not proved: the erasure drops the `inc` and `dec` instructions, and
a `CountedRunReady` `inc x n c false` has no premise that `x` names a heap object (or a tagged
value with `c = true`), so the counted run can be stuck where the erased one is not.

Claim level (1): the source calls are closed calls of `Source.closedCall` over
`Runtime.model primitives.withConcreteReferenceEffects` (`CountedCallees`) or `Runtime.model
primitives` (`CountedModule`). Not proved here, and needed for claim levels (2) and (3) of a
counted body: the existence of the counted source run (the converse above), and a placement of the
inputs that establishes the initial `HeapBoundary` of the caller.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
**A counted run is a run of the erasure (claim level 1).** Every run of a body with
`CountedRunReady` over `primitives.withConcreteReferenceEffects` that returns `value` from `state`
is matched by a run of `Source.eraseRC code` in the same model, from `state` with the erased join
points, that returns `value`; the counted final state is the erased one up to counts and freed
objects (`State.CountErasure`).
-/
theorem CountedRunReady.eraseRC
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom headroom : Nat}
    {floor : FVarId → Nat} {code : Code .impure}
    (ready :
      CountedRunReady certified program runtime projectionIds
        primitives.withConcreteReferenceEffects directContext returnType finalHeadroom headroom
        floor code)
    {joins : JoinEnv} {state final : Runtime.State} {value : Runtime.Value}
    (run :
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins state code
        (.returned value final)) :
    ∃ erasedFinal,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (Source.eraseRCJoins joins)
          state (Source.eraseRC code) (.returned value erasedFinal) ∧
        final.CountErasure erasedFinal :=
  ready.countErasable.eraseRC run

/--
**Counted runs are call-erasable.** Every body with `CountedRunReady` over `primitives` is
`CallErasable primitives calls` for every set of names `calls`: it makes no call and has no unbox,
and its `dec` instructions carry `DecrementRefinement primitives`.
-/
theorem CountedRunReady.callErasable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom headroom : Nat}
    {floor : FVarId → Nat} {code : Code .impure} {calls : Name → Prop}
    (ready :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor code) :
    CallErasable primitives calls code := by
  induction ready with
  | «return» fvarId _ _ => exact .ret fvarId
  | projection _ _ _ valueShape _ _ _ ih => exact .oproj valueShape ih
  | inc _ _ _ _ ih => exact .inc ih
  | dec decrementRefinement _ _ _ _ _ ih => exact .dec decrementRefinement ih
  | checkedDec _ decrementRefinement _ _ _ _ _ ih => exact .dec decrementRefinement ih
  | decCall decrementRefinement _ _ _ _ ih => exact .dec decrementRefinement ih
  | persistentInc _ ih => exact .inc ih
  | persistentDec decrementRefinement _ ih => exact .dec decrementRefinement ih

/--
**A counted call is a call of the erased module (claim level 1).** For the counted callees
`callees` of the module `P` over `primitives.withConcreteReferenceEffects` (`CountedCallees`),
every closed call of `P` of a name that `callees` maps to a counted callee, from `state` to
`finalState` with `result`, is matched by a closed call of the erased module
`P.map Source.eraseRCDecl` of the same name on the same arguments from `state`, with the same
result, to a state `erasedFinal` that `finalState` is up to counts and freed objects
(`State.CountErasure`).
-/
theorem CountedCallees.eraseRC_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees :
      Name →
        Option
          (CountedCallee certified program runtime projectionIds
            primitives.withConcreteReferenceEffects)}
    (module : CountedCallees P callees)
    {name : Name}
    {counted :
      CountedCallee certified program runtime projectionIds primitives.withConcreteReferenceEffects}
    (counted_eq : callees name = some counted)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives.withConcreteReferenceEffects) P
        primitives.withConcreteReferenceEffects.call Source.Model.enter Source.Model.leave name
        arguments state finalState result) :
    ∃ erasedFinal,
      Source.closedCall (rt := Runtime.model primitives.withConcreteReferenceEffects)
          (P.map Source.eraseRCDecl) primitives.withConcreteReferenceEffects.call
          Source.Model.enter Source.Model.leave name arguments state erasedFinal result ∧
        finalState.CountErasure erasedFinal :=
  CallErasable.eraseRC_of_closedCall
    (calls := fun name => ∃ counted, callees name = some counted)
    (fun name arguments state final result step callable => by
      obtain ⟨counted, counted_eq⟩ := callable
      rw [module.primitive name arguments state final result step] at counted_eq
      cases counted_eq)
    (fun d member callable body value => by
      obtain ⟨counted, counted_eq⟩ := callable
      obtain rfl := module.declaration_eq d.name counted counted_eq d member rfl
      have code_eq : DeclValue.code body = .code counted.callee.code :=
        value.symm.trans counted.callee.value
      injection code_eq with body_eq
      subst body_eq
      exact (counted.ready 0).callErasable)
    ⟨counted, counted_eq⟩ call (CertiLean.Runtime.State.CountErasure.refl state)

/--
**The counted Clight call and the erased specification (claim level 1).** For the counted callees
`callees` of the module `P` over `primitives.withConcreteReferenceEffects` (`CountedCallees`), a
closed call of `P` of a name that `callees` maps to `counted`, on arguments of the parameter types
(`typed`) that meet the floor of `counted` in the caller's heap (`meets`), from `state` to
`finalState` with `result`, keeps the caller's reads, is a `CountedClightCallRun` of the generated
function of `counted` from `headroom + counted.cost` to `headroom` (whose result value is related
to `result`), and `result` is the result of a closed call of the erased module
`P.map Source.eraseRCDecl` on the same arguments from `state`, whose final state is `finalState` up
to counts and freed objects.
-/
theorem CountedCallees.countedClightCallRun_eraseRC_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees :
      Name →
        Option
          (CountedCallee certified program runtime projectionIds
            primitives.withConcreteReferenceEffects)}
    (module : CountedCallees P callees)
    {name : Name}
    {counted :
      CountedCallee certified program runtime projectionIds primitives.withConcreteReferenceEffects}
    (counted_eq : callees name = some counted)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives.withConcreteReferenceEffects) P
        primitives.withConcreteReferenceEffects.call Source.Model.enter Source.Model.leave name
        arguments state finalState result)
    (typed : ParametersTyped counted.callee.declaration.params.toList arguments)
    (meets :
      ParametersAtLeast counted.floor state.heap counted.callee.declaration.params.toList
        arguments)
    (headroom : Nat) :
    ((∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      CountedClightCallRun program runtime projectionIds counted.callee.lowered.function
        (GeneratedValueType · counted.callee.declaration.type) (headroom + counted.cost) headroom
        arguments state finalState result) ∧
      ∃ erasedFinal,
        Source.closedCall (rt := Runtime.model primitives.withConcreteReferenceEffects)
            (P.map Source.eraseRCDecl) primitives.withConcreteReferenceEffects.call
            Source.Model.enter Source.Model.leave name arguments state erasedFinal result ∧
          finalState.CountErasure erasedFinal :=
  ⟨module.countedClightCallRun_of_closedCall counted_eq call typed meets headroom,
    module.eraseRC_of_closedCall counted_eq call⟩

/--
**Counted runs with calls are call-erasable.** When the unbox of `primitives` is the concrete
relation (`unbox_eq`), every body with `CountedCallRunReady` over `primitives` is
`CallErasable primitives` for the names with a signature in `signatures`: its call lets call such
names (`signature_eq`), and its `dec` instructions carry `DecrementRefinement primitives`.
-/
theorem CountedCallRunReady.callErasable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {finalHeadroom headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    (unbox_eq : primitives.unbox = CertiLean.Runtime.UnboxEvaluation primitives.byteOrder)
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor code) :
    CallErasable primitives (fun name => ∃ signature, signatures name = some signature) code := by
  induction ready with
  | «return» fvarId _ _ => exact .ret fvarId
  | projection _ _ _ valueShape _ _ _ ih => exact .oproj valueShape ih
  | inc _ _ _ _ ih => exact .inc ih
  | dec decrementRefinement _ _ _ _ _ ih => exact .dec decrementRefinement ih
  | checkedDec _ decrementRefinement _ _ _ _ _ ih => exact .dec decrementRefinement ih
  | decCall decrementRefinement _ _ _ _ ih => exact .dec decrementRefinement ih
  | persistentInc _ ih => exact .inc ih
  | persistentDec decrementRefinement _ ih => exact .dec decrementRefinement ih
  | call callLet _ signature_eq _ _ _ _ _ _ ih =>
      exact .call callLet.value_eq ⟨_, signature_eq⟩ ih
  | unbox _ _ _ valueShape _ _ _ ih | unboxNarrow _ _ _ valueShape _ _ _ ih =>
      exact .unbox unbox_eq valueShape ih

/--
**A closed call of a counted module is a closed call of the erased module (claim level 1).** For
a counted module `P` over `primitives` with signatures `signatures` (`CountedModule`) whose unbox
is the concrete relation (`unbox_eq`), every closed call of `P` over `primitives.call` of a name
with a signature, from `state` to `finalState` with `result`, is matched, from every state `ghost`
that `state` is up to counts and freed objects (`State.CountErasure`), by a closed call of the
erased module `P.map Source.eraseRCDecl` (`inc`, `dec` and `del` removed) of the same name on the
same arguments from `ghost`, with the same result, to a state that `finalState` is up to counts
and freed objects. The callees call each other to any depth.

Only this direction is proved: the result of a counted execution is a result of the
reference-count-free module. A terminating closed call of the erased module need not have a
counted one (see the module docstring).
-/
theorem CountedModule.eraseRC_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CountedModule projectionIds primitives P signatures)
    (unbox_eq : primitives.unbox = CertiLean.Runtime.UnboxEvaluation primitives.byteOrder)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
    {ghost : Runtime.State} (erasure : state.CountErasure ghost) :
    ∃ erasedFinal,
      Source.closedCall (rt := Runtime.model primitives) (P.map Source.eraseRCDecl)
          primitives.call Source.Model.enter Source.Model.leave name arguments ghost erasedFinal
          result ∧
        finalState.CountErasure erasedFinal :=
  CallErasable.eraseRC_of_closedCall
    (calls := fun name => ∃ signature, signatures name = some signature)
    (fun name arguments state final result step callable => by
      obtain ⟨signature, signature_eq⟩ := callable
      rw [module.primitive name arguments state final result step] at signature_eq
      cases signature_eq)
    (fun d member callable body value => by
      obtain ⟨signature, signature_eq⟩ := callable
      obtain rfl := module.declaration_eq d.name signature signature_eq d member rfl
      have code_eq : DeclValue.code body = .code signature.callee.code :=
        value.symm.trans signature.callee.value
      injection code_eq with body_eq
      subst body_eq
      exact (module.ready _ signature signature_eq 0).callErasable unbox_eq)
    ⟨signature, signature_eq⟩ call erasure

end CertiLean.CompCert.V318.Concrete.Runtime
