/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedCallCheckAt
import CertiLean.Tactic.Axioms

/-!
# A certificate of a closure body at the closure heap relation

`ClosureCasesReadyOn.closureCountedCallRunAt` takes the body `callee.code` certified by
`ClosureCasesReadyOn` at the last index of the closure heap relation of the code map. A body that
returns a local is certified at every last index (`ClosureCasesReadyOn.ret`), so at that one too:
`ready_of_return` is the premise `ready` of the call for every callee whose body is `return x`, at
every program, runtime, module, code map and list of locals. The certificate has no room: the run
it gives starts from counts with room for any number of increments (`runs_of_return`, at every
room).

`ClosureOwnedCallsRefineAt.of_closedCall` takes the closed calls of the module as runs at the
closure heap relation, from all the arguments (`refined`) and from the arguments the C functions
take (`entries`). Both hold at the map that names no C function (`refined_of_none`,
`entries_of_none`), at every call relation.

`ClosureCasesReadyOn.mono_after` moves a certificate to a weaker last index: at the index `True`,
`ready_of_return` gives the certificate at the default index (`ready_of_return_default`).

`ClosureCasesReadyOn.natural` certifies a natural literal `let` in front of a certified code
with the literal owned: `let y := 5; return y` is certified at the empty lists
(`ready_of_natural`).

`ClosureOwnedBodyReady.closureCountedRecursivePointed` takes a body certified at the last index
`PointedClosureRelation` of its own context; a body that returns a local is certified there
(`pointed_of_return`), at every callee and list of locals, over primitives whose steps keep
counted objects counted (`Primitives.KeepsCountedSteps`, as
`Source.Model.closurePrims_keepsCountedSteps` gives for the closure modules' primitives).
-/

namespace CertiLeanTest.Closure.ObjTagAt

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The premise `ready` of `ClosureCasesReadyOn.closureCountedCallRunAt` holds for every callee
whose body returns a local, at every list of locals. -/
theorem ready_of_return
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    {spines : List (FVarId × List Nat)} {owned tagged shared : List FVarId}
    {x : FVarId} (returns : callee.code = .return x) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false spines (fun _ => none) owned [] tagged shared
      callee.code
      (fun code allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory) :=
  returns ▸ .ret x

/-- The premise `weaken` of `ClosureCasesReadyOn.mono_after` holds from the closure heap relation
to `True`: the certificate of `ready_of_return` at the default index. -/
theorem ready_of_return_default
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    {spines : List (FVarId × List Nat)} {owned tagged shared : List FVarId}
    {x : FVarId} (returns : callee.code = .return x) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false spines (fun _ => none) owned [] tagged shared
      callee.code :=
  ClosureCasesReadyOn.mono_after (fun _ _ _ _ _ => trivial) (ready_of_return returns)

/-- The premise `refined` of `ClosureOwnedCallsRefineAt.of_closedCall` holds at the map that names
no C function, at every call relation. -/
theorem refined_of_none
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds P (fun _ => none) calls :=
  fun _ _ _ _ _ _ _ lookup => nomatch lookup

/-- The premise `entries` of `ClosureOwnedCallsRefineAt.of_closedCall` holds at the map that names
no C function, at every call relation. -/
theorem entries_of_none
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {code : Name → Value}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} :
    CallsRefineWith
      (fun name =>
        EntriesRun
          (ClightCallRunAt
            (WithCounts 0 fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            program runtime projectionIds)
          P name)
      P (fun _ => none) calls :=
  fun _ _ _ _ _ _ _ lookup => nomatch lookup

/-- A callee whose body returns a local runs from counts at every room: for every room `room`, every
terminating run of it from a state whose counts have room for `room` increments
(`CountsFit room`) is the run of `ClosureCasesReadyOn.closureCountedCallRunAt` at the map that
names no C function, from `ready_of_return`, `refined_of_none` and `entries_of_none`, since the
counts with room `room` are in their range (`CountsFit.mono`). -/
theorem runs_of_return
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {code : Name → Value} {applies : Bool}
    {spines : List (FVarId × List Nat)}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (codePointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
            LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {closures : Bool}
    {x : FVarId} (returns : callee.code = .return x)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {room : Nat}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (spined : ParametersSpines spines state callee.declaration.params.toList arguments)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAbove above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClosureCasesReadyOn.closureCountedCallRunAt (applies := applies) (paps := []) above
    checkedProgramInput closed applications resultsObjects callee baseContext_eq refined_of_none
    (fun _ _ => entries_of_none) codePointers keep tagged shared (ready_of_return returns) entry
    (fits.mono (Nat.zero_le room)) tags spined apart sharedArguments sharedClosures nodup typed
    bound execution

/-- The premise `ready` of `ClosureOwnedBodyReady.closureCountedRecursivePointed` holds for every
callee whose body returns a local, at every list of locals, when the steps of the
primitives keep counted objects counted (`keeps`). -/
theorem pointed_of_return
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name}
    {owned borrowed : List FVarId}
    {x : FVarId} (returns : callee.code = .return x) (keeps : primitives.KeepsCountedSteps) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed callee.code
      (PointedClosureRelation program runtime callee.directContext) := by
  rw [returns]
  exact .closure ⟨.counted (counted := false) (.return x), rfl, keeps⟩

/-- `let y := 5; return y` is certified by `ClosureCasesReadyOn.natural` and
`ClosureCasesReadyOn.ret`, at every callee, from no owned, tagged, kinded or shared
local and no spine: every premise of `natural` but the literal header and the literal steps of
the primitives holds by `rfl`, `decide` or the empty lists. -/
theorem ready_of_natural
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false [] (fun _ => none) [] [] [] []
      (.let
        { fvarId := ⟨`y⟩, binderName := `y, type := ImpureType.tobject,
          value := .lit (.nat 5) }
        (.return ⟨`y⟩)) :=
  .natural literalHeader literalRefinement rfl (by decide) rfl (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member) (.ret _)

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ready_of_return ready_of_return_default refined_of_none entries_of_none
  runs_of_return pointed_of_return ready_of_natural

end CertiLeanTest.Closure.ObjTagAt
