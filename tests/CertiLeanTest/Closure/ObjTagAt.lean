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
every program, runtime, module, code map and list of locals.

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
(`pointed_of_return`), at every callee, list of locals and room, over primitives whose steps keep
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
whose body returns a local, at every list of locals and every room. -/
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
    {spines : List (FVarId × List Nat)} {owned tagged shared : List FVarId} {room : Nat}
    {x : FVarId} (returns : callee.code = .return x) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false spines (fun _ => none) owned [] room tagged shared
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
    {spines : List (FVarId × List Nat)} {owned tagged shared : List FVarId} {room : Nat}
    {x : FVarId} (returns : callee.code = .return x) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false spines (fun _ => none) owned [] room tagged shared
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

/-- The premise `ready` of `ClosureOwnedBodyReady.closureCountedRecursivePointed` holds for every
callee whose body returns a local, at every list of locals and every room, when the steps of the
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
    {owned borrowed : List FVarId} {room : Nat}
    {x : FVarId} (returns : callee.code = .return x) (keeps : primitives.KeepsCountedSteps) :
    ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions callee
      paps owned borrowed room callee.code
      (PointedClosureRelation program runtime callee.directContext) := by
  rw [returns]
  exact .closure ⟨.counted (counted := false) (.return x), rfl, keeps⟩

/-- `let y := 5; return y` is certified by `ClosureCasesReadyOn.natural` and
`ClosureCasesReadyOn.ret`, at every callee and room, from no owned, tagged, kinded or shared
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
    {room : Nat}
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies [] false [] (fun _ => none) [] [] room [] []
      (.let
        { fvarId := ⟨`y⟩, binderName := `y, type := ImpureType.tobject,
          value := .lit (.nat 5) }
        (.return ⟨`y⟩)) :=
  .natural literalHeader literalRefinement rfl (by decide) rfl (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member) (.ret _)

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ready_of_return ready_of_return_default refined_of_none entries_of_none
  pointed_of_return ready_of_natural

end CertiLeanTest.Closure.ObjTagAt
