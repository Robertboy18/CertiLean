/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Closure.TailsRoom
import CertiLean.Simulation.Concrete.Closure.ObjTag
import CertiLean.Simulation.Concrete.Closure.SpineEntry
import CertiLeanTest.Body.ShapedClosed

/-!
# The closure cases on a spine local, on the recorded `isSome'`

`isSome'` (`CertiLeanExamples.IsSome.Source`) cases on its borrowed `Option UInt32` parameter; each arm
binds a `UInt32` literal and returns it. This file builds the closure cases certificate
`ClosureCasesReadyOn` of that body with the parameter as a spine local at no positions, by hand
from the recorded data: the checker builds `ClosureCasesReadyWith` certificates only (no spine),
so it does not emit these constructors.

* `armReady`: a `let` of a `UInt32` literal whose local is neither the parameter nor owned, then
  its `return`, is certified by `literal` and `ret`.
* `bodyReady`: for every generated callee of the program of `isSome'` whose emitter context is the
  recorded one, and every certificate, projection identifiers, declarations, base primitives with
  the concrete literal relation (`Primitives.withConcreteLiteral`), functions, partial
  applications, `applies`, `tails`, and owned and borrowed locals that hold the parameter
  and own neither literal local, the transcribed body is certified at the spines
  `[(parameter, [])]`: `objectCasesSpine` on the parameter, `armReady` in each arm. An example
  takes the parameter owned.
* `recordedReady`: the recorded generated callee (`Closing.Input.ObjectReady.generatedCallee`)
  has that certificate for its own body, with the parameter borrowed as it is declared.
* The certificate of `bodyReady`, with the parameter owned and self tail calls allowed, is the
  premise `ready` of `ClosureCasesReadyOn.startRunsAt_of_fits` (an example).
* `entrySpines`: the entry premise `ParametersSpines` of that spine holds for the source
  representation `objectSource o` of every `o : Option UInt32`: `none` is a tagged scalar,
  `some n` a constructor object.

This is one example; the constructors and the simulation they feed hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.IsSome
open CertiLeanTest.Body.ShapedClosed (program runtime parameterType)

namespace CertiLeanTest.Closure.SpineCases

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  (certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
  (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
  (base : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function)
  (paps : List Name) (applies tails : Bool)

/-- An arm of `isSome'`: a `let` of a `UInt32` literal whose local is neither the parameter nor
an owned local, then its `return`, is certified at the spine of the parameter by `literal` and
`ret`. -/
theorem armReady (callee : GeneratedCallee program runtime) {owned borrowed : List FVarId}
    {result : LetDecl .impure} {value : UInt32} (shape : result.value = .lit (.uint32 value))
    (fresh : ∀ other ∈ owned, other.name ≠ result.fvarId.name)
    (apart : parameter.fvarId.name ≠ result.fvarId.name) :
    ClosureCasesReadyOn certified program runtime projectionIds P
      (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
      [(parameter.fvarId, [])] (fun _ => none) owned borrowed [] []
      (.let result (.return result.fvarId)) :=
  .literal (CertiLean.Runtime.withConcreteLiteral_refines base _) shape (.uint32 value) fresh
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member)
    (fun _ member => by rw [List.mem_singleton.mp member]; exact apart) (.ret _)

/-- **The body of `isSome'` is certified at the spine of its parameter**, for every owned and
borrowed locals that hold the parameter (`live`) and own neither literal local (`fresh`):
`objectCasesSpine` on the parameter, at the object-tag layer of the inline-closure header, whose
type the recorded emitter context reads as an object type, with `armReady` in each arm. -/
theorem bodyReady (callee : GeneratedCallee program runtime)
    (context_eq : callee.directContext = isSome'.certified.input.directContext)
    {owned borrowed : List FVarId}
    (live : parameter.fvarId ∈ owned ∨ parameter.fvarId ∈ borrowed)
    (fresh : ∀ other ∈ owned,
      other.name ≠ noneResult.fvarId.name ∧ other.name ≠ someResult.fvarId.name) :
    ClosureCasesReadyOn certified program runtime projectionIds P
      (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
      [(parameter.fvarId, [])] (fun _ => none) owned borrowed [] [] code := by
  have objectType :
      (isSome'.certified.input.directContext.localType parameter.fvarId).any Direct.isObjectType =
        true := by
    kernel_rfl
  refine .objectCasesSpine (alternatives := [_, _]) (List.mem_singleton_self _) live
    (ObjectTagLayer.header isSome'.certified.input.programCertificate []
      (EndToEnd.inlineHeader_eq isSome'.certified.ready.inlineClosure)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (by rw [context_eq]; exact objectType) ?_ ?_
  · intro alternative member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [Direct.emitJoinPoints, Alt.getCode, Pure.pure, Except.pure]
  · intro alternative member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact armReady certified projectionIds P base functions paps applies tails callee rfl
        (fun other member => (fresh other member).1) (by decide)
    · exact armReady certified projectionIds P base functions paps applies tails callee rfl
        (fun other member => (fresh other member).2) (by decide)

/-- The body of `isSome'` with its parameter owned: `bodyReady` at the owned locals
`[parameter]`. -/
example (callee : GeneratedCallee program runtime)
    (context_eq : callee.directContext = isSome'.certified.input.directContext) :
    ClosureCasesReadyOn certified program runtime projectionIds P
      (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
      [(parameter.fvarId, [])] (fun _ => none) [parameter.fvarId] [] [] [] code :=
  bodyReady certified projectionIds P base functions paps applies tails callee context_eq
    (.inl (List.mem_singleton_self _))
    (fun _ member => by rw [List.mem_singleton.mp member]; decide)

/-- **The recorded callee of `isSome'` is certified at the spine of its parameter.** The
generated callee of the recording, whose declaration and body are the recorded ones, has the
certificate of `bodyReady` for its own body. -/
theorem recordedReady :
    ∃ callee : GeneratedCallee program runtime,
      callee.declaration = isSome'.certified.input.declaration ∧
        callee.code = isSome'.certified.input.code ∧
          ClosureCasesReadyOn certified program runtime projectionIds P
            (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
            [(parameter.fvarId, [])] (fun _ => none) [] [parameter.fvarId] [] []
            callee.code := by
  obtain ⟨callee, -, declaration_eq, body_eq, context_eq, -⟩ :=
    isSome'.certified.ready.generatedCallee parameterType program runtime
  have recorded : isSome'.certified.input.code = code := code_eq
  refine ⟨callee, declaration_eq, body_eq, ?_⟩
  rw [body_eq, recorded]
  exact bodyReady certified projectionIds P base functions paps applies tails callee context_eq
    (.inr (List.mem_singleton_self _)) (fun _ member => nomatch member)

end

/-- **The closed calls of a self tail callee with the body of `isSome'` run from the heaps of
`fits`.** The certificate of `bodyReady` with the parameter owned and self tail calls allowed is
the premise `ready` of `ClosureCasesReadyOn.startRunsAt_of_fits`. The certificate has no room;
`room` occurs only in `fitsRoom`, which the corollary does not use. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (base : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function)
    {codeMap : Name → Value} {applies : Bool}
    (checkedProgramInput : program.input = certified.program)
    (applications :
      CountedApplicationsRefine runtime projectionIds codeMap
        (base.withConcreteLiteral RuntimeLimits.lean64).applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        (base.withConcreteLiteral RuntimeLimits.lean64).applyClosure closureValue values state
          finalState result → result.IsObject)
    (f : SelfTailCallee program runtime)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    (context_eq : f.callee.directContext = isSome'.certified.input.directContext)
    (body_eq : f.callee.code = code) {paps : List Name}
    (codePointers :
      ∀ {g : Name}, g ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          Simulation.PartialApplicationSourceFunction f.callee.directContext
            LP64ClightContext.context g info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          codeMap g = .pointer block Offset.zero)
    (keep : Param .impure → Bool)
    (owned_eq :
      (f.callee.declaration.params.toList.filter keep).map Param.fvarId = [parameter.fvarId])
    {room : Nat} {fits : CertiLean.Runtime.Heap → Prop}
    (fitsRoom :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State},
        CountsReady 0 allocation source memory → fits source.heap → CountsFit room source)
    {calls :
      Source.CallRel (CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64))}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ calls f.callee.declaration.name arguments state finalState result)
    (restrict :
      ∀ R :
        Source.CallRel (CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64))
            [f.callee.declaration] calls Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ arguments state entryState result bodyState,
          Simulation.Concrete.Heap.ArgumentsShaped [f.callee.declaration]
              ⟨fun _ _ => none, fun _ => none⟩ f.callee.declaration.name state.heap arguments →
            state.HeapBelowNext →
            bindParams (CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64))
                f.callee.declaration.params.toList arguments (Source.Model.enter state) =
              some entryState →
            Exec
                (Source.withCall
                  (CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64)) R)
                .empty entryState f.callee.code (.returned result bodyState) →
              Exec
                (Source.withCall
                  (CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64))
                  fun name arguments state finalState result =>
                    R name arguments state finalState result ∧ fits state.heap)
                .empty entryState f.callee.code (.returned result bodyState)) :
    ∀ name arguments state finalState result,
      Source.closedCall
          (rt := CertiLean.Runtime.model (base.withConcreteLiteral RuntimeLimits.lean64))
          [f.callee.declaration] calls Source.Model.enter Source.Model.leave name arguments state
          finalState result →
        ∀ (reserved : Block → Prop) (rootMemory : Memory.State),
          CertiLean.Runtime.ArgumentsReady
              (keptArguments keep f.callee.declaration.params.toList arguments) state true →
            ParametersSpines [(parameter.fvarId, [])] state f.callee.declaration.params.toList
              arguments →
            fits state.heap →
            f.StartRunsAt [f.callee.declaration] ⟨fun _ _ => none, fun _ => none⟩
              (some ⟨reserved, rootMemory, f.callee.declaration.type⟩)
              (WithCounts 0 fun allocation state memory =>
                EmbeddedClosureHeapRelation allocation.embedding codeMap state.heap memory)
              (base.withConcreteLiteral RuntimeLimits.lean64) projectionIds name arguments state
              finalState result :=
  ClosureCasesReadyOn.startRunsAt_of_fits (P := P) (functions := functions) checkedProgramInput
    applications resultsObjects f baseContext_eq codePointers keep (applies := applies)
    (by
      rw [owned_eq, body_eq]
      exact bodyReady certified projectionIds P base functions paps applies true f.callee
        context_eq (.inl (List.mem_singleton_self _))
        (fun _ member => by rw [List.mem_singleton.mp member]; decide))
    fitsRoom primitiveCalls restrict

/-- **The entry premise of the spine holds for every `Option UInt32`.** The source
representation of `o` is a spine value at no positions in its own state: `none` is the tagged
scalar `0`, `some n` a constructor object of that state. -/
theorem entrySpines (o : Option UInt32) :
    ParametersSpines [(parameter.fvarId, [])] (objectSource o).1 [parameter]
      [(objectSource o).2] := by
  intro param argument member indices spine
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  simp only [List.mem_singleton, Prod.mk.injEq] at spine
  obtain ⟨-, rfl⟩ := spine
  cases o with
  | none => exact .tagged 0 (by decide)
  | some n =>
      exact .heap _ _ (CertiLean.Runtime.State.allocateConstructor_lookup _ _ _) _ _ _ rfl
        (fun _ member => nomatch member)

end CertiLeanTest.Closure.SpineCases
