/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.ObjTag
import CertiLean.Simulation.Concrete.Closure.SpineEntry
import CertiLeanTest.Body.ShapedClosed

/-!
# The closure cases on a spine local, on the recorded `isSome'`

`isSome'` (`EndToEnd.IsSome.Source`) cases on its borrowed `Option UInt32` parameter; each arm
binds a `UInt32` literal and returns it. This file builds the closure cases certificate
`ClosureCasesReadyOn` of that body with the parameter as a spine local at no positions, by hand
from the recorded data: the checker builds `ClosureCasesReadyWith` certificates only (no spine),
so it does not emit these constructors.

* `armReady`: a `let` of a `UInt32` literal whose local is neither the parameter nor owned, then
  its `return`, is certified by `literal` and `ret`.
* `bodyReady`: for every generated callee of the program of `isSome'` whose emitter context is the
  recorded one, and every certificate, projection identifiers, declarations, base primitives with
  the concrete literal relation (`Primitives.withConcreteLiteral`), functions, partial
  applications, `applies`, `tails`, `room`, and owned and borrowed locals that hold the parameter
  and own neither literal local, the transcribed body is certified at the spines
  `[(parameter, [])]`: `objectCasesSpine` on the parameter, `armReady` in each arm. An example
  takes the parameter owned.
* `recordedReady`: the recorded generated callee (`Closing.Input.ObjectReady.generatedCallee`)
  has that certificate for its own body, with the parameter borrowed as it is declared.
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
  (paps : List Name) (applies tails : Bool) (room : Nat)

/-- An arm of `isSome'`: a `let` of a `UInt32` literal whose local is neither the parameter nor
an owned local, then its `return`, is certified at the spine of the parameter by `literal` and
`ret`. -/
theorem armReady (callee : GeneratedCallee program runtime) {owned borrowed : List FVarId}
    {result : LetDecl .impure} {value : UInt32} (shape : result.value = .lit (.uint32 value))
    (fresh : ∀ other ∈ owned, other.name ≠ result.fvarId.name)
    (apart : parameter.fvarId.name ≠ result.fvarId.name) :
    ClosureCasesReadyOn certified program runtime projectionIds P
      (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
      [(parameter.fvarId, [])] (fun _ => none) owned borrowed room [] []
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
      [(parameter.fvarId, [])] (fun _ => none) owned borrowed room [] [] code := by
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
    · exact armReady certified projectionIds P base functions paps applies tails room callee rfl
        (fun other member => (fresh other member).1) (by decide)
    · exact armReady certified projectionIds P base functions paps applies tails room callee rfl
        (fun other member => (fresh other member).2) (by decide)

/-- The body of `isSome'` with its parameter owned: `bodyReady` at the owned locals
`[parameter]`. -/
example (callee : GeneratedCallee program runtime)
    (context_eq : callee.directContext = isSome'.certified.input.directContext) :
    ClosureCasesReadyOn certified program runtime projectionIds P
      (base.withConcreteLiteral RuntimeLimits.lean64) functions callee paps applies [] tails
      [(parameter.fvarId, [])] (fun _ => none) [parameter.fvarId] [] room [] [] code :=
  bodyReady certified projectionIds P base functions paps applies tails room callee context_eq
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
            [(parameter.fvarId, [])] (fun _ => none) [] [parameter.fvarId] room [] []
            callee.code := by
  obtain ⟨callee, -, declaration_eq, body_eq, context_eq, -⟩ :=
    isSome'.certified.ready.generatedCallee parameterType program runtime
  have recorded : isSome'.certified.input.code = code := code_eq
  refine ⟨callee, declaration_eq, body_eq, ?_⟩
  rw [body_eq, recorded]
  exact bodyReady certified projectionIds P base functions paps applies tails room callee context_eq
    (.inr (List.mem_singleton_self _)) (fun _ member => nomatch member)

end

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
