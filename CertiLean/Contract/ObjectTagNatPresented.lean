/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.ObjectTagNat
public import CertiLean.Simulation.Concrete.Body.PresentedPrimitiveCheck
public import CertiLean.Simulation.Concrete.Call.PresentedPrimitive

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The object-tag primitive at its checked extern call

The call's actual symbol resolution and distinct program definitions identify its internal
wrapper. Its checked erased-argument mask identifies the presentation, while an explicit source
inclusion supplies the modeled primitive. The result is a per-site certificate for the counted
call simulation, uniformly over every invariant with the required frame law.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ObjectTagNat

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain

/-- The adapted object-tag wrapper certifies the actual checked erased extern. The source-call
inclusion is required at this exact primitive name; its spelling alone is not a semantic premise. -/
theorem presentedPrimitiveCall
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {ident : String → Clight.Ident}
    (slice : LinkedSlice program ids boxIds ident)
    (includes : IsScalarRuntimeLayer.Includes runtime)
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    (resolution : LP64ClightContext.context.identifier "lean_obj_tag_nat" =
      some (ident "lean_obj_tag_nat"))
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (primitives : CertiLean.Runtime.Primitives)
    (sourceSteps : ∀ arguments state finalState result,
      primitives.call ``getObjTagNat arguments state finalState result →
        Source.Model.prim ``getObjTagNat arguments state finalState result)
    {context : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program context caller declaration)
    (named : call.name = ``getObjTagNat)
    (symbol : call.cName = "lean_obj_tag_nat")
    (outside : ∀ d ∈ P, d.name ≠ call.name)
    (dropped : call.parameters.map DroppedParameter = [true, false])
    (resultType : ExternResultType none declaration.type) :
    PresentedPrimitiveCall (runtime := runtime) projectionIds P primitives call := by
  have callResolution : LP64ClightContext.context.identifier "lean_obj_tag_nat" =
      some call.identifier := by
    simpa only [symbol] using call.identifierResolution
  have sameIdentifier : call.identifier = ident "lean_obj_tag_nat" :=
    Option.some.inj (callResolution.symm.trans resolution)
  have actual := functionAt_of_mem call.definitionNamesNodup call.member
  have wrapper := functionAt_of_mem call.definitionNamesNodup slice.wrapperMember
  rw [sameIdentifier] at actual
  have sameFundef : call.fundef =
      .internal (ObjectTagNatClight.objectTagNatFunction ident) :=
    Option.some.inj (actual.symm.trans wrapper)
  have sameParameters : call.parameterTypes =
      (ObjectTagNatClight.objectTagNatFunction ident).parameters.map Prod.snd := by
    have typed := call.fundefTyped
    rw [sameFundef] at typed
    simp only [ClightSemantics.fundefType, ClightSemantics.functionType] at typed
    exact (Clight.CType.function.inj typed).1.symm
  have presentation (arguments : List CertiLean.Runtime.Value) :
      presentEntries DroppedParameter call.parameters arguments =
        present ``getObjTagNat arguments := by
    rw [presentEntries_eq_presentBy, dropped, present, ite_eq_left rfl]
    exact presentBy_prefix 1 1 arguments
  have undeclared : ∀ d ∈ P, d.name ≠ ``getObjTagNat := by
    simpa only [named] using outside
  refine {
    notArray := ?_
    notNat := ?_
    notExact := ?_
    notRuntime := ?_
    resultTyped := ?_
    runs := ?_ }
  · intro op
    rw [named]
    cases op <;> decide +kernel
  · intro op
    rw [named]
    cases op <;> decide +kernel
  · intro op
    rw [named]
    cases op <;> decide +kernel
  · intro kind op same
    exact (kind.name_outside op).1 ((same.trans named) ▸ by decide +kernel)
  · intro arguments state finalState result called
    have modeled := sourceSteps arguments state finalState result
      (by simpa only [named] using called)
    obtain ⟨_, _, tag, _, _, _, rfl⟩ := Source.Model.Prim.objTagNat_inv modeled
    exact .tagged _ _ resultType
  · intro good keeps arguments state finalState result typed
    have modeled : typedCalls P Source.Model.prim ``getObjTagNat arguments state finalState
        result :=
      ⟨by simpa only [named] using typed.1,
        sourceSteps arguments state finalState result (by simpa only [named] using typed.2)⟩
    have refined := primitiveCalls_refine program runtime slice includes injective
      objectTagName boxName objectName projectionIds good P undeclared keeps
    obtain ⟨reads, run⟩ := refined ``getObjTagNat arguments state finalState result modeled
      (ObjectTagNatClight.objectTagNatFunction ident) (by simp [functions])
    refine ⟨reads, ?_⟩
    rw [sameFundef, sameParameters, named, presentation]
    exact run.fundefCallRunAt

/-- The exact object-tag target used by the generic presented-primitive checker. Its semantic
field is the adapter above, applied to the facts recovered for each actual checked call. -/
def target
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : InlineHeaderClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {ident : String → Clight.Ident}
    (slice : LinkedSlice program ids boxIds ident)
    (includes : IsScalarRuntimeLayer.Includes runtime)
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    (resolution : LP64ClightContext.context.identifier "lean_obj_tag_nat" =
      some (ident "lean_obj_tag_nat"))
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives)
    (sourceSteps : ∀ arguments state finalState result,
      primitives.call ``getObjTagNat arguments state finalState result →
        Source.Model.prim ``getObjTagNat arguments state finalState result) :
    PresentedPrimitiveTarget program runtime projectionIds primitives where
  data := {
    name := ``getObjTagNat
    symbol := "lean_obj_tag_nat"
    identifier := ident "lean_obj_tag_nat"
    fundef := .internal (ObjectTagNatClight.objectTagNatFunction ident)
    dropped := [true, false]
    resultScalar := none }
  member := slice.wrapperMember
  definitionNamesNodup := definitionNamesNodup
  resolution := resolution
  semantic := by
    intro P context caller declaration call named symbol outside dropped resultType
    exact presentedPrimitiveCall slice includes injective objectTagName boxName objectName resolution
      projectionIds P primitives sourceSteps call named symbol outside dropped resultType

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ObjectTagNat
