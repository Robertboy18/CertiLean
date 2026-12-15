/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.HeaderShapedHeaders

/-!
# An object `cases` on a discriminant with known fields: rejected at the constructor claims,
certified at every shape other than `live`

The shape `fields positions` claims the shapes of some object fields of a value and nothing of the
object itself, which may be any heap object. An object `cases` on such a discriminant:

* is rejected by the validator of the constructor claims: `checkObjectCases` is `false` at every
  emitter context, so `BodyModule.validateCountedShapedWith` is `false` on the `objectTag` node,
  for every program, runtime, profile, call table, object-tag layer, module, generated callee,
  witnesses of the arms and alternatives;
* passes the object check `checkObjectCasesHeaders` at every emitter context in which the
  discriminant has an object type, so `BodyModule.validateCountedShapedOnWith
  checkObjectCasesHeaders` on the `objectTag` node is the check of its arms, and with no
  alternative it is `true`;
* is then certified: every witness that passes `BodyModule.validateCountedShapedOnWith
  checkObjectCasesHeaders true` gives the contract claim of the body at the tie of a framed ghost
  and `OtherHeaders` (`SelfTailCallee.countedShapedCallRefinesAt_validateHeaders`), whose premise
  `OtherHeaders` holds at the empty heap; at the inline-closure header, the body of every input
  that is such a `cases` has the contract claim under the counts, the tie and `OtherHeaders`
  (`CalleeEntryReady.headerContractShapedHeadersCallRefines_linked`).

Each statement holds for every program, runtime, generated callee and shape context with the
claim `fields positions` for the discriminant, at every list `positions`.
-/

namespace CertiLeanTest.Runtime.ShapedHeadersValidate

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The discriminant `x`. -/
def x : FVarId := ⟨`x⟩

/-- Rejected at the constructor claims: `checkObjectCases` is `false` on a discriminant with the
shape `fields positions`, at every emitter context. -/
theorem checkObjectCases_fields {directContext : Direct.Context} {shapes : ShapeContext}
    {positions : List (Nat × List ConstructorLayout)}
    (fields : shapes x = some (.fields positions)) :
    checkObjectCases directContext shapes x = false := by
  unfold checkObjectCases
  split <;> simp [claimsConstructor, fields]

/-- Accepted at every shape other than `live`: `checkObjectCasesHeaders` holds of a discriminant
with the shape `fields positions` and an object type in the emitter context. -/
theorem checkObjectCasesHeaders_fields {directContext : Direct.Context} {shapes : ShapeContext}
    {positions : List (Nat × List ConstructorLayout)} {type : Expr}
    (lookup : directContext.localType x = some type) (objectType : Direct.isObjectType type = true)
    (fields : shapes x = some (.fields positions)) :
    checkObjectCasesHeaders directContext shapes x = true := by
  simp [checkObjectCasesHeaders, claimsObject, lookup, objectType, fields]

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {tails : Bool} {leaf : Code .impure → Bool}
  {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
  {module : BodyModule program functions} {P : List (Decl .impure)}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext}
  {positions : List (Nat × List ConstructorLayout)} {arms : List ShapedWitness}
  {typeName : Name} {resultType : Expr} {alternatives : Array (Alt .impure)}

/-- Before: the validator of the constructor claims rejects every object `cases` on `x`. -/
example {layer : Option (ObjectTagLayer program runtime)}
    (fields : shapes x = some (.fields positions)) :
    module.validateCountedShapedWith tails leaf profile layer shapes P callee (.objectTag arms)
      (.cases (.mk typeName resultType x alternatives)) = false := by
  simp [BodyModule.validateCountedShapedWith, BodyModule.validateCountedShapedOnWith,
    BodyModule.validateCountedShapedAtWith, checkObjectCases_fields fields]

/-- After: at `checkObjectCasesHeaders`, the validator on the object `cases` on `x` is the check of
its arms under the witnesses of their alternatives. -/
example {layer : ObjectTagLayer program runtime} {type : Expr}
    (lookup : callee.directContext.localType x = some type)
    (objectType : Direct.isObjectType type = true)
    (fields : shapes x = some (.fields positions)) :
    module.validateCountedShapedOnWith checkObjectCasesHeaders tails leaf profile (some layer)
        shapes P callee (.objectTag arms) (.cases (.mk typeName resultType x alternatives)) =
      module.validateCountedShapedAltsOnWith checkObjectCasesHeaders tails leaf profile
        (some layer) (altShapes shapes x) P callee arms alternatives.toList := by
  simp [BodyModule.validateCountedShapedOnWith, BodyModule.validateCountedShapedAltsOnWith,
    BodyModule.validateCountedShapedAtWith, checkObjectCasesHeaders_fields lookup objectType fields]

/-- After: with no alternative, the validator at `checkObjectCasesHeaders` accepts the object
`cases` on `x`. -/
example {layer : ObjectTagLayer program runtime} {type : Expr}
    (lookup : callee.directContext.localType x = some type)
    (objectType : Direct.isObjectType type = true)
    (fields : shapes x = some (.fields positions)) :
    module.validateCountedShapedOnWith checkObjectCasesHeaders tails leaf profile (some layer)
      shapes P callee (.objectTag []) (.cases (.mk typeName resultType x #[])) = true := by
  simp [BodyModule.validateCountedShapedOnWith, BodyModule.validateCountedShapedAtWith,
    BodyModule.validateCountedShapedAltsAtWith, checkObjectCasesHeaders_fields lookup objectType
    fields]

end

section Claim

open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Certified: the contract claim of every self tail callee whose body is an object `cases` on `x`
with no alternative, at the claim `fields positions` of `x` in the parameter shapes, at the tie of
a framed ghost and `OtherHeaders` (`SelfTailCallee.countedShapedCallRefinesAt_validateHeaders` at
the empty function map and the witness `objectTag []`). -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {excluded : List Name} {checked : List (Decl .impure)}
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))}
    {table : BodyModule program fun _ => none} {layer : ObjectTagLayer program runtime}
    {positions : List (Nat × List ConstructorLayout)} {type : Expr}
    {typeName : Name} {resultType : Expr}
    (lookup : f.callee.directContext.localType x = some type)
    (objectType : Direct.isObjectType type = true)
    (fields : signature.locals f.callee.declaration.name x = some (.fields positions))
    (code_eq : f.callee.code = .cases (.mk typeName resultType x #[])) :
    ShapedCallRefinesAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program runtime projectionIds primitives (signature.locals f.callee.declaration.name)
      f.callee.lowered.function f.callee.declaration f.callee.code :=
  f.countedShapedCallRefinesAt_validateHeaders checkedProgramInput baseContext_eq literal boxing
    primitiveShaped primitiveCalls module framed entry
    (fun _ _ => CallsRefineAt.of_eq_none fun _ _ _ _ _ _ => rfl) rfl (excluded := excluded)
    (checked := checked)
    (profile := profile) (table := table) (layer := some layer) (witness := .objectTag [])
    (by
      rw [code_eq]
      simp [BodyModule.validateCountedShapedOnWith, BodyModule.validateCountedShapedAtWith,
        BodyModule.validateCountedShapedAltsAtWith, checkObjectCasesHeaders_fields lookup objectType
        fields])

/-- Certified at the inline-closure header: the contract claim under the counts, the tie and
`OtherHeaders` of every input evaluated with that header whose body is an object `cases` on `x`
with no alternative, at the claim `fields positions` of `x` in the parameter shapes
(`CalleeEntryReady.headerContractShapedHeadersCallRefines_linked` at the witness `objectTag []`, for
every list of extern links, slice of the contracts and call table). -/
example {input : EndToEnd.Closing.Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : EndToEnd.Closing.ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    (table :
      BodyModule input.program
        (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    {excluded : List Name} {checked : List (Decl .impure)}
    {positions : List (Nat × List ConstructorLayout)} {type : Expr}
    {typeName : Name} {resultType : Expr}
    (lookup : input.directContext.localType x = some type)
    (objectType : Direct.isObjectType type = true)
    (fields : signature.locals input.declaration.name x = some (.fields positions))
    (code_eq : input.code = .cases (.mk typeName resultType x #[])) :
    EndToEnd.HeaderContractShapedHeadersCallRefines input.program
      (signature.locals input.declaration.name) input.function input.declaration input.code :=
  ready.headerContractShapedHeadersCallRefines_linked body inline links linked sliced
    moduleChecked primResults table (excluded := excluded) (checked := checked)
    (witness := .objectTag []) fun entry entryHeap => by
      rw [code_eq]
      simp [BodyModule.validateCountedShapedOnWith, BodyModule.validateCountedShapedAtWith,
        BodyModule.validateCountedShapedAltsAtWith, checkObjectCasesHeaders_fields
          (directContext := (ready.callee body input.program
            (EndToEnd.headerContractRuntime input.program entry entryHeap)).directContext)
          lookup objectType fields]

end Claim

/-- The premise `OtherHeaders` of the claim holds at the empty heap, at every embedding and
memory. -/
example {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (memory : Memory.State) :
    OtherHeaders embedding CertiLean.Runtime.Heap.empty memory :=
  EmbeddedHeaderHeapRelation.empty.others

end CertiLeanTest.Runtime.ShapedHeadersValidate
