/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# Checking a defined primitive's erased extern call

The target contains its exact name, C symbol, function definition and signature mask, together
with the framed semantic fact for that checked call. The executable check reuses
`checkExternCall`; it does not infer a semantic primitive model from a symbol's spelling.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The data read by the checker; semantic proofs are held separately. -/
structure PresentedPrimitiveTargetData where
  name : Name
  symbol : String
  identifier : Clight.Ident
  fundef : Clight.Fundef
  dropped : List Bool
  resultScalar : Option Name

/-- An exact program target and a framed primitive certificate for each checked call to it. -/
structure PresentedPrimitiveTarget (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) where
  data : PresentedPrimitiveTargetData
  member : (data.identifier, .function data.fundef) ∈ program.input.definitions
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  resolution : LP64ClightContext.context.identifier data.symbol = some data.identifier
  semantic : ∀ (P : List (Decl .impure)) {context : Direct.Context} {caller : Clight.Function}
    {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program context caller declaration),
    call.name = data.name → call.cName = data.symbol →
    (∀ d ∈ P, d.name ≠ call.name) → call.parameters.map DroppedParameter = data.dropped →
    ExternResultType data.resultScalar declaration.type →
      PresentedPrimitiveCall (runtime := runtime) projectionIds P primitives call

/-- Check the exact primitive name and reuse the full existing erased-extern lowering check. -/
def PresentedPrimitiveTargetData.checkCall (data : PresentedPrimitiveTargetData)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      decide (name = data.name) &&
        checkExternCall callee P declaration next name arguments data.identifier data.fundef
          data.symbol data.dropped data.resultScalar
  | _ => false

/-- The successful check supplies every structural premise of the counted-drops primitive arm. -/
theorem PresentedPrimitiveTarget.checkCall_sound
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime} {counted drops tails applies : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {declaration : LetDecl .impure} {next : Code .impure}
    (target : PresentedPrimitiveTarget program runtime projectionIds primitives)
    (allowed : drops = true) (counted_eq : counted = true)
    (checked : target.data.checkCall callee P declaration next = true)
    (nextReady : BodyReadyWith certified program runtime projectionIds P primitives
      functions callee counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold PresentedPrimitiveTargetData.checkCall at checked
  split at checked
  · rename_i name arguments shape
    obtain ⟨named, checked⟩ := Bool.and_eq_true_iff.mp checked
    have named : name = target.data.name := of_decide_eq_true named
    obtain ⟨call, same, symbol, notTail, outside, dropped, variables, resultTyped⟩ :=
      checkExternCall_sound shape target.member target.definitionNamesNodup target.resolution checked
    exact .presentedPrimitiveCall allowed counted_eq call notTail outside variables
      (target.semantic P call (same.trans named) symbol outside dropped resultTyped) nextReady
  · cases checked

end CertiLean.CompCert.V318.Concrete.Runtime
