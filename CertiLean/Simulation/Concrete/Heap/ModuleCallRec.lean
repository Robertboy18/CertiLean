/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.ModuleCall

/-!
# Counted callees that call: signatures, readiness with calls, transports

The counted calling convention for a module whose counted declarations call each other. This
module holds definitions and transports only; no simulation of a counted call let is proved here.

* `CountedSignature`: the call-site data of a counted declaration (its generated callee, the
  headroom `cost` its body uses and the `floor` of its parameters, read as `CountsAtLeast`),
  without its body's readiness, so that the readiness of a body can name the signatures of the
  module (`CountedModule`).
* `CountedSignature.releases`: the largest floor of the parameters less one, the release bound of
  the `call` constructor (a `dec` needs a floor above 1 and lowers it by one, an `inc` raises only
  the floor of its own local; `Heap/CallFloor.lean` proves the bound for call-free callees).
* `CountedCallRunReady`: `CountedRunReady` with call lets of counted declarations (`call`).
* `CountedModule P primitives signatures`: the signatures are the module's declarations, no
  primitive call answers their names, and every body is `CountedCallRunReady` at every headroom.
* `CountedCallRunReady.ofCountedRunReady`, `CountedCallRunReady.withCall`: the embedding of the
  call-free runs and the transport to the primitives with another call relation (the body case of
  `Source.closedCall_induction` runs under `Source.withCall (Runtime.model primitives) R`, which is
  `Runtime.model { primitives with call := R }` by definition).

Proved elsewhere: the counted call-let step (`Heap/CallLet.lean`), the source bound behind
`releases` for call-free callees (`Heap/CallFloor.lean`), and the counted simulation of
`CountedCallRunReady` when the calls are `CountedCallRuns`, which the closed calls of call-free
counted callees are (`Heap/CallRun.lean`). For a `CountedModule`, its `CountedCallRuns`
(`CountedModule.countedCallRuns`, `Heap/ModuleRun.lean`), its closed-call `HeapBoundary`
(`CountedModule.heapBoundary_of_closedCall`, `Heap/ModuleBoundary.lean`) and the erasure of its
closed calls (`CountedModule.eraseRC_of_closedCall`, `Heap/CountedErase.lean`).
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
The call-site data of a counted declaration of the certified program `certified`: its generated
callee `callee`, lowered in the function section of `certified` (`baseContext_eq`), the headroom
`cost` its body uses and the floor `floor` its parameters need.
-/
structure CountedSignature
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  /-- The generated C function of the declaration. -/
  callee : GeneratedCallee program runtime
  /-- The callee is lowered in the function section of `certified`. -/
  baseContext_eq : callee.baseContext = resolved.context runtimeBoundary
  /-- The headroom the body uses. -/
  cost : Nat
  /-- The count floors the body needs of its parameters (`CountsAtLeast`): a parameter `x` with
  `0 < floor x` names a single-threaded object of count at least `floor x`. -/
  floor : FVarId → Nat

namespace CountedSignature

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The largest floor of the callee's parameters less one: the release bound that the `call`
constructor of `CountedCallRunReady` subtracts from the caller's floors. -/
def releases (signature : CountedSignature certified program runtime) : Nat :=
  (signature.callee.declaration.params.toList.map
    fun parameter => signature.floor parameter.fvarId).foldr max 0 - 1

/-- The Clight functions of the signatures. -/
def functions (signatures : Name → Option (CountedSignature certified program runtime))
    (name : Name) : Option Clight.Function :=
  (signatures name).map fun signature => signature.callee.lowered.function

end CountedSignature

/--
`CountedCallRunReady complete program runtime projectionIds primitives directContext returnType
caller signatures finalHeadroom headroom floor code`: `CountedRunReady` with calls of the counted
declarations `signatures` of the module in the generated function `caller`. The constructors of
`CountedRunReady`, with `CountedCallRunReady` continuations, the call `let` (`call`), the
`UInt32` unbox `let` (`unbox`) and the `UInt8` and `UInt16` unbox `let` (`unboxNarrow`).
-/
inductive CountedCallRunReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (finalHeadroom : Nat) :
    Nat → (FVarId → Nat) → Code .impure → Prop where
  /-- `return x` with the representation of `returnType`, at every headroom above
  `finalHeadroom` and every floor. -/
  | «return» {headroom : Nat} {floor : FVarId → Nat}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor (.return fvarId)
  /-- `let y := x.i; next` (`oproj`) with an object result type and `floor y = 0`, at the
  projection identifiers of the generated-main inline header, in an exact program whose
  composites are the generated-main layout. -/
  | projection {headroom : Nat} {floor : FVarId → Nat} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (unclaimed : floor declaration.fvarId = 0)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom floor next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor (.let declaration next)
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX` uses `n` of the headroom and raises the
  floor of `x` by `n` when it is positive. -/
  | inc {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom
          (CountsAtLeast.raiseFloor floor objectId count) next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom (headroom + count) floor
        (.inc objectId count check false next)
  /-- `dec x 1 false false none; next` (`lean_dec_ref`) with `1 < floor x`, with `next` at the
  floor `CountsAtLeast.lowerFloor floor`, at the projection identifiers of the release header
  `ids`. -/
  | dec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {next : Code .impure}
      {ids : CtorReleaseHeaderClight.Identifiers}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
      (shared : 1 < floor objectId)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom (CountsAtLeast.lowerFloor floor)
          next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor
        (.dec objectId 1 false false none next)
  /-- `dec x 1 true false none; next` (`lean_dec`) with `1 < floor x`, with `next` at the floor
  `CountsAtLeast.lowerFloor floor`, on a runtime `IsScalarRuntimeLayer.extend base`, at the
  projection identifiers of the release header `ids`. -/
  | checkedDec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId}
      {next : Code .impure} {ids : CtorReleaseHeaderClight.Identifiers}
      {base : Runtime.Interface}
      (runtime_eq : runtime = IsScalarRuntimeLayer.extend base)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (release :
        GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context runtimeHeader ids)
      (projectionIds_eq : projectionIds = ids.projection)
      (objectLayout :
        program.composites ids.projection.objectComposite =
          some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
      (shared : 1 < floor objectId)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom (CountsAtLeast.lowerFloor floor)
          next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor
        (.dec objectId 1 true false none next)
  /-- `dec x 1 c false none; next` (`lean_dec` or `lean_dec_ref`, emitted as a call of the
  external declarations `header`) with `1 < floor x`, with `next` at the floor
  `CountsAtLeast.lowerFloor floor`, under a runtime that includes the reference-count layer. -/
  | decCall {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (shared : 1 < floor objectId)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom (CountsAtLeast.lowerFloor floor)
          next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor
        (.dec objectId 1 check false none next)
  /-- `inc x n c true; next`, persistent, for every count and check flag. -/
  | persistentInc {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom floor next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor
        (.inc objectId count check true next)
  /-- `dec x n c true k; next`, persistent, for every count, check flag and object count, when
  the decrement and deletion steps of the primitives are the concrete relations. -/
  | persistentDec {headroom : Nat} {floor : FVarId → Nat} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom floor next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor
        (.dec objectId count check true objects next)
  /-- `let y := f xs; next`, the call of the counted declaration `f` with the signature
  `signature` (`signatures f = some signature`), not a self tail call, on variables whose floors
  meet the floors of the callee's parameters and whose types are those of the parameters, with
  `floor y = 0` and a type
  that holds every result of the callee's result type, uses `signature.cost` of the headroom;
  `next` runs at every floor lowered by `signature.releases`. -/
  | call {headroom : Nat} {floor : FVarId → Nat} {declaration : LetDecl .impure}
      {next : Code .impure} {signature : CountedSignature certified program runtime}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arity : callLet.arguments.size = signature.callee.declaration.params.size)
      (meets :
        ∀ pair ∈ callLet.arguments.toList.zip signature.callee.declaration.params.toList,
          ∃ fvarId, pair.1 = .fvar fvarId ∧ signature.floor pair.2.fvarId ≤ floor fvarId)
      (unclaimed : floor declaration.fvarId = 0)
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (resultTyped :
        ∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom
          (fun fvarId => floor fvarId - signature.releases) next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom (headroom + signature.cost) floor
        (.let declaration next)
  /-- `let y : UInt32 := unbox x; next` with `floor y = 0`, at the projection identifiers of the
  generated-main inline header, in an exact program, when the unbox of the primitives is the
  concrete relation. -/
  | unbox {headroom : Nat} {floor : FVarId → Nat} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = ImpureType.uint32)
      (unclaimed : floor declaration.fvarId = 0)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom floor next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor (.let declaration next)
  /-- `let y : UInt8 := unbox x; next` or `let y : UInt16 := unbox x; next` (`NarrowUnbox`) with
  `floor y = 0`, under the premises of `unbox`. -/
  | unboxNarrow {headroom : Nat} {floor : FVarId → Nat} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId} {surface : Surface.CType} {size : Clight.IntSize}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (narrow : NarrowUnbox declaration.type surface size)
      (unclaimed : floor declaration.fvarId = 0)
      (nextReady :
        CountedCallRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures finalHeadroom headroom floor next) :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor (.let declaration next)

/-- Every call-free counted run is a counted run with calls, at every caller and signatures. -/
theorem CountedCallRunReady.ofCountedRunReady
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
    (ready :
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor code) :
    CountedCallRunReady certified program runtime projectionIds primitives directContext
      returnType caller signatures finalHeadroom headroom floor code := by
  induction ready with
  | «return» fvarId ready le => exact .return fvarId ready le
  | projection a b c d e f _ ih => exact .projection a b c d e f ih
  | inc a b c _ ih => exact .inc a b c ih
  | dec a b c d e _ ih => exact .dec a b c d e ih
  | checkedDec a b c d e f _ ih => exact .checkedDec a b c d e f ih
  | decCall a b c d _ ih => exact .decCall a b c d ih
  | persistentInc _ ih => exact .persistentInc ih
  | persistentDec a _ ih => exact .persistentDec a ih

/-- The decrement contract does not mention the call relation. -/
theorem decrementRefinement_withCall {primitives : Runtime.Primitives}
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (call : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    CertiLean.Runtime.DecrementRefinement { primitives with call := call } :=
  ⟨refinement.decrement, refinement.delete⟩

/-- A counted run with calls is one over the primitives with every other call relation. -/
theorem CountedCallRunReady.withCall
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
    (call : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop)
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor code) :
    CountedCallRunReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures finalHeadroom headroom floor code := by
  induction ready with
  | «return» fvarId ready le => exact .return fvarId ready le
  | projection a b c d e f _ ih => exact .projection a b c d e f ih
  | inc a b c _ ih => exact .inc a b c ih
  | dec a b c d e _ ih => exact .dec (decrementRefinement_withCall a call) b c d e ih
  | checkedDec a b c d e f _ ih =>
      exact .checkedDec a (decrementRefinement_withCall b call) c d e f ih
  | decCall a b c d _ ih => exact .decCall (decrementRefinement_withCall a call) b c d ih
  | persistentInc _ ih => exact .persistentInc ih
  | persistentDec a _ ih => exact .persistentDec (decrementRefinement_withCall a call) ih
  | call a notTail b c d e f g _ ih => exact .call a notTail b c d e f g ih
  | unbox a b c d e f _ ih => exact .unbox a b ⟨c.box, c.unbox⟩ d e f ih
  | unboxNarrow a b c d e f _ ih => exact .unboxNarrow a b ⟨c.box, c.unbox⟩ d e f ih

/--
The counted declarations `signatures` of the module `P` over `primitives`, in the program of
`certified`: the program is the one of the certificate, every declaration of `P` with the name of a
signature is the signature's callee's declaration, no primitive call answers such a name, and the
body of every signature is a counted run with calls of the signatures from `headroom + cost` to
`headroom` at its floor, at every headroom.
-/
structure CountedModule
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- Every body is a counted run with calls of the signatures. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ headroom,
      CountedCallRunReady certified program runtime projectionIds primitives
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures headroom (headroom + signature.cost)
        signature.floor signature.callee.code

end CertiLean.CompCert.V318.Concrete.Runtime
