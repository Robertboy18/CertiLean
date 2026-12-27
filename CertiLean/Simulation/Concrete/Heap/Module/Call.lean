/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Counted
public import CertiLean.Source.Concrete.Heap.Ghost

/-!
# Counted calls of a module's counted declarations

The counted calling convention at the call sites of a module: every closed call of a declaration
whose body is a counted run (`CountedRunReady`) steps on Clight from a caller whose
`HeapBoundary` holds back to the caller's frame, where the `HeapBoundary` holds again with the
caller's state after the call.

* `CountedRunReady.countErasable`: a counted-ready body is count-erasable (`CountErasable`):
  projections, reference-count instructions and a return. With `CountErasable.ghost` and
  `CountErasable.eraseRC` its counted runs are ghost runs and runs of its erasure.
* `CountedCallee`: a generated callee whose body is a counted run from `headroom + cost` to
  `headroom` at a floor, at every headroom.
* `CountedCallees P primitives callees`: the counted callees `callees` of the module `P`: the
  program is the one of the certificate, every declaration of `P` with the name of a counted
  callee is the callee's declaration, and no primitive call answers such a name.

The counted callees make no call (`CountedRunReady` has no call constructor). They are a counted
module (`CountedCallees.countedModule`, `Heap/CalleesModule.lean`), so the closed-call
`HeapBoundary` of `CountedModule.heapBoundary_of_closedCall` (`Heap/ModuleBoundary.lean`) covers
them.
-/

@[expose] public section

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

/-- A body with `CountedRunReady` is count-erasable: each constructor is a projection, an `inc`,
a `dec` or a `return`. -/
theorem CountedRunReady.countErasable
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
      CountedRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom floor code) :
    CountErasable code := by
  induction ready with
  | «return» fvarId => exact .ret fvarId
  | projection _ _ _ valueShape _ _ _ ih => exact .oproj valueShape ih
  | inc _ _ _ _ ih => exact .inc ih
  | persistentInc _ ih => exact .inc ih
  | dec _ _ _ _ _ _ ih => exact .dec ih
  | checkedDec _ _ _ _ _ _ _ ih => exact .dec ih
  | decCall _ _ _ _ _ ih => exact .dec ih
  | persistentDec _ _ ih => exact .dec ih

/--
A counted callee of the certified program `certified`: the generated callee `callee`, lowered in
the function section of `certified` (`baseContext_eq`), whose body is a counted run from
`headroom + cost` to `headroom` at the floor `floor`, at every headroom.
-/
structure CountedCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives) :
    Type where
  /-- The generated C function of the declaration. -/
  callee : GeneratedCallee program runtime
  /-- The callee is lowered in the function section of `certified`. -/
  baseContext_eq : callee.baseContext = resolved.context runtimeBoundary
  /-- The headroom the body uses. -/
  cost : Nat
  /-- The count floors the body needs of its parameters (`CountsAtLeast`): a parameter `x` with
  `0 < floor x` names a single-threaded object of count at least `floor x`. -/
  floor : FVarId → Nat
  /-- The body is a counted run from `headroom + cost` to `headroom` at `floor`. -/
  ready :
    ∀ headroom,
      CountedRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type headroom (headroom + cost) floor callee.code

/--
The counted callees `callees` of the module `P` over `primitives`, in the program of `certified`.
-/
structure CountedCallees
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (P : List (Decl .impure))
    (callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)) :
    Prop where
  /-- The checked program is the one of `certified`. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a counted callee is the callee's declaration. -/
  declaration_eq :
    ∀ name counted, callees name = some counted →
      ∀ d ∈ P, d.name = name → d = counted.callee.declaration
  /-- No primitive call answers the name of a counted callee. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → callees name = none

end CertiLean.CompCert.V318.Concrete.Runtime
