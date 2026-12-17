/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ClosureNatSubLet

/-!
# Checked `Nat.sub` lets in front of object `cases`

`ClosureCasesReadyOn.natArith` certifies `let m := f ys; next` of a Nat arithmetic call whose
result `ClosureBigCasesReadyOn` holds apart from the owned locals across decrements, increments,
projections and object `cases` up to the closure applications that consume it, from the
`CallLetTarget` of the call, its lowering, its call runs and its growth. This module gives those
premises for `Nat.sub` from Boolean checks that the kernel evaluates:

* `ClosureCasesReadyOn.natSub_of_check`: a `let` of `Nat.sub` that passes `BodyModule.checkCall`
  at a call table over the Nat call map `contracts` and `ClosureContractLetFresh` (no declaration
  of the module is named `Nat.sub`, and the local is none of the owned, borrowed and tagged
  locals), with an object-emitted type, in front of a code certified by `ClosureBigCasesReadyOn`
  at its local, is certified by `natArith`, at every primitives whose calls are the source model's
  and with no self tail call. The call is an ordinary or a standard extern call
  (`BodyModule.checkCall_elim`, the first lowered by `CallLet.lowering_setup`); its runs are
  `CallLetTarget.countedRunAbove` and its growth is `Prim.natSub_object`, as in
  `ClosureOwnedBodyReady.natSubApply_of_check`.

The statement holds for every program, every call table over `contracts` and every code certified
by `ClosureBigCasesReadyOn`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- **A checked `Nat.sub` let in front of object `cases` is certified.** A `let m := Nat.sub ys`
(`sub_eq`) with an object-emitted type (`letType`) that passes `BodyModule.checkCall` (`checked`)
at a profile and a call table `module` over the Nat call map `contracts`, and
`ClosureContractLetFresh` at the owned, borrowed and tagged locals (`checkedFresh`), in front of a
code certified by `ClosureBigCasesReadyOn` at `m`, is certified by `ClosureCasesReadyOn.natArith`
with no self tail call (`untailed`), at every primitives whose calls are the source model's
(`calls`): the call target and its lowering are those of the ordinary or standard extern call that
`BodyModule.checkCall_elim` gives, its runs are `CallLetTarget.countedRunAbove` and every source
step of `Nat.sub` keeps the state or allocates one big number (`Prim.natSub_object`). -/
theorem ClosureCasesReadyOn.natSub_of_check
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    {kinded : List FVarId} {tails : Bool} {spines : List (FVarId × List Nat)}
    {contracts : Name → Option Clight.Function}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure} {values : Array (Arg .impure)}
    {profileHeader : Program.HeaderBoundary} {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds profileHeader base}
    {module : BodyModule program contracts} {index : Nat}
    (calls : primitives.call = Source.Model.prims.call)
    (untailed : tails = false)
    (sub_eq : declaration.value = .fap ``Nat.sub values)
    (letType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (checked : module.checkCall profile P callee index declaration next = true)
    (checkedFresh : ClosureContractLetFresh P owned borrowed tagged [] [] declaration = true)
    (roomFits : 1 + room < 2 ^ 31)
    (nextReady :
      ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
        callee paps contracts declaration.fvarId owned borrowed room tagged next after) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies kinded tails spines contracts owned borrowed room tagged shared
      (.let declaration next) after := by
  obtain ⟨moduleFree, locals⟩ := ClosureContractLetFresh.sound checkedFresh
  have undeclared : ∀ d ∈ P, d.name ≠ ``Nat.sub := moduleFree _ _ sub_eq
  have notTail := BodyModule.checkCall_isTailCall_eq_false checked
  have freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name :=
    fun other member => locals other (by simp [member])
  have freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name :=
    fun other member => locals other (by simp [member])
  have freshTagged : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name :=
    fun other member => locals other (by simp [member])
  refine BodyModule.checkCall_elim checked (fun call _ variables _ => ?_)
    (fun call _ variables _ _ => ?_)
  all_goals
    have named : call.name = ``Nat.sub := by
      have same := call.value_eq.symm.trans sub_eq
      injection same
  · refine .natArith untailed call.toCallLetTarget (by rw [named]; exact undeclared) ?loweringO
      notTail variables ?growsO ?runsO freshOwned freshBorrowed freshTagged roomFits nextReady
    case loweringO =>
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
        argumentsLowering fresh⟩
    case growsO =>
      intro _ _ _ _ called
      rw [named] at called
      have step := Source.closedCall_prim_of_undeclared called undeclared
      rw [calls] at step
      exact (CertiLean.Runtime.Prim.natSub_object step).2
    case runsO =>
      intro _ _ refines _ _ _ _ _ _ _ _ called
      exact call.toCallLetTarget.countedRunAbove (by rw [named]; exact undeclared)
        call.functionLookup
        (fun step => by
          rw [calls, named] at step
          exact Prim.natSub_generatedValueType letType step)
        refines called
  · refine .natArith untailed call.toCallLetTarget (by rw [named]; exact undeclared) ?loweringE
      notTail variables ?growsE ?runsE freshOwned freshBorrowed freshTagged roomFits nextReady
    case loweringE =>
      intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
      obtain rfl : _ = call.surfaceArguments :=
        Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
      exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩
    case growsE =>
      intro _ _ _ _ called
      rw [named] at called
      have step := Source.closedCall_prim_of_undeclared called undeclared
      rw [calls] at step
      exact (CertiLean.Runtime.Prim.natSub_object step).2
    case runsE =>
      intro _ _ refines _ _ _ _ _ _ _ _ called
      exact call.toCallLetTarget.countedRunAbove (by rw [named]; exact undeclared)
        call.functionLookup
        (fun step => by
          rw [calls, named] at step
          exact Prim.natSub_generatedValueType letType step)
        refines called

end CertiLean.CompCert.V318.Concrete.Runtime
