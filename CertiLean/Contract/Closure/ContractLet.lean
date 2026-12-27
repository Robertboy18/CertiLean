/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Owned.BigCalls
public import CertiLean.Simulation.Concrete.Closure.ObjTag

/-!
# Checked contract call `let`s of the closure `cases` bodies

`ClosureCasesReadyOn.contractLet` certifies `let y := f xs; next` of a contract primitive `f`
from a `ContractLet` of the `let`, a proof that no declaration of the module defines `f`, and the
freshness of `y`. This module gives those premises from Boolean checks that the kernel evaluates:

* `ClosureContractLetFresh P owned tagged kinded shared spines declaration`: the value of the `let`
  is a full application of a name that no declaration of `P` has, and its local is none of
  `owned`, `tagged`, `kinded`, `shared` and the locals of `spines`; the names are compared by the
  UTF-8 bytes of their components (`Utf8.Name.bytesEq`);
* `ClosureCasesReadyOn.contractLet_of_check`: a `let` that passes `BodyModule.contractCall` at a
  profile whose primitive calls are the source model's, and `ClosureContractLetFresh`, in front of
  a certified code is certified at every primitives whose calls are the source model's
  (`BodyModule.contractCall_sound`, `ContractLet.ofCalls`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The freshness check of a contract call `let` of a closure `cases` body: its value is a full
application `f xs` of a name `f` that no declaration of `P` has, and its local is none of `owned`,
`tagged`, `kinded`, `shared` and the locals of `spines`, by the UTF-8 bytes of the names. -/
def ClosureContractLetFresh (P : List (Decl .impure))
    (owned tagged kinded shared : List FVarId) (spines : List (FVarId × List Nat))
    (declaration : LetDecl .impure) : Bool :=
  (match declaration.value with
    | .fap name _ => P.all fun d => !Utf8.Name.bytesEq d.name name
    | _ => false) &&
    (owned ++ tagged ++ kinded ++ shared ++ spines.map Prod.fst).all fun other =>
      !Utf8.Name.bytesEq other.name declaration.fvarId.name

/-- A local that passes `ClosureContractLetFresh` is none of the lists, and no declaration of `P`
has the name that the `let` applies. -/
theorem ClosureContractLetFresh.sound {P : List (Decl .impure)}
    {owned tagged kinded shared : List FVarId} {spines : List (FVarId × List Nat)}
    {declaration : LetDecl .impure}
    (checked : ClosureContractLetFresh P owned tagged kinded shared spines declaration = true) :
    (∀ name arguments, declaration.value = .fap name arguments → ∀ d ∈ P, d.name ≠ name) ∧
      ∀ other ∈ owned ++ tagged ++ kinded ++ shared ++ spines.map Prod.fst,
        other.name ≠ declaration.fvarId.name := by
  unfold ClosureContractLetFresh at checked
  rw [Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨called, locals⟩ := checked
  refine ⟨fun name arguments value_eq d member named => ?_, fun other member named => ?_⟩
  · rw [value_eq] at called
    have := (List.all_eq_true.mp called) d member
    rw [named, Bool.not_eq_true', show Utf8.Name.bytesEq name name = true from
      Utf8.Name.bytesEq_iff.mpr rfl] at this
    cases this
  · have := locals other member
    rw [named, Bool.not_eq_true', show Utf8.Name.bytesEq declaration.fvarId.name
      declaration.fvarId.name = true from Utf8.Name.bytesEq_iff.mpr rfl] at this
    cases this

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- **A checked contract call `let` in front of a certified closure `cases` body is certified.**
A `let y := f xs` that passes `BodyModule.contractCall` at a profile whose primitive calls are the
source model's (`model`) and the call table `module` of the contract functions `contracts`, and
`ClosureContractLetFresh` (`fresh`), in front of a code certified at the same lists, is certified
by `ClosureCasesReadyOn.contractLet` at every primitives whose calls are the source model's
(`calls`): its `ContractLet` is that of `BodyModule.contractCall_sound`, moved to these primitives
by `ContractLet.ofCalls`, and its callee is the name that the `let` applies
(`CallLetTarget.value_eq`), which no declaration of `P` has. -/
theorem ClosureCasesReadyOn.contractLet_of_check
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    {kinded : List FVarId} {tails : Bool} {spines : List (FVarId × List Nat)}
    {contracts : Name → Option Clight.Function} {owned borrowed : List FVarId}
    {tagged shared : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    {profileHeader : Program.HeaderBoundary} {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds profileHeader base}
    {module : BodyModule program contracts}
    (model : base.call = Source.Model.prims.call)
    (calls : primitives.call = Source.Model.prims.call)
    (checked : module.contractCall profile P callee declaration next = true)
    (fresh : ClosureContractLetFresh P owned tagged kinded shared spines declaration = true)
    (nextReady :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared next after) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies kinded tails spines contracts owned borrowed tagged shared
      (.let declaration next) after := by
  obtain ⟨contract⟩ := BodyModule.contractCall_sound model checked
  obtain ⟨moduleFree, locals⟩ := ClosureContractLetFresh.sound fresh
  have member : ∀ {other : FVarId} {lists : List FVarId}, other ∈ lists →
      lists ⊆ owned ++ tagged ++ kinded ++ shared ++ spines.map Prod.fst →
        other.name ≠ declaration.fvarId.name :=
    fun found within => locals _ (within found)
  exact .contractLet
    (contract.ofCalls fun _ _ _ _ call => by rw [model]; rw [calls] at call; exact call)
    (moduleFree _ _ contract.target.value_eq)
    (fun _ found => member found (by intro _ found; simp [found]))
    (fun _ found => member found (by intro _ found; simp [found]))
    (fun _ found => member found (by intro _ found; simp [found]))
    (fun _ found => member found (by intro _ found; simp [found]))
    (fun _ found => locals _ (by
      simp only [List.mem_append]; exact Or.inr (List.mem_map_of_mem found)))
    nextReady

end CertiLean.CompCert.V318.Concrete.Runtime
