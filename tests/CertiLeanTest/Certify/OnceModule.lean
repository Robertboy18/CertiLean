/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.OnceCold
import CertiLean.Tactic.Header.IntArithOnceModule
import CertiLean.Runtime.Contract.TablesModule
import CertiLean.Tactic.Header.NatArithOnceModule

/-!
# The contract module route with once reads

The claim of the contract module route with once reads at the module of one declaration is the claim
of the contract route with once reads, by definition; and the premises of
`bodiesRefineAtWarm_of_ready` beside the members hold together at the tie of a ghost with the frame
law and the premise that the cells of a table are warm, with no ground static. With the `Int`
arithmetic of `lean.h`, the claim at the module of one declaration is `IntArithOnceCallRefines`, and
with no once cell the function map of the module route with once reads is the one of the module
route. A member certified with the once reads of cells that pass `onceCellsCheck` gives the premise
`callees` at its declaration (`CalleeEntryReady.onceCallee`). The claim of the module route with
once reads is the claim over warm caller worlds (`ContractWarmModuleCallRefinesOver`) at the
premise `OnceStatics.Warm` and the stored values of the once statics, by definition, and with no
ground static the function map of the module route with ground statics and once reads is the one of
the module route with once reads.
-/

namespace CertiLeanTest.Certify.OnceModule

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

/-- At `P = [declaration]` the claim of the module route with once reads is the claim of the
route with once reads of one declaration. -/
example (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) :
    ContractOnceModuleCallRefinesOver false base program projectionIds statics [declaration]
        function declaration code =
      ContractOnceCallRefinesOver base program projectionIds statics function declaration code :=
  rfl

/-- The premises of `bodiesRefineAtWarm_of_ready` on the predicate and the cells hold at the tie
`MpzTied (MpzGhost.withWord entry entryHeap) entry` and the premise that the cells of the empty
table are warm, at the empty module with no ground static. -/
example
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (value : Name → SourceValue) :
    BodiesRefineEntriesWith
      (ClightCallRunAtWarm (MpzTied (MpzGhost.withWord entry entryHeap) entry)
        ((OnceStatics.mk [] value).Warm program.input) program runtime projectionIds)
      [] primitives functions :=
  bodiesRefineAtWarm_of_ready (resolved := resolved) (runtimeBoundary := runtimeBoundary)
    (P := []) (pointers := []) (cells := []) (counted := false) (checked := []) (excluded := [])
    checkedProgramInput value (fun _ member => nomatch member) (fun _ member => nomatch member)
    ((MpzGhost.withWord_framed entry entryHeap).keeps projectionIds entry) nofun
    (OnceStatics.Warm.warmTransport _ _) (OnceStatics.Warm.warmMono _ _)
    (fun _ member => nomatch member) (fun _ _ _ warmed => warmed)
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- With count steps, the premises of `bodiesRefineAtWarm_of_ready` on the predicate hold at the
tie `MpzTied (MpzGhost.withWord entry entryHeap) entry` with its laws of an increment, a scalar
store and target activity (`MpzGhost.Framed`), at the empty module. -/
example
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (value : Name → SourceValue) :
    BodiesRefineEntriesWith
      (ClightCallRunAtWarm (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        ((OnceStatics.mk [] value).Warm program.input) program runtime projectionIds)
      [] primitives functions :=
  bodiesRefineAtWarm_of_ready (resolved := resolved) (runtimeBoundary := runtimeBoundary)
    (P := []) (pointers := []) (cells := []) (counted := true) (checked := []) (excluded := [])
    checkedProgramInput value (fun _ member => nomatch member) (fun _ member => nomatch member)
    ((MpzGhost.withWord_framed entry entryHeap).keeps projectionIds entry)
    (fun _ => ⟨(MpzGhost.withWord_framed entry entryHeap).keepsIncrementZero entry,
      (MpzGhost.withWord_framed entry entryHeap).keepsReplaceStore entry,
      (MpzGhost.withWord_framed entry entryHeap).keepsPreserveTarget entry⟩)
    (OnceStatics.Warm.warmTransport _ _) (OnceStatics.Warm.warmMono _ _)
    (fun _ member => nomatch member) (fun _ _ _ warmed => warmed)
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- At `P = [declaration]` the claim of the module route with once reads and the `Int` arithmetic
is the claim of the route with once reads and the `Int` arithmetic of one declaration. -/
example (program : CheckedProgram) (statics : OnceStatics) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) :
    IntArithOnceModuleCallRefines program statics [declaration] function declaration code =
      IntArithOnceCallRefines program statics function declaration code :=
  rfl

/-- With no once cell, the function map of the module route with once reads and the `Int`
arithmetic is the one of the module route with the `Int` arithmetic. -/
example (input : Closing.Input) (members : List Closing.Input)
    (links : List (Name × Clight.Function)) (selection : Closing.ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (arithSelected : List IntArithClight.Kind) :
    input.contractModuleCellFunctionsInt members links selection intSelected intIds arithSelected
        [] =
      input.contractModuleFunctionsInt members links selection intSelected intIds arithSelected :=
  rfl

/-- At `P = [declaration]` the claim of the module route with once reads and the Nat arithmetic is
the contract module route with once reads at the base runtime of the Nat arithmetic. -/
example (program : CheckedProgram) (statics : OnceStatics) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) :
    NatArithOnceModuleCallRefines program statics [declaration] function declaration code =
      ContractOnceModuleCallRefinesOver false
        (Tactic.Header.NatArithRun.extend (dispatcher program)) program dispatcherIds statics
        [declaration] function declaration code :=
  rfl

/-- With no once cell, the function map of the module route with once reads and the Nat
arithmetic is the one of the module route with the Nat arithmetic. -/
example (input : Closing.Input) (members : List Closing.Input)
    (links : List (Name × Clight.Function)) (selection : Closing.ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind) :
    input.contractModuleCellFunctionsNat members links selection intSelected intIds natSelected
        [] =
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected :=
  rfl

/-- The claim of the module route with once reads and no arithmetic is the contract module route
with once reads at the dispatcher, and at `P = [declaration]` the claim of the contract route with
once reads of one declaration. -/
example (program : CheckedProgram) (statics : OnceStatics) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) :
    ContractOnceModuleCallRefines program statics [declaration] function declaration code =
      ContractOnceCallRefines program statics function declaration code :=
  rfl

/-- With no once cell, the function map of the module route with once reads and no arithmetic is
the one of the contract module route. -/
example (input : Closing.Input) (members : List Closing.Input)
    (links : List (Name × Clight.Function)) (selection : Closing.ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers) :
    input.contractModuleCellFunctions members links selection intSelected intIds [] =
      input.contractModuleFunctions members links selection intSelected intIds :=
  rfl

/-- A member whose cells pass the kernel's check `onceCellsCheck` and whose body is certified with
the once reads of the cells gives the premise `callees` of the module route with once reads at its
declaration: the premise on the standard externs is the second fact of the check. -/
example (input : Closing.Input) (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (lookup : functions input.declaration.name = some input.function)
    (checked : input.onceCellsCheck cells = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) false [] cells
        false false input.code) :=
  ready.onceCallee body partialApplicationsReady lookup (Closing.Input.of_onceCellsCheck checked).2
    bodyReady

/-- The claim of the module route with once reads is the claim over warm caller worlds at the
premise that the once statics are warm and their stored values. -/
example (counted : Bool) (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (statics : OnceStatics)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) :
    ContractOnceModuleCallRefinesOver counted base program projectionIds statics P function
        declaration code =
      ContractWarmModuleCallRefinesOver counted base program projectionIds
        (statics.Warm program.input) statics.stored P function declaration code :=
  rfl

/-- With no ground static, the function map of the module route with ground statics and once
reads is the one of the module route with once reads. -/
example (input : Closing.Input) (members : List Closing.Input)
    (links : List (Name × Clight.Function)) (selection : Closing.ContractSelection)
    (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    input.contractModuleTableFunctions members links selection intSelected intIds [] cells =
      input.contractModuleCellFunctions members links selection intSelected intIds cells :=
  rfl

end CertiLeanTest.Certify.OnceModule
