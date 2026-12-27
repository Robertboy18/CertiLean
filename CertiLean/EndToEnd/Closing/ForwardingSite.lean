/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Forward

/-! # Checked forwarding sites

`ForwardingSite` states `ScalarWrapperRefines` for a wrapper and a member for every closure
application relation, code map that sends the wrapper's partially applied functions to their
blocks, ownership policy, spine list, room and closure flag at which the member has a
`ModuleEntryClosureSpinesRefinesTo` claim. `Closing.Input.LineCalleeReady.forwardingSite` proves it
for a wrapper body made of a scalar prefix, a call of the member and a suffix with
`NoFurtherCalls`, from the line checks of the wrapper, `CalleeBodyReady` for every closure
application relation, a program whose input is the wrapper's certified program (`checked`), and
the member's lookup, code, extern-name check and C arity.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A checked forwarding site. The caller, initialization, argument ordering and
return code are fixed. The ownership policy and callback specification can be
chosen later, when an independent proof of the helper becomes available. -/
def ForwardingSite (init : ForwardScalars) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (input member : Closing.Input) (args : Array (Arg .impure)) : Prop :=
  ∀ (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
        CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (code : Name → Value) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool),
    (∀ {f : Name} {info : Direct.FunctionInfo}
      (source : PartialApplicationSourceFunction input.directContext LP64ClightContext.context f info)
      block, (clightModel program runtime).findSymbol source.identifier = some block →
        code f = .pointer block Offset.zero) →
    ModuleEntryClosureSpinesRefinesTo program runtime ids globals [member.declaration]
      member.function member.declaration member.code code keep tagged shared spines room closures
      applyClosure →
    ScalarWrapperRefines init program runtime ids globals input member args code keep tagged shared
      spines room closures applyClosure

/-- Link a validated caller to any implementation satisfying the helper theorem.
Only the name, arity and recorded body of the helper matter at this boundary.
Its code can use join points even when the caller is straight-line. -/
theorem Closing.Input.LineCalleeReady.forwardingSite (init : ForwardScalars)
    (input member : Closing.Input) (ready : input.LineCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (functions : Name → Option Clight.Function)
    (decl : LetDecl .impure) (args : Array (Arg .impure)) (suffix : Code .impure)
    (free : NoFurtherCalls suffix)
    (bodyReady : ∀ applyClosure,
      CalleeBodyReady input.programCertificate program runtime ids [member.declaration]
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
        functions (ready.callee program runtime) input.code)
    (checked : program.input = input.programCertificate.program)
    (lookup : functions member.declaration.name = some member.function)
    (value : member.declaration.value = .code member.code)
    (internal : member.externNameCheck = true)
    (arity : (member.declaration.params.toList.filter (!·.type.isVoid)).length =
      member.function.parameters.length)
    (shape : input.code = init.wrap (.let decl suffix))
    (target : decl.value = .fap member.declaration.name args) :
    ForwardingSite init program runtime ids globals input member args := by
  intro applyClosure code keep tagged shared spines room closures pointers claim
    arguments state entryState result bodyState forwarded typed bound order pre execution
  have notExtern : member.declaration.name ∉ Source.primNames := by
    simpa only [Closing.Input.externNameCheck, decide_eq_true_eq] using internal
  exact claim.wrapperThen init (List.mem_singleton_self _) (by simp)
    value notExtern lookup arity checked (ready.callee program runtime) rfl
    pointers (bodyReady applyClosure) free shape target typed bound order pre execution

end CertiLean.EndToEnd
