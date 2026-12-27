/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.BodyReady

/-!
# Checked calls of callees that apply closures

The call node `ClosureBodyReadyOn.call` ends the closure part of a body with a call `let y := g ys`
of a function `g` that the closure map maps, the callees whose bodies apply closures. This module
derives that node from the decidable call check of the body validator (`BodyModule.checkCall`,
`Body/Validate.lean`) over the closure map:

* `ordinaryCall directContext value`: `value` is the full application of a declaration that the
  emitter of `directContext` calls as an ordinary C function;
* `ClosureBodyReadyOn.ofCheckCall`: a `let` whose value is such a call and that passes
  `BodyModule.checkCall` over a module of targets in the closure map, followed by a body certified
  by `CalleeBodyReadyAt … counted []`, is certified by `ClosureBodyReadyOn … paps closures`.

All results hold for every program, runtime, module, closure map and body.
Compiler IR → C refinement.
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

/--
`ordinaryCall directContext value`: `value` is a full application `.fap name arguments` of a
declaration `name` that the function table of `directContext` has and calls as an ordinary C
function (`Direct.CallMode.ordinary`), not as a standard or inline extern.
-/
def ordinaryCall (directContext : Direct.Context) : LetValue .impure → Bool
  | .fap name _ =>
      match Direct.requireFunction directContext name with
      | .ok info =>
          match info.callMode with
          | .ordinary => true
          | _ => false
      | .error _ => false
  | _ => false

namespace ClosureBodyReadyOn

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name}
  {closures : Name → Option Clight.Function}

/--
**A checked ordinary call ends the closure part of a body.**
Let `module` be a body module of call targets in the closure map `closures`, `declaration` a `let`
whose value is a full application that the emitter of `callee` calls as an ordinary C function
(`ordinary`) and that passes the call check of `module` at the target `index` before `next`
(`checked`), and `next` a body certified by `CalleeBodyReadyAt … counted []` (`nextReady`), for
either value of `counted`. Then `.let declaration next` is certified by
`ClosureBodyReadyOn … paps closures`, by its call node (`ClosureBodyReadyOn.call`): the call check
gives the call, its argument and result types and its variable arguments
(`BodyModule.checkCall_elim`) and that the `let` is not a self tail call
(`BodyModule.checkCall_isTailCall_eq_false`), and `ordinary` excludes the standard extern branch.
For every program, runtime, module, closure map and body. Compiler IR → C refinement.
-/
theorem ofCheckCall {header : Program.HeaderBoundary}
    {profile : BodyProfile program runtime projectionIds header primitives}
    {module : BodyModule program closures} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    (checked : module.checkCall profile P callee index declaration next = true)
    (ordinary : ordinaryCall callee.directContext declaration.value = true)
    (nextReady :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee
        counted [] next) :
    ClosureBodyReadyOn certified program runtime projectionIds P primitives functions callee
      paps closures (.let declaration next) :=
  BodyModule.checkCall_elim checked
    (fun call parameterTypes variables resultType =>
      .call call (BodyModule.checkCall_isTailCall_eq_false checked) parameterTypes variables
        resultType nextReady)
    (fun call _ _ _ _ => by
      rw [call.value_eq] at ordinary
      simp [ordinaryCall, call.infoRequired, call.callMode] at ordinary)

end ClosureBodyReadyOn

end CertiLean.CompCert.V318.Concrete.Runtime
