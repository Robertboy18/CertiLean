/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Validation
import LeanCodegen.Tactic.Codegen.HeaderRoute

/-!
# `certify_codegen`

`certify_codegen f` certifies the C code Lean's emitter produces for the
declaration `f` of the current module: it runs `certifyDeclaration f` (record,
bridge, kernel evaluation, fragment selection, instantiation and audit) and
keeps the declarations it adds under `f.codegen`, among them

* `f.codegen.refines : Refines f.codegen.program f.codegen.function
  f.codegen.params f.codegen.code fragment.Contract`, and
* `f.codegen.returns`, when every way through the body returns a scalar `run`
  computes: `∀ x₁ … xₙ, Returns f.codegen.program f.codegen.function
  [.row₁ x₁, …] result`, and for a body with `cases` blocks the conjunction of
  such statements over the ways through the blocks, each with the parameters
  they examine fixed to their tags (`resultsOf`).

On the call route (`certifyCalls`) they are `f.codegen.computes`, `f.codegen.total`
and `f.codegen.returns : ∀ x₀ … xₙ, Returns f.codegen.program
f.codegen.function [.row₀ x₀, …] (.row (f x₀ …))`, whose result is the Lean
definition applied to the arguments (`EndToEnd.Returns.of_computes`).

For a declaration whose one parameter is an object of type `Option UInt32` and
whose body is a `cases` block on it (the fragments `objectTag` and
`objectField`), they are `f.codegen.refines : ObjectRefines f.codegen.program
f.codegen.function f.codegen.parameter f.codegen.code contract` and, when the
ways through the body for `none` and for `some n` return scalars `run`
computes, `f.codegen.returns : ObjectReturns … none result₀ ∧ ∀ n : UInt32,
ObjectReturns … (some n) result₁`.

On the validator route (`EndToEnd.CallRefines`), when the body validator
leaves holes in the witness of the body, `certifyDeclaration` states the
residual `f.codegen.residual : Prop`, `∀ hole ∈ f.codegen.holes,
CalleeBodyReady … hole`. `certify_codegen f` then fails in the phase
`G (residual)` with the statement of the residual. `certify_codegen f by tac`
proves `f.codegen.residual` with the tactic `tac`, reports the goals `tac`
leaves as unsolved goals, and when it closes them builds `f.codegen.body_ready`
from the proof and one kernel evaluation of the validator check
(`BodyModule.check_sound_of_holes`); `f.codegen.refines` is then the statement
of the automatic case. When the validator leaves no hole, `f.codegen.residual`
is `∀ hole ∈ [], …` and `tac` still proves it. `certify_codegen f` states the
same `f.codegen.holes`, `[]`, and `f.codegen.residual` when the validator
certifies the body by itself, so that the executable accepts the certificates
of `certify_codegen f by tac` then.

For an `@[extern]` function `f` the command first runs the header route (`headerRoute?`,
`Tactic.Codegen.HeaderRoute`): when the header table has the row of `f` and its C function, it adds
`f.codegen.computes` (the row's `Computes` theorem) and `f.codegen.total` (level (3) at Clight
from it); when the table has none, it fails in R with the reason naming the missing row.

When `certifyDeclaration` rejects `f`, the command adds nothing and fails
with `certify_codegen: <phase>: <reason>`. The kernel's heartbeats per step
(`Certified.kernelHeartbeats`) are traced under `trace.LeanCodegen.kernel`, and
reported in a warning when together they exceed `kernelBudget`. The trace also
shows the number of LCNF nodes of the body and, for every step, its wall-clock
time, heartbeats, the kernel's share of both and the size of the declarations
it adds (`Certified.costText`). Heartbeats
count allocations, so the warning does not depend on the load of the machine.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Elab Command

/--
The kernel budget of one declaration, in the thousands of heartbeats that
`maxHeartbeats` counts; AUTOMATION_PLAN 5.6 sets 5 s. Under `lake env lean`,
the declarations of `EndToEnd.Examples` use 24300 to 24900 heartbeats and the
casesLine declarations of `EndToEnd.Examples.Cases` 25100 to 26400; `lake build`
counts about 5% more, up to 27900. The casesLine declarations cost more for
their larger programs, not for the casesLine test (`EndToEnd.Fragment.accepts`
and `EndToEnd.lexicalCheck` together take under 400): in the pipeline evaluation
(`f.codegen.evaluation_eq`, up to 800 more) and, in `f.codegen.ready`, in
emitting and lowering every arm (`EndToEnd.Closing.Input.entryCheck`, up to
1900). The object declarations `isSome'` and `getOr0` of
`EndToEnd.IsSome.Source` and `EndToEnd.GetOr0.Source` use 22000 and 23100. The
budget is 35000, 25% above the largest.
-/
def kernelBudget : Nat := 35000

/--
`certify_codegen f` adds `f.codegen.refines` and, when every way through the
body returns a computed scalar, `f.codegen.returns`, the theorems that the Clight function of
`f` refines its impure LCNF body and returns its result, and runs
`#assert_axioms` on them; see `certifyDeclaration`. `certify_codegen f by tac` proves the
residual `f.codegen.residual` of the validator route with `tac` first.
-/
syntax (name := certifyCodegen) "certify_codegen " ident (" by " tacticSeq)? : command

@[command_elab certifyCodegen] def elabCertifyCodegen : CommandElab := fun stx => do
  match stx with
  | `(certify_codegen $id $[by $tactic?]?) =>
      let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let saved ← getEnv
      let closeResidual? := tactic?.map fun tactic goal => do
        let remaining ← Tactic.run goal (Tactic.evalTactic tactic)
        Term.synthesizeSyntheticMVarsNoPostponing
        if remaining.isEmpty then
          return true
        Term.reportUnsolvedGoals remaining
        return false
      -- An `@[extern]` function: its header row (`headerRoute?`), before the other phases.
      let decision : DecisionM Certified := do
        if let some certified ← headerRoute? f then return certified
        certifyDeclaration f closeResidual?
      match ← liftTermElabM decision.run with
      | .error rejection =>
          setEnv saved
          throwError "certify_codegen: {rejection.phase}: {rejection.reason}"
      | .ok certified =>
          let total := certified.kernelHeartbeats.foldl (· + ·.2) 0
          let steps := ", ".intercalate (certified.kernelHeartbeats.toList.map
            fun (step, heartbeats) => s!"{step} {heartbeats}")
          trace[LeanCodegen.kernel] "certify_codegen {f}: {certified.fragment}; \
            heartbeats: {steps}"
          trace[LeanCodegen.kernel] "certify_codegen {f}: costs: {certified.costText}"
          if total > kernelBudget then
            logWarning m!"certify_codegen: budget: the kernel used {total} heartbeats on {f} \
              (over {kernelBudget}): {steps}"
          Axioms.assertAxioms
            (#[certified.refines] ++ certified.returns?.toArray ++ certified.total?.toArray ++
              certified.returnsAtCalls?.toArray)
            Axioms.defaultAllowed
  | _ => throwUnsupportedSyntax

end LeanCodegen.Tactic.Codegen
