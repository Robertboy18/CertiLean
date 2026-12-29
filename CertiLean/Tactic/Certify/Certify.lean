/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction

public import CertiLean.Base.Names
public import CertiLean.Contract.Registry
public import CertiLean.Contract.Rows.Inline.Address
public import CertiLean.Contract.Rows.Inline.ArrayUpdates
public import CertiLean.Contract.Rows.Inline.BuildString
public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.Compare
public import CertiLean.Contract.Rows.Inline.Constants
public import CertiLean.Contract.Rows.Inline.ExactDivision
public import CertiLean.Contract.Rows.Inline.Exclusive
public import CertiLean.Contract.Rows.Inline.Floats
public import CertiLean.Contract.Rows.Inline.Marks
public import CertiLean.Contract.Rows.Inline.NatArith
public import CertiLean.Contract.Rows.Inline.NumberCalls
public import CertiLean.Contract.Rows.Inline.OfNat
public import CertiLean.Contract.Rows.Inline.Owned
public import CertiLean.Contract.Rows.Inline.ScalarReserve
public import CertiLean.Contract.Rows.Inline.ScalarUpdates
public import CertiLean.Contract.Rows.Inline.Strings
public import CertiLean.Tactic.Certify.Task.Start
public import CertiLean.Contract.Rows.Inline.ToInt
public import CertiLean.Contract.Rows.Inline.TrailingZeros
public import CertiLean.Contract.Rows.Inline.Utf8
public import CertiLean.Tactic.Certify.Built.Task
public import CertiLean.Tactic.Certify.Debug.PrintMerge
public import CertiLean.Tactic.Certify.FreshObjects
public import CertiLean.Tactic.Certify.HeaderRoute
public import CertiLean.Tactic.Certify.Imported
public import CertiLean.Tactic.Certify.Publication.Assemble
public import CertiLean.Tactic.Certify.Publication.Entry
public import CertiLean.Tactic.Certify.Publication.LocalReader
public import CertiLean.Tactic.Certify.Validation

/-!
# `certilean`

`certilean f` certifies the C code Lean's emitter produces for the
declaration `f` of the current module: it runs `certifyDeclaration f` (record,
bridge, kernel evaluation, fragment selection, instantiation and audit) and
keeps the declarations it adds under `f.certified`, among them

* `f.certified.refines : Refines f.certified.program f.certified.function
  f.certified.params f.certified.code fragment.Contract`, and
* `f.certified.returns`, when every way through the body returns a scalar `run`
  computes: `∀ x₁ … xₙ, Returns f.certified.program f.certified.function
  [.row₁ x₁, …] result`, and for a body with `cases` blocks the conjunction of
  such statements over the ways through the blocks, each with the parameters
  they examine fixed to their tags (`resultsOf`).

On the call route (`certifyCalls`) they are `f.certified.computes`, `f.certified.total`
and `f.certified.returns : ∀ x₀ … xₙ, Returns f.certified.program
f.certified.function [.row₀ x₀, …] (.row (f x₀ …))`, whose result is the Lean
definition applied to the arguments (`EndToEnd.Returns.of_computes`).

For a declaration whose one parameter is an object of type `Option UInt32` and
whose body is a `cases` block on it (the fragments `objectTag` and
`objectField`), they are `f.certified.refines : ObjectRefines f.certified.program
f.certified.function f.certified.parameter f.certified.code contract` and, when the
ways through the body for `none` and for `some n` return scalars `run`
computes, `f.certified.returns : ObjectReturns … none result₀ ∧ ∀ n : UInt32,
ObjectReturns … (some n) result₁`.

On the validator route (`EndToEnd.CallRefines`), when the body validator
leaves holes in the witness of the body, `certifyDeclaration` states the
residual `f.certified.residual : Prop`, `∀ hole ∈ f.certified.holes,
CalleeBodyReady … hole`. `certilean f` then fails in the phase
`G (residual)` with the statement of the residual. `certilean f by tac`
proves `f.certified.residual` with the tactic `tac`, reports the goals `tac`
leaves as unsolved goals, and when it closes them builds `f.certified.body_ready`
from the proof and one kernel evaluation of the validator check
(`BodyModule.check_sound_of_holes`); `f.certified.refines` is then the statement
of the automatic case. When the validator leaves no hole, `f.certified.residual`
is `∀ hole ∈ [], …` and `tac` still proves it. `certilean f` states the
same `f.certified.holes`, `[]`, and `f.certified.residual` when the validator
certifies the body by itself, so that the executable accepts the certificates
of `certilean f by tac` then.

For an `@[extern]` function `f` the command first runs the header route (`headerRoute?`,
`Tactic.Certify.HeaderRoute`): when the header table has the row of `f` and its C function, it adds
`f.certified.computes` (the row's `Computes` theorem) and `f.certified.total` (Lean source → C correctness
from it); when the table has none, it fails in R with the reason naming the missing row.

For a declaration `f` of an imported module that is neither `@[extern]` nor `@[implemented_by]`,
the command runs `Imported.certifyImported f` (`Tactic.Certify.Imported`) instead of
`certifyDeclaration f`: the recording is computed from the source of that module, elaborated
again and compared with its build, and the other steps are the same; the certificates are
declarations of the current module. So a module that imports `M` certifies the declarations of
`M` without changing `M`. The identifier `f` is a global constant or, by its name as written, the
`private` declaration of one imported module (`resolveConst`, `Base.Names`), whose certificates
are then under its private name `_private.M.0.f.certified`. For such a declaration no budget warning
is given.

When `certifyDeclaration` rejects `f`, the command adds nothing and fails
with `certilean: <phase>: <reason>`. The kernel's heartbeats per step
(`Certified.kernelHeartbeats`) are traced under `trace.CertiLean.kernel`, and
reported in a warning when together they exceed `kernelBudget`. The trace also
shows the number of LCNF nodes of the body and, for every step, its wall-clock
time, heartbeats, the kernel's share of both and the size of the declarations
it adds (`Certified.costText`). Heartbeats
count allocations, so the warning does not depend on the load of the machine.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command

/--
The kernel budget of one declaration, in the thousands of heartbeats that
`maxHeartbeats` counts; AUTOMATION_PLAN 5.6 sets 5 s. Under `lake env lean`,
the declarations of `EndToEnd.Examples` use 24300 to 24900 heartbeats and the
casesLine declarations of `CertiLeanExamples.Examples.Cases` 25100 to 26400; `lake build`
counts about 5% more, up to 27900. The casesLine declarations cost more for
their larger programs, not for the casesLine test (`EndToEnd.Fragment.accepts`
and `EndToEnd.lexicalCheck` together take under 400): in the pipeline evaluation
(`f.certified.evaluation_eq`, up to 800 more) and, in `f.certified.ready`, in
emitting and lowering every arm (`EndToEnd.Closing.Input.entryCheck`, up to
1900). The object declarations `isSome'` and `getOr0` of
`CertiLeanExamples.IsSome.Source` and `CertiLeanExamples.GetOr0.Source` use 22000 and 23100. The
budget is 35000, 25% above the largest.
-/
def kernelBudget : Nat := 35000

/--
`certilean f` adds `f.certified.refines` and, when every way through the
body returns a computed scalar, `f.certified.returns`, the theorems that the Clight function of
`f` refines its impure LCNF body and returns its result, and runs
`#assert_axioms` on them and on `f.certified.total`, `f.certified.returnsAtCalls` and
`f.certified.returnsValue` when certify states them; see `certifyDeclaration`, and
`Imported.certifyImported` for a compiled declaration of an imported module, where `f` may also
name, as written, the `private` declaration of one imported module (`resolveConst`).
`certilean f by tac` proves the residual `f.certified.residual` of the validator route with
`tac` first.

`certilean f with_members [g, ...]` retains the explicitly named local functions as
members of the same checked contract module even when the compiler has inlined their calls.
Each member is recorded through `codeName` and must have a real emitted body. Repeated code
roots are retained once; at least one must be distinct from the primary root. A module that the
contract module route does not take goes to the counted route with the same members, whose claims
`certilean_world f` states. This form rejects unsupported module bodies, imported roots, extern
roots and residual tactics.
-/
syntax (name := certifyCertiLean) "certilean " ident
  (" with_members " "[" ident,* "]")? (" by " tacticSeq)? : command

/-- `certilean f for_refinement` asks for `f.certified.refines` on an imported body.
Use a separate file for the default result since both forms populate `f.certified`. -/
syntax (name := certifyForRefinement) "certilean " ident &" for_refinement" : command

/-- The public claims checked together by both forms of the command. -/
private def certificateNames (c : Certified) : Array Name :=
  #[c.refines] ++ c.returns?.toArray ++ c.total?.toArray ++
    c.returnsAtCalls?.toArray ++ c.returnsValue?.toArray ++ c.extraTotals.map Prod.fst

/-- Elaborate and audit the command, returning the same certificate for reporting. -/
def certifyAudited (stx : Syntax) (linkLimit? : Option Nat := none) :
    CommandElabM (Certified × Array Name) := do
  let (stx, refinementOnly) ← match stx with
    | `(certilean $id for_refinement) => pure ((← `(certilean $id)).raw, true)
    | _ => pure (stx, false)
  match stx with
  | `(certilean $id $[with_members [$members,*]]? $[by $tactic?]?) =>
      let f ← liftCoreM <| resolveConst id
      let memberIds := members.map (·.getElems) |>.getD #[]
      let memberSpecs ← memberIds.toList.mapM fun member => liftCoreM (resolveConst member)
      let saved ← getEnv
      let closeResidual? := tactic?.map fun tactic goal => do
        let remaining ← Tactic.run goal (Tactic.evalTactic tactic)
        Term.synthesizeSyntheticMVarsNoPostponing
        if remaining.isEmpty then
          return true
        Term.reportUnsolvedGoals remaining
        return false
      -- An `@[extern]` function: its header row (`headerRoute?`), before the other phases.
      -- A compiled declaration of an imported module: its recording from the module's source.
      -- The flag: whether the recording is that of an imported module.
      let decision : DecisionM (Certified × Bool) := do
        if refinementOnly then return (← Imported.certifyRefinement f linkLimit?, true)
        if members.isSome && memberSpecs.isEmpty then
          reject "R (record)" "with_members needs a member distinct from the primary root"
        unless memberSpecs.isEmpty do
          let env ← getEnv
          if (env.getModuleIdxFor? f).isSome || isExtern env f then
            reject "R (record)" "with_members requires a declaration of the current module"
          if closeResidual?.isSome then
            reject "R (record)" "with_members does not accept a residual tactic"
          return (← certifyDeclarationWithMembers f closeResidual? memberSpecs, false)
        if let some certified ← headerRoute? f then return (certified, false)
        let env ← getEnv
        let physical := codeName env f
        if (env.getModuleIdxFor? physical).isSome && !isExtern env physical &&
            (Compiler.getImplementedBy? env physical).isNone then
          return (← Imported.certifyImported f closeResidual? linkLimit?, true)
        return (← certifyDeclaration f closeResidual?, false)
      match ← liftTermElabM decision.run with
      | .error rejection =>
          setEnv saved
          let detail := m!"certilean: {rejection.phase}: {rejection.reason}"
          -- Ordinary module imports may hide both the checker and the bodies
          -- of LCNF projections. A missing reduction can look like a hole.
          if let some (.axiomInfo _) := saved.find? ``CertiLean.EndToEnd.evaluateInKernel then
            throwError "{detail}\nThe checker body is hidden. Use `import all CertiLean` or `import all` on the command module."
          throwError detail
      | .ok (certified, imported) =>
          let total := certified.kernelHeartbeats.foldl (· + ·.2) 0
          let steps := ", ".intercalate (certified.kernelHeartbeats.toList.map
            fun (step, heartbeats) => s!"{step} {heartbeats}")
          trace[CertiLean.kernel] "certilean {f}: {certified.fragment}; \
            heartbeats: {steps}"
          trace[CertiLean.kernel] "certilean {f}: costs: {certified.costText}"
          if total > kernelBudget && !imported then
            logWarning m!"certilean: budget: the kernel used {total} heartbeats on {f} \
              (over {kernelBudget}): {steps}"
          let names := certificateNames certified
          let (bad, used) ← liftCoreM (Axioms.audit names Axioms.defaultAllowed)
          unless bad.isEmpty do Axioms.assertAxioms names Axioms.defaultAllowed
          return (certified, used)
  | _ => throwUnsupportedSyntax

/-- The brief audit used by the declaration command and existing callers. -/
def certifyCommand (stx : Syntax) (linkLimit? : Option Nat := none) : CommandElabM Certified := do
  let (certified, _) ← certifyAudited stx linkLimit?
  logInfo m!"#assert_axioms: checked {(certificateNames certified).size}, all within {Axioms.defaultAllowed}"
  return certified

/-- Elaborates `certilean f`: runs `certifyCommand` on the command and discards the certificate it returns. -/
@[command_elab certifyCertiLean, command_elab certifyForRefinement] def elabCertifyCertiLean :
    CommandElab := fun stx => discard (certifyCommand stx)

end CertiLean.Tactic.Certify
