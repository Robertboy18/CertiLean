/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.PapLine

public import CertiLean.EndToEnd.Closing.PapLine
public import CertiLean.Tactic.Certify.Module

/-!
# The readiness theorem of a member of a module

`addMemberReady` adds the input and the readiness theorem of one member of the module of a function
`f` other than `f`, of the first of three routes that the kernel accepts: the line route
(`Closing.Input.LineCalleeReady`), the validator route (`Closing.Input.CalleeReady`) and, when asked
for, the line route after partial applications (`Closing.Input.PapLineCalleeReady`). Each theorem is
a corollary of a soundness theorem for all inputs at the kernel's reduction of a Boolean check of
the input.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Module

open Lean Meta Elab
open CertiLean.EndToEnd

/-- Check all callee bodies before asking the kernel to prove readiness for the first one.
Each alternative tests a necessary part of the corresponding `Closing.Input` check. A late
rejection would otherwise discard every proof built so far, once per attempted route. Success
only admits the candidates to `addMemberReady`, which checks the full proof as usual. -/
def checkMemberBodies (ctx : Context) (papLine : Bool) : TermElabM Unit := do
  let some sectionCtx := ctx.sectionContext? | return
  for j in ctx.members.tail do
    let some fn := ctx.evaluation.definitions[j]? | continue
    let .code body := fn.declaration.value | continue
    let direct := EmitC.FunctionContext.forDeclaration sectionCtx fn.declaration
    let params := fn.declaration.params.toList.filter fun p => !EmitC.Utf8.Expr.bytesIsVoid p.type
    let bound := params.map (·.fvarId)
    let globals := Closing.lineGlobals direct body
    let self := Closing.selfCallsCheck direct.currentFunction direct.currentParameters.toList body
    if self && Closing.lineCheck globals bound body then continue
    if Closing.ProjectedLineReady.check direct body then continue
    if papLine && self && Closing.papCasesCheck globals bound body then continue
    throwError "the member {fn.declaration.name} is of neither the line nor the validator route"

/--
The input `f.certified.callee.g.input` of the member `g` at the index `j` of the evaluation of the
recording of `f` (`addMemberInput`, at the inline-closure header when `inline` holds) and
its readiness theorem `f.certified.callee.g.ready`: of the line route
(`Closing.Input.LineCalleeReady`, `addLineReady`); else of the validator route,
`Closing.Input.CalleeReady`, whose bodies may partially apply functions (`ProjectedLineReady`),
from the kernel's reduction of `Closing.Input.calleeCheck` to `true`
(`Closing.Input.of_calleeCheck_of_evaluation_eq`); else, when `papLine` holds, of the line route
after partial applications, `Closing.Input.PapLineCalleeReady`, whose bodies may also read closed
terms and call functions after their partial applications (`PapLineReady`), from the kernel's
reduction of `Closing.Input.papLineCalleeCheck` to `true`
(`Closing.Input.of_papLineCalleeCheck_of_evaluation_eq`). It returns the member, the name of its
readiness structure and the kernel's heartbeats, and throws when the member is of none of these
routes.
-/
def addMemberReady (hooks : Hooks) (module : Context) (inline papLine : Bool) (j : Nat) :
    TermElabM (Member × Name × Nat) := do
  let (name, calleeNs, inputE) ← addMemberInput hooks module inline j
  let readyName := calleeNs ++ `ready
  let checked (route sound : Name) (doc : String) : TermElabM Nat :=
    hooks.addTheorem readyName (mkApp (mkConst route) inputE)
      (mkAppN (mkConst sound)
        #[inputE, module.evaluationBits, module.evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])
      doc
  let (route, heartbeats) ← try
      pure (``Closing.Input.LineCalleeReady,
        ← addLineReady hooks module name readyName inputE)
    catch error => try
        stepFails readyName error
        pure (``Closing.Input.CalleeReady, ← checked ``Closing.Input.CalleeReady
          ``Closing.Input.of_calleeCheck_of_evaluation_eq
          s!"The body of `{name}`, a member of the module of `{module.f}`, is ready for the \
            validator route (`Closing.Input.CalleeReady`), from the kernel's reduction of \
            `Closing.Input.calleeCheck` to `true`.")
      catch error => try
          stepFails readyName error
          unless papLine do throwError "no line route after partial applications"
          pure (``Closing.Input.PapLineCalleeReady, ← checked ``Closing.Input.PapLineCalleeReady
            ``Closing.Input.of_papLineCalleeCheck_of_evaluation_eq
            s!"The body of `{name}`, a member of the module of `{module.f}`, is ready for the \
              line route after partial applications (`Closing.Input.PapLineCalleeReady`), from \
              the kernel's reduction of `Closing.Input.papLineCalleeCheck` to `true`.")
        catch error =>
          stepFails readyName error
          throwError "the member {name} is of neither the line nor the validator route"
  let member : Member :=
    { name, input := inputE, ready := mkConst readyName, bodyReady := calleeNs ++ `body_ready }
  return (member, route, heartbeats)

end CertiLean.Tactic.Certify.Module
