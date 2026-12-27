/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct.Body

import all Lean.Compiler.LCNF.Basic

/-!
# Inversion of switch-arm and jump emission

A successful `Direct.emitSwitchArms` run on a nonempty alternative list splits into the
emission of the first alternative's body, the emission of the remaining alternatives and the
arm built from the first body, with one proof for constructor and default alternatives.
A successful jump emission splits into the join point, its arity check, the argument and
assignment emissions and the final `goto`.
-/

@[expose] public section

namespace CertiLean.EmitC.Direct

open Lean.Compiler.LCNF

/-- A successful switch-arm emission on a nonempty alternative list: the first alternative's
body, the remaining arms, and the first arm. A constructor alternative's arm carries its
constructor index, except that it is the default arm when it is the last one and `replaceFinal`
is set; a default alternative's arm has no index. -/
theorem emitSwitchArms_cons_ok
    {context : Context}
    {replaceFinal : Bool}
    {alternative : Alt .impure}
    {alternatives : List (Alt .impure)}
    {arms : List (Option Nat × List SStatement)}
    (emitted : emitSwitchArms context replaceFinal (alternative :: alternatives) = .ok arms) :
    ∃ body rest,
      emitCode context alternative.getCode = .ok body ∧
        emitSwitchArms context replaceFinal alternatives = .ok rest ∧
        arms =
          (match (generalizing := false) alternative with
            | .ctorAlt info _ _ =>
                if replaceFinal && alternatives.isEmpty then none else some info.cidx
            | _ => none, [body]) :: rest := by
  rcases alternative with ⟨_, _, _, himpure⟩ | ⟨info, code⟩ | code
  · cases himpure
  all_goals
    cases alternatives with
    | nil =>
        cases replaceFinal
        all_goals
          lowering_cases emitted [emitSwitchArms] with body
          subst emitted
          exact ⟨body, [], hbody, by simp only [emitSwitchArms] <;> rfl, by first | rfl | simp⟩
    | cons next alternatives =>
        lowering_cases emitted [emitSwitchArms] with body rest
        subst emitted
        exact ⟨body, rest, hbody, hrest, by first | rfl | simp⟩

/-- `emitSwitchArms_cons_ok` for a constructor alternative. -/
theorem emitSwitchArms_ctorAlt_ok {context : Context} {replaceFinal : Bool} {info : CtorInfo}
    {code : Code .impure} {alternatives : List (Alt .impure)} {arms : List (Option Nat × List SStatement)}
    (emitted : emitSwitchArms context replaceFinal (.ctorAlt info code :: alternatives) = .ok arms) :
    ∃ body rest, emitCode context code = .ok body ∧
      emitSwitchArms context replaceFinal alternatives = .ok rest ∧
      arms = (if replaceFinal && alternatives.isEmpty then none else some info.cidx, [body]) :: rest :=
  emitSwitchArms_cons_ok emitted

/-- `emitSwitchArms_cons_ok` for a default alternative. -/
theorem emitSwitchArms_default_ok {context : Context} {replaceFinal : Bool} {code : Code .impure}
    {alternatives : List (Alt .impure)} {arms : List (Option Nat × List SStatement)}
    (emitted : emitSwitchArms context replaceFinal (.default code :: alternatives) = .ok arms) :
    ∃ body rest, emitCode context code = .ok body ∧
      emitSwitchArms context replaceFinal alternatives = .ok rest ∧ arms = (none, [body]) :: rest :=
  emitSwitchArms_cons_ok emitted

/-- A successful jump emission: the join point is known, the argument count matches its
parameters, the arguments and the parameter assignments emit, and the block is the assignments
followed by the `goto` to the join point. -/
theorem emitBasicBlock_jmp_ok
    {context : Context}
    {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)}
    {statements : List SStatement}
    (emitted : emitBasicBlock context (.jmp fvarId arguments) = .ok statements) :
    ∃ join values assignments,
      context.joinInfo fvarId = some join ∧ arguments.size = join.params.size ∧
        emitArgs context arguments = .ok values ∧
        (join.params.toList.zip values).mapM
            (fun assignment => do
              return Surface.Statement.assign (← parameterExpression assignment.1) assignment.2) =
          .ok assignments ∧
        statements = assignments ++ [.goto (binderName join.binderName)] := by
  lowering_cases emitted [emitBasicBlock] with join arity values assignments
  exact ⟨join, values, assignments, hjoin, by simpa using harity, hvalues, hassignments, emitted.symm⟩

end CertiLean.EmitC.Direct
