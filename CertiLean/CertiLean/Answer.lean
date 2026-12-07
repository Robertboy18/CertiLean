/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Hypotheses
import CertiLean.Initial

/-!
# One program: `int main(void) { return 42; }`

Witnesses of two premises of `headline` and of H1 at one program (not the general pipeline):
`answer` passes `initialCheck` (`answer_initialCheck`), the kernel evaluates its translation to
CompCert4Lean's Clight (`answer_translate`), and H1 holds at it (`answer_clightAgrees`): every run
of our Clight semantics from it ends in 42 (`answer_result`, which assumes a run and does not show
one exists), and CompCert4Lean's Clight semantics runs its translation to 42 at every external-call
model (`answerClight_terminates`). This is not a complete instance of `headline`: there is no
`EntryCheck.check` certificate, the entry-program equation or a successful backend compilation
here, and `answer`'s `main` returns 42 directly instead of through the call wrapper of
`zeroParameterProgram`.
-/

namespace CertiLean

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean

/-- `int main(void) { return 42; }`. -/
def answerFunction : Clight.Function where
  returnType := .int .i32 .signed Clight.noAttr
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := []
  body := .return (some (.constInt 42 (.int .i32 .signed Clight.noAttr)))

/-- The program of `answerFunction`, with `main` named 1 and public, and no composites. -/
def answerInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(.one, .function (.internal answerFunction))]
  publicNames := [.one]
  main := .one

/-- `answerInput` as a checked program (it has no composite types). -/
def answer : CheckedProgram := ⟨answerInput, _, rfl⟩

/-- `answer` passes the initial-state check. -/
theorem answer_initialCheck : initialCheck answer = true := by
  decide +kernel

/-- The CompCert4Lean Clight program of `answer`: its `main` returns `Int.repr 42`, and its
composite environment is empty. -/
def answerClight : Cfrontend.Clight.program where
  prog_defs := [(.xH, .Gfun (.Internal
    { fn_return := Cfrontend.Ctypes.type_int32s
      fn_callconv := Common.AST.cc_default
      fn_params := [], fn_vars := [], fn_temps := []
      fn_body := .Sreturn (some (.Econst_int (Translate.int32 42) Cfrontend.Ctypes.type_int32s)) }))]
  prog_public := [.xH]
  prog_main := .xH
  prog_types := []
  prog_comp_env := Lib.Maps.PTree.empty _
  prog_comp_env_eq := rfl

/-- The kernel evaluates the translation of `answer` to `answerClight`. -/
theorem answer_translate : Translate.program answer.input = .OK answerClight :=
  rfl

open CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors CompCert4Lean.Common.Globalenvs

/-- Our Clight semantics runs `answer` from an initial state only to the result 42. -/
theorem answer_result {w : UInt32} {state : ClightSemantics.State (clightModel answer closed)}
    (initial : ClightSemantics.InitialState (clightModel answer closed) answer.input state)
    (runs : LeanCodegen.EndToEnd.RunsToFinal answer closed state w) : w = 42 := by
  obtain ⟨traces, final, steps, done⟩ := runs
  cases initial with
  | main hmemory hsymbol hfunction htype =>
    have hs : (clightModel answer closed).findSymbol answer.input.main = some .one := rfl
    rw [hs] at hsymbol
    cases hsymbol
    have hf : (clightModel answer closed).findFunctionPointer .one =
        some (.internal answerFunction) := rfl
    rw [hf] at hfunction
    cases hfunction
    have hb : answerFunction.body = .return (some (.constInt 42 (.int .i32 .signed Clight.noAttr))) :=
      rfl
    cases steps with
    | refl => cases done
    | cons hstep htail =>
      cases hstep with
      | internalFunction hentry =>
        rw [hb] at htail
        cases htail with
        | refl => cases done
        | cons hstep htail =>
          cases hstep with
          | returnSome heval hcast hfree =>
            cases heval
            case lvalue => rename_i lvalue _; cases lvalue
            have hc : ∀ memory, (clightModel answer closed).cast
                ((clightModel answer closed).intValue 42) (.int .i32 .signed Clight.noAttr)
                (.int .i32 .signed Clight.noAttr) memory =
                some ((clightModel answer closed).intValue 42) := fun _ => rfl
            cases Option.some.inj (hcast.symm.trans (hc _))
            cases htail with
            | refl => cases done; rfl
            | cons hstep _ => cases hstep

/-- CompCert4Lean's Clight semantics runs `answerClight` to 42 with the empty trace, at every
external-call model. -/
theorem answerClight_terminates (xi : ExternalCalls) :
    program_behaves (Cfrontend.Clight.semantics1 xi answerClight)
      (Terminates E0 (Translate.int32 42)) := by
  obtain ⟨m0, hm⟩ := Genv.init_mem_exists _ _ (Cfrontend.Ctypes.program_of_program answerClight)
    (by intro id v hin; simp [Cfrontend.Ctypes.program_of_program, answerClight] at hin; cases hin)
  refine .program_runs _ _ (.intro .xH _ m0 hm rfl rfl rfl) ?_
  refine .state_terminates _ (Cfrontend.Clight.state.Returnstate (.Vint (Translate.int32 42)) .Kstop m0)
    _ ?_ ?_
  · refine .star_step _ _ _ _ _ _
      (Cfrontend.Clight.step.step_internal_function _ _ _ _ (Lib.Maps.PTree.empty _)
        (Lib.Maps.PTree.empty _) m0 ⟨m0, .nil _, .nil _ _, .nil _, rfl⟩) ?_ rfl
    exact .star_step _ _ _ _ _ _
      (Cfrontend.Clight.step.step_return_1 _ _ _ _ _ _ _ _ m0 (.const_int _ _) rfl rfl)
      (.star_refl _) rfl
  · exact Cfrontend.Clight.final_state.intro _ _

/-- **H1 holds at `answer`** (one program): a satisfiability witness of `ClightAgrees`. -/
theorem answer_clightAgrees : ClightAgrees answer := by
  intro q translated w ⟨state, initial⟩ runs xi
  rw [answer_translate] at translated
  cases translated
  obtain rfl := answer_result initial (runs state initial)
  exact answerClight_terminates xi

end CertiLean
