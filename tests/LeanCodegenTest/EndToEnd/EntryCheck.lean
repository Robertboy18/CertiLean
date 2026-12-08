/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.EntryCheck
import LeanCodegen.EndToEnd.Examples
import LeanCodegen.EndToEnd.Examples.Cases

/-!
# Instances of `EntryCheck.check`, one in each closed fragment

Scope: five functions of `LeanCodegen.EndToEnd.Examples`, each certified by `certify_codegen`:
`answer` (`fun _ => 42` at `UInt32`, the row `Certify3_answer` of the retired Rocq route) in
`Fragment.straightLine` at `3`; `identity` (the row of `identity`) in `Fragment.return` at `7`;
`classify` (the row of `classify`) in `Fragment.casesLine` at `red`, `green`, `5` and `9` (the
colors as their tags `0` and `1`); and the 64-bit results `mask` (`UInt64`,
`Fragment.straightLine`) at `1` and `5`, and `second` (`USize`, `Fragment.return`) at `1` and
`0x100000007`, whose word is the low 32 bits `7`.

The certificate of each is data (`EntryCheck.Certificate`): the recording `codegen.record` of
the function, the flags `inlineClosure` and `filtered` (both `false`), the index `0` and the
fragment. The kernel evaluates the pipeline on the recording, rechecks its validity and its
checks, and evaluates `EntryCheck.check` to `true` (`decide +kernel`); `EntryCheck.check_sound`
gives the run of every checked program whose input is the entry program to the word of the
result, at every runtime interface, from every initial state. The entry is the bridge's
(`lean_codegen_entry`, the temporary `freshIdentifier 0`). `answer_inputCheck` is the check at
the pipeline input of the certifier (`EntryCheck.inputCheck`). `answer_checkAt`,
`identity_checkAt` and `classify_checkAt` are the check at the certificate's program
(`EntryCheck.checkAt`, which decides no equality of a program input, an identifier or a
function), and `answer_target`, `identity_target` and `classify_target` its premise
`Certificate.target? c = some (input, callee, function)` at the certifier's input; `answer_runs`
is `checkAt_sound` at them. `answer_globals`, `identity_globals` and `classify_globals` are the
global-name checks of `inputOf` on the identifiers (`Evaluation.globalsCheckWithoutNumbers`) at
the three evaluations, and `answer_definedGlobals` the filtered ones
(`Evaluation.definedGlobalsTestWithoutNumbers`) at `answer`. The last sections keep the base
`Certificate`, `wordCheck`, `of_wordCheck`, `check` and `check_sound` as frozen copies, the base
`check_sound` proved from `EntryCheck.inputCheck_sound`, and the base instances at `answer`,
`identity` and `classify` over them.
-/

namespace LeanCodegenTest.EndToEnd.EntryCheck

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.EntryCheck

/-- The entry identifier of the bridge. -/
def entryIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_entry"

/-- The check holds at `answer`, the argument `3`, the result `42` and the word `42`. -/
theorem answer_check :
    check LeanCodegen.EndToEnd.Examples.answer.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.answer.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.answer.codegen.input.function [.uint32 3] (.uint32 42) 42
      ⟨LeanCodegen.EndToEnd.Examples.answer.codegen.record, false, false, 0,
        .fragment .straightLine⟩ =
        true := by
  decide +kernel

/-- The check at the certificate's program (`checkAt`) holds at `answer`, the argument `3`, the
result `42` and the word `42`. -/
theorem answer_checkAt :
    checkAt entryIdentifier [.uint32 3] (.uint32 42) 42
      ⟨LeanCodegen.EndToEnd.Examples.answer.codegen.record, false, false, 0,
        .fragment .straightLine⟩ =
        true := by
  decide +kernel

/-- The target of the certificate of `answer` (the premise of `checkAt_sound`) is the program
input, the identifier and the function of the certifier's input. -/
theorem answer_target :
    Certificate.target?
        ⟨LeanCodegen.EndToEnd.Examples.answer.codegen.record, false, false, 0,
          .fragment .straightLine⟩ =
      some (LeanCodegen.EndToEnd.Examples.answer.codegen.input.program.input,
        LeanCodegen.EndToEnd.Examples.answer.codegen.input.identifier,
        LeanCodegen.EndToEnd.Examples.answer.codegen.input.function) := by
  decide +kernel

/-- The entry program of `answer` at `3` runs to `42` (`checkAt_sound` at `answer_checkAt` and
`answer_target`). -/
theorem answer_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        LeanCodegen.EndToEnd.Examples.answer.codegen.input.program.input entryIdentifier
        (callEntry LeanCodegen.EndToEnd.Examples.answer.codegen.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          LeanCodegen.EndToEnd.Examples.answer.codegen.input.function [.uint32 3]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 42 :=
  checkAt_sound answer_checkAt answer_target

/-- The check at the pipeline input of the certifier (`inputCheck`) holds at `answer`, the
argument `3`, the result `42` and the word `42`. -/
theorem answer_inputCheck :
    inputCheck LeanCodegen.EndToEnd.Examples.answer.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.answer.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.answer.codegen.input.function [.uint32 3] (.uint32 42) 42
      ⟨LeanCodegen.EndToEnd.Examples.answer.codegen.input, .straightLine⟩ = true := by
  decide +kernel

/-- The check holds at `identity` (the `return` fragment), the argument `7` and the word `7`. -/
theorem identity_check :
    check LeanCodegen.EndToEnd.Examples.identity.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.identity.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.identity.codegen.input.function [.uint32 7] (.uint32 7) 7
      ⟨LeanCodegen.EndToEnd.Examples.identity.codegen.record, false, false, 0, .fragment .return⟩ =
        true := by
  decide +kernel

/-- The check at the certificate's program (`checkAt`) holds at `identity`, the argument `7`
and the word `7`. -/
theorem identity_checkAt :
    checkAt entryIdentifier [.uint32 7] (.uint32 7) 7
      ⟨LeanCodegen.EndToEnd.Examples.identity.codegen.record, false, false, 0, .fragment .return⟩ =
        true := by
  decide +kernel

/-- The target of the certificate of `identity` (the premise of `checkAt_sound`) is the program
input, the identifier and the function of the certifier's input. -/
theorem identity_target :
    Certificate.target?
        ⟨LeanCodegen.EndToEnd.Examples.identity.codegen.record, false, false, 0,
          .fragment .return⟩ =
      some (LeanCodegen.EndToEnd.Examples.identity.codegen.input.program.input,
        LeanCodegen.EndToEnd.Examples.identity.codegen.input.identifier,
        LeanCodegen.EndToEnd.Examples.identity.codegen.input.function) := by
  decide +kernel

/-- The check holds at `classify` (the `casesLine` fragment) at `red`, `green`, `5` and `9`,
whose result is `9`. -/
theorem classify_check :
    check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 9] (.uint32 9) 9
      ⟨LeanCodegen.EndToEnd.Examples.classify.codegen.record, false, false, 0,
        .fragment .casesLine⟩ =
        true := by
  decide +kernel

/-- The check at the certificate's program (`checkAt`) holds at `classify` at `red`, `green`,
`5` and `9` and the word `9`. -/
theorem classify_checkAt :
    checkAt entryIdentifier [.uint8 0, .uint8 1, .uint32 5, .uint32 9] (.uint32 9) 9
      ⟨LeanCodegen.EndToEnd.Examples.classify.codegen.record, false, false, 0,
        .fragment .casesLine⟩ =
        true := by
  decide +kernel

/-- The target of the certificate of `classify` (the premise of `checkAt_sound`) is the program
input, the identifier and the function of the certifier's input. -/
theorem classify_target :
    Certificate.target?
        ⟨LeanCodegen.EndToEnd.Examples.classify.codegen.record, false, false, 0,
          .fragment .casesLine⟩ =
      some (LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input,
        LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier,
        LeanCodegen.EndToEnd.Examples.classify.codegen.input.function) := by
  decide +kernel

/-- The check holds at `mask` (the straight-line fragment, a `UInt64` result at the C return
type `long`), the arguments `1` and `5`, the result `0xFF00` and the word `0xFF00`, the low 32
bits of the result (the cast `Word64.toInt` of the entry's `return`). -/
theorem mask_check :
    check LeanCodegen.EndToEnd.Examples.mask.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.mask.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.mask.codegen.input.function [.uint8 1, .uint64 5]
      (.uint64 0xFF00) 0xFF00
      ⟨LeanCodegen.EndToEnd.Examples.mask.codegen.record, false, false, 0,
        .fragment .straightLine⟩ =
        true := by
  decide +kernel

/-- The check holds at `second` (the `return` fragment, a `USize` result at the C return type
`long`), the arguments `1` and `0x100000007`, the same result and the word `7`: the entry's
`return` keeps the low 32 bits of a 64-bit result. -/
theorem second_check :
    check LeanCodegen.EndToEnd.Examples.second.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.second.codegen.input.identifier entryIdentifier
      LeanCodegen.EndToEnd.Examples.second.codegen.input.function [.uint16 1, .usize 0x100000007]
      (.usize 0x100000007) 7
      ⟨LeanCodegen.EndToEnd.Examples.second.codegen.record, false, false, 0, .fragment .return⟩ =
        true := by
  decide +kernel

/-- The entry program of `second` at `1` and `0x100000007` runs to `7`, the low 32 bits of its
result (`check_sound` at `second_check`). -/
theorem second_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        LeanCodegen.EndToEnd.Examples.second.codegen.input.program.input entryIdentifier
        (callEntry LeanCodegen.EndToEnd.Examples.second.codegen.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          LeanCodegen.EndToEnd.Examples.second.codegen.input.function
          [.uint16 1, .usize 0x100000007]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 7 :=
  check_sound second_check

/-- The global-name checks on the identifiers (`Evaluation.globalsCheckWithoutNumbers`, the test of
`inputOf` when not `filtered`) pass on the evaluation of `answer`. -/
theorem answer_globals :
    (evaluate (Config.lp64With false)
        LeanCodegen.EndToEnd.Examples.answer.codegen.record).toOption.map
      (Evaluation.globalsCheckWithoutNumbers (Config.lp64WithFacts false)) = some true := by
  decide +kernel

/-- The global-name checks on the identifiers (`Evaluation.globalsCheckWithoutNumbers`, the test of
`inputOf` when not `filtered`) pass on the evaluation of `identity`. -/
theorem identity_globals :
    (evaluate (Config.lp64With false)
        LeanCodegen.EndToEnd.Examples.identity.codegen.record).toOption.map
      (Evaluation.globalsCheckWithoutNumbers (Config.lp64WithFacts false)) = some true := by
  decide +kernel

/-- The global-name checks on the identifiers (`Evaluation.globalsCheckWithoutNumbers`, the test of
`inputOf` when not `filtered`) pass on the evaluation of `classify`. -/
theorem classify_globals :
    (evaluate (Config.lp64With false)
        LeanCodegen.EndToEnd.Examples.classify.codegen.record).toOption.map
      (Evaluation.globalsCheckWithoutNumbers (Config.lp64WithFacts false)) = some true := by
  decide +kernel

/-- The filtered global-name checks on the identifiers
(`Evaluation.definedGlobalsTestWithoutNumbers`, the test of `inputOf` when `filtered`) pass on the
evaluation of `answer`. -/
theorem answer_definedGlobals :
    (evaluate (Config.lp64With false)
        LeanCodegen.EndToEnd.Examples.answer.codegen.record).toOption.map
      (Evaluation.definedGlobalsTestWithoutNumbers (Config.lp64With false).context
        (Config.lp64WithFacts false).helpers (Config.lp64WithFacts false).header) =
      some true := by
  decide +kernel

end LeanCodegenTest.EndToEnd.EntryCheck

/-! ## The base declarations (frozen copies)

The base `Certificate`, `wordCheck`, `of_wordCheck`, `check` and `check_sound` of
`EntryCheck`, word for word, under `LeanCodegenTest.EntryCheckBase.<full name>`: the base certificate, the input certificate of `EntryCheck.inputCheck`,
and the base check, `EntryCheck.inputCheck` with the integer-only `wordCheck`. The base
`check_sound` is a corollary of `EntryCheck.inputCheck_sound`, through
`newWordCheck_of_baseWordCheck` (the base `wordCheck` implies the cast check of `wordCheck`). -/

namespace LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open _root_.LeanCodegen.EndToEnd

attribute [local instance high] Clight.decEqCType

/-- The base `Certificate`, word for word: the checked pipeline input of the function and the
fragment of its body. -/
structure Certificate where
  /-- The function of a checked pipeline evaluation. -/
  input : Closing.Input
  /-- The closed fragment of its body. -/
  fragment : Fragment

/-- The base `wordCheck`, word for word: whether `function` returns an integer type at which the
Clight value of `result` is the 32-bit integer `word`. -/
def wordCheck (function : Clight.Function) (result : _root_.LeanCodegen.Runtime.Scalar)
    (word : UInt32) : Bool :=
  match function.returnType, scalarValue result with
  | .int _ _ _, .int value => decide (value = word)
  | _, _ => false

/-- The base `of_wordCheck`, word for word. -/
theorem of_wordCheck {function : Clight.Function} {result : _root_.LeanCodegen.Runtime.Scalar}
    {word : UInt32} (checked : wordCheck function result word = true) :
    (∃ size signedness attr, function.returnType = .int size signedness attr) ∧
      scalarValue result = .int word := by
  unfold wordCheck at checked
  split at checked
  next size signedness attr value returnType resultValue =>
    exact ⟨⟨size, signedness, attr, returnType⟩, of_decide_eq_true checked ▸ resultValue⟩
  next => cases checked

end LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck

namespace LeanCodegenTest.EndToEnd.EntryCheck

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.EntryCheck

/-- The base `wordCheck` implies the cast check `EntryCheck.wordCheck`: at an integer return type
the cast to `int` of a 32-bit integer is itself. -/
theorem newWordCheck_of_baseWordCheck {function : Clight.Function}
    {result : LeanCodegen.Runtime.Scalar} {word : UInt32}
    (checked : EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.wordCheck function result word = true) :
    wordCheck function result word = true := by
  obtain ⟨⟨size, signedness, attr, returnType⟩, resultWord⟩ :=
    EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.of_wordCheck checked
  unfold LeanCodegen.EndToEnd.EntryCheck.wordCheck
  rw [returnType, resultWord]
  cases size <;> cases signedness <;> simp [Scalar.cast, classifyCast]

end LeanCodegenTest.EndToEnd.EntryCheck

namespace LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open _root_.LeanCodegen.EndToEnd

attribute [local instance high] Clight.decEqCType

/-- The base `check`, word for word: the certificate passes `Closing.Input.check` at its fragment,
its parameters take `arguments`, its body returns `result` on them, its lowered definitions
define its function, `entry` names no definition of its program, the Clight parameter types are
those of `arguments`, its return type is an integer type at which `result` is `word`, and
`input`, `callee` and `function` are the program input, the identifier and the function of the
certificate. -/
noncomputable def check (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List _root_.LeanCodegen.Runtime.Scalar)
    (result : _root_.LeanCodegen.Runtime.Scalar) (word : UInt32) (certificate : Certificate) :
    Bool :=
  certificate.input.check certificate.fragment &&
    _root_.LeanCodegen.EndToEnd.EntryCheck.typedCheck arguments certificate.input.parameters &&
    _root_.LeanCodegen.EndToEnd.EntryCheck.runCheck certificate.input arguments result &&
    _root_.LeanCodegen.EndToEnd.EntryCheck.memberCheck certificate.input &&
    decide (entry ∉ certificate.input.program.input.definitions.map Prod.fst) &&
    decide (certificate.input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    wordCheck certificate.input.function result word &&
    decide (input = certificate.input.program.input) &&
    decide (callee = certificate.input.identifier) &&
    decide (function = certificate.input.function)

/-- The base `check_sound`, word for word: a corollary of `EntryCheck.inputCheck_sound` (the base
check is `inputCheck` at the same input and fragment, its first conjunct through
`Closing.Input.checkWithoutNumbers_eq` and its `wordCheck` implying the new one by
`newWordCheck_of_baseWordCheck`). -/
theorem check_sound {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List _root_.LeanCodegen.Runtime.Scalar}
    {result : _root_.LeanCodegen.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    (checked : check input callee entry function arguments result word certificate = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  refine _root_.LeanCodegen.EndToEnd.EntryCheck.inputCheck_sound
    (result := result) (certificate := ⟨certificate.input, certificate.fragment⟩) ?_
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fragmentChecked, typed⟩, ran⟩, member⟩, fresh⟩, parameterTypes⟩, wordChecked⟩,
    inputEq⟩, calleeEq⟩, functionEq⟩ := checked
  simp only [_root_.LeanCodegen.EndToEnd.EntryCheck.inputCheck,
    _root_.LeanCodegen.EndToEnd.EntryCheck.inputCheckAt, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨(_root_.LeanCodegen.EndToEnd.Closing.Input.checkWithoutNumbers_eq _ _).trans
    fragmentChecked, typed⟩, ran⟩, member⟩, fresh⟩, parameterTypes⟩,
    EndToEnd.EntryCheck.newWordCheck_of_baseWordCheck wordChecked⟩, inputEq⟩, calleeEq⟩, functionEq⟩

end LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck

/-! ## The base instances (frozen copies)

The base `answerCertificate`, `answer_check`, `answer_runs`, `identity_check` and
`classify_check` of this file, word for word, over the frozen base `Certificate`, `check` and
`check_sound` above: each base instance still holds at the base check. The four theorems are
under `LeanCodegenTest.EntryCheckBase.<full name>`; `answerCertificate` keeps its base name. -/

/-- The base certificate of `answer`, word for word: the checked pipeline input of `answer` and
the straight-line fragment, a certificate of the base `check`. -/
noncomputable def LeanCodegenTest.EndToEnd.EntryCheck.answerCertificate :
    LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.Certificate :=
  ⟨LeanCodegen.EndToEnd.Examples.answer.codegen.input, .straightLine⟩

namespace LeanCodegenTest.EntryCheckBase.LeanCodegenTest.EndToEnd.EntryCheck

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open _root_.LeanCodegenTest.EndToEnd.EntryCheck (answerCertificate entryIdentifier)

/-- The base `answer_check`, word for word: the base check holds at `answer`, the argument `3`,
the result `42` and the word `42`. -/
theorem answer_check :
    _root_.LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.check
      answerCertificate.input.program.input answerCertificate.input.identifier entryIdentifier
      answerCertificate.input.function [.uint32 3] (.uint32 42) 42 answerCertificate = true := by
  decide +kernel

/-- The base `answer_runs`, word for word: the entry program of `answer` at `3` runs to `42`
(the base `check_sound` at the base `answer_check`). -/
theorem answer_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram answerCertificate.input.program.input entryIdentifier
        (callEntry answerCertificate.input.identifier (LP64ClightContext.freshIdentifier 0)
          answerCertificate.input.function [.uint32 3]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        _root_.LeanCodegen.EndToEnd.RunsToFinal program runtime state 42 :=
  _root_.LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.check_sound answer_check

/-- The base `identity_check`, word for word: the base check holds at `identity` (the `return`
fragment), the argument `7` and the word `7`. -/
theorem identity_check :
    _root_.LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.check
      _root_.LeanCodegen.EndToEnd.Examples.identity.codegen.input.program.input
      _root_.LeanCodegen.EndToEnd.Examples.identity.codegen.input.identifier entryIdentifier
      _root_.LeanCodegen.EndToEnd.Examples.identity.codegen.input.function [.uint32 7] (.uint32 7) 7
      ⟨_root_.LeanCodegen.EndToEnd.Examples.identity.codegen.input, .return⟩ = true := by
  decide +kernel

/-- The base `classify_check`, word for word: the base check holds at `classify` (the
`casesLine` fragment) at `red`, `green`, `5` and `9`, whose result is `9`. -/
theorem classify_check :
    _root_.LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.EntryCheck.check
      _root_.LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      _root_.LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier entryIdentifier
      _root_.LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 9] (.uint32 9) 9
      ⟨_root_.LeanCodegen.EndToEnd.Examples.classify.codegen.input, .casesLine⟩ = true := by
  decide +kernel

end LeanCodegenTest.EntryCheckBase.LeanCodegenTest.EndToEnd.EntryCheck
