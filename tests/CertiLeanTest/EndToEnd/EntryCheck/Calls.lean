/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.EntryCheck.CallSteps
import CertiLeanExamples.Examples.Cases
import CertiLeanExamples.ToneOf.Source
import CertiLeanTest.Certify.Calls

/-!
# Instances of `EntryCheck.Calls.check`: a call of `lean.h`, and `switch` bodies

Scope: the functions `addOne` and `nextTwice` of `CertiLeanTest.Certify.Calls`, `classify` of
`CertiLeanExamples.Examples.Cases`, `tone` and `toneOf` of `CertiLeanExamples.ToneOf.Source`,
and one hand-built Clight function (`breakSwitch`).
 `addOne` (`x + 1` at `UInt32`, certified by `certilean` on the `calls` route: its C body
calls `lean_uint32_add`, whose body the lowered file takes from `lean.h`) is a function that
`EntryCheck.check` does not cover (no closed fragment has a call). The certificate is data
(`EntryCheck.Calls.Certificate`): the recording `certified.record` of the function, the flags
`inlineClosure` and `filtered` (both `false`), the index `0` and the fuel `64`. The kernel evaluates
the pipeline on the recording, rechecks its validity and its checks, runs the C body of `addOne` and
the body of `lean_uint32_add` it calls at the argument `3`, and evaluates `Calls.check` to `true` at
the result `4` and the word `4` (`addOne_check`, `decide +kernel`) and to `false` at the result `5`
and the word `5` (`addOne_wrong`); `Calls.check_sound` gives the run of every checked program whose
input is the entry program to `4`, at every runtime interface, from every initial state
(`addOne_runs`). The
entry is `certilean_entry` (the temporary `freshIdentifier 0`).

**`switch`.** The emitter turns a `cases` with three or more alternatives into a
`switch` whose arms return, which `Calls.runStmt` runs (`CallsReturn.switch`):
* `classify` (`Fragment.casesLine`, two enumerations and two words): at its certificate (its
  recording, the flags `false`, the index `0`, the fuel `4096`), `Calls.check` is `true` at `red`,
  `green`, `5`, `7`, the result `7` and the word `7` (`classify_check`, `classify_runs`) and `false`
  at the result `5` (`classify_wrong`);
* `tone` (`casesLine` row; `switch` on its `uint8_t` parameter): at the certificate of the
  recording `ToneOf.recording` of the two-declaration module at the index `0`, the check is
  `true` at `green` (`1`), the result `20` and the word `20` (`tone_check`, `tone_runs`) and
  `false` at the result `10` (`tone_wrong`); `toneOf` (the index `1`), whose body calls `tone`,
  checks `true` at `blue` (`2`) and `30` (`toneOf_check`);
* `nextTwice` (`next (next s)` on the enumeration `Shade`, passed as a `uint8`; certified by the
  line route) calls `next`, whose body is a `switch`: the base check refused
  it, and at the certificate of the fields of `nextTwice.certified.input` and the fuel `4096` the
  pipeline evaluates and its checks pass (`nextTwice_input`) and the check is now `true` at `red`
  (`0`), its result `blue` (`2`) and the word `2` (`nextTwice_check`, `nextTwice_runs`), and
  `false` at the result `green` (`1`) (`nextTwice_wrong`).

The rule still refuses a `switch` whose selected case does not return: `breakSwitch` is
`switch (c) { case 0: break; case 1: return 1; }` on a `uint8_t` parameter `c`; its run gives
`none` at `0` (the selected case reaches `break`, `breakSwitch_break`) and at `2` (no case is
selected and there is no `default`: the run reaches the end of the switch, `breakSwitch_end`),
and `1` at `1` (`breakSwitch_return`). certify's `emitEntries` stages a calls form only when a
fresh consumer elaborates it, so a row whose check is `false` has no entry certificate.

The base (991ebab29) `CallsReturn`, the base check and the base tests `nextTwice_stops` and
`nextTwice_refused` stay as frozen copies (the last section), with `callsReturn_of_base`: every
derivation of the base `CallsReturn` is one of `CallsReturn`.
-/

namespace CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open CertiLean.EndToEnd
open CertiLean.EndToEnd.EntryCheck

/-- The certificate of `addOne`: its recording, no inlined closure, not filtered, the index `0`
and the fuel `64`. -/
noncomputable def addOneCertificate : Calls.Certificate :=
  ⟨⟨CertiLeanTest.Certify.Calls.addOne.certified.record, false, false, 0⟩, 64⟩

/-- The check holds at `addOne`, the argument `3`, the result `4` and the word `4`. -/
theorem addOne_check :
    Calls.check CertiLeanTest.Certify.Calls.addOne.certified.input.program.input
      CertiLeanTest.Certify.Calls.addOne.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLeanTest.Certify.Calls.addOne.certified.input.function [.uint32 3] (.uint32 4) 4
      addOneCertificate = true := by
  decide +kernel

/-- The check fails at `addOne`, the argument `3`, the result `5` and the word `5`: the run of
the C body at `3` returns `4`. -/
theorem addOne_wrong :
    Calls.check CertiLeanTest.Certify.Calls.addOne.certified.input.program.input
      CertiLeanTest.Certify.Calls.addOne.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLeanTest.Certify.Calls.addOne.certified.input.function [.uint32 3] (.uint32 5) 5
      addOneCertificate = false := by
  decide +kernel

/-- The entry program of `addOne` at `3` runs to `4` (`Calls.check_sound` at `addOne_check`). -/
theorem addOne_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        CertiLeanTest.Certify.Calls.addOne.certified.input.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (callEntry CertiLeanTest.Certify.Calls.addOne.certified.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          CertiLeanTest.Certify.Calls.addOne.certified.input.function [.uint32 3]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 4 :=
  Calls.check_sound addOne_check

/-- The certificate of `nextTwice`: the recording, the flags and the index of
`nextTwice.certified.input`, and the fuel `4096`. -/
noncomputable def nextTwiceCertificate : Calls.Certificate :=
  ⟨⟨CertiLeanTest.Certify.Calls.nextTwice.certified.input.recording,
    CertiLeanTest.Certify.Calls.nextTwice.certified.input.inlineClosure,
    CertiLeanTest.Certify.Calls.nextTwice.certified.input.filtered,
    CertiLeanTest.Certify.Calls.nextTwice.certified.input.index⟩, 4096⟩

/-- The pipeline evaluates on the recording of `nextTwiceCertificate` and its checks pass. -/
theorem nextTwice_input : nextTwiceCertificate.input?.isSome = true := by
  decide +kernel

/-- The check holds at `nextTwice`, the argument `0` (`red`), its result `2` (`blue`, the value of
`nextTwice .red`) and the word `2`: the run of the C body calls `next` twice, whose body is a
`switch` whose selected case returns. -/
theorem nextTwice_check :
    Calls.check CertiLeanTest.Certify.Calls.nextTwice.certified.input.program.input
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.function [.uint8 0] (.uint8 2) 2
      nextTwiceCertificate = true := by
  decide +kernel

/-- The check fails at `nextTwice`, the argument `0` and the result `1` (`green`, the value of
`next .red`, not of `nextTwice .red`) with the word `1`. -/
theorem nextTwice_wrong :
    Calls.check CertiLeanTest.Certify.Calls.nextTwice.certified.input.program.input
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.function [.uint8 0] (.uint8 1) 1
      nextTwiceCertificate = false := by
  decide +kernel

/-- The entry program of `nextTwice` at `0` runs to `2` (`Calls.check_sound` at
`nextTwice_check`). -/
theorem nextTwice_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        CertiLeanTest.Certify.Calls.nextTwice.certified.input.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (callEntry CertiLeanTest.Certify.Calls.nextTwice.certified.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          CertiLeanTest.Certify.Calls.nextTwice.certified.input.function [.uint8 0]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 2 :=
  Calls.check_sound nextTwice_check

/-! ## `classify` -/

/-- The certificate of `classify`: its recording, no inlined closure, not filtered, the index `0`
and the fuel `4096`. -/
noncomputable def classifyCertificate : Calls.Certificate :=
  ⟨⟨CertiLean.EndToEnd.Examples.classify.certified.record, false, false, 0⟩, 4096⟩

/-- The check holds at `classify`, the arguments `red`, `green`, `5`, `7` (`classify .red .green 5
7 = 7`), the result `7` and the word `7`. -/
theorem classify_check :
    Calls.check CertiLean.EndToEnd.Examples.classify.certified.input.program.input
      CertiLean.EndToEnd.Examples.classify.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLean.EndToEnd.Examples.classify.certified.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7 classifyCertificate = true := by
  decide +kernel

/-- The check fails at `classify` and the same arguments with the result `5` and the word `5`. -/
theorem classify_wrong :
    Calls.check CertiLean.EndToEnd.Examples.classify.certified.input.program.input
      CertiLean.EndToEnd.Examples.classify.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLean.EndToEnd.Examples.classify.certified.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 5) 5 classifyCertificate = false := by
  decide +kernel

/-- The entry program of `classify` at `red`, `green`, `5`, `7` runs to `7` (`Calls.check_sound`
at `classify_check`). -/
theorem classify_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        CertiLean.EndToEnd.Examples.classify.certified.input.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (callEntry CertiLean.EndToEnd.Examples.classify.certified.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          CertiLean.EndToEnd.Examples.classify.certified.input.function
          [.uint8 0, .uint8 1, .uint32 5, .uint32 7]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 7 :=
  Calls.check_sound classify_check

/-! ## `tone` and `toneOf` -/

/-- The certificate of `tone`: the recording of `CertiLeanExamples.ToneOf.Source` (the
declarations `tone` and `toneOf`), no inlined closure, not filtered, the index `0` and the fuel
`4096`. -/
noncomputable def toneCertificate : Calls.Certificate :=
  ⟨⟨CertiLean.EndToEnd.ToneOf.recording, false, false, 0⟩, 4096⟩

/-- The certificate of `toneOf`: the same recording at the index `1`. -/
noncomputable def toneOfCertificate : Calls.Certificate :=
  ⟨⟨CertiLean.EndToEnd.ToneOf.recording, false, false, 1⟩, 4096⟩

/-- The pipeline evaluates on the recording of `toneCertificate` and its checks pass. -/
theorem tone_input : toneCertificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline evaluates on the recording of `toneOfCertificate` and its checks pass. -/
theorem toneOf_input : toneOfCertificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline input of `toneCertificate`. -/
noncomputable def toneInput : CertiLean.EndToEnd.Closing.Input :=
  toneCertificate.input?.get tone_input

/-- The pipeline input of `toneOfCertificate`. -/
noncomputable def toneOfInput : CertiLean.EndToEnd.Closing.Input :=
  toneOfCertificate.input?.get toneOf_input

/-- The check holds at `tone`, the argument `1` (`green`), the result `20` and the word `20`. -/
theorem tone_check :
    Calls.check toneInput.program.input toneInput.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry") toneInput.function [.uint8 1]
      (.uint32 20) 20 toneCertificate = true := by
  decide +kernel

/-- The check fails at `tone`, the argument `1`, the result `10` and the word `10`. -/
theorem tone_wrong :
    Calls.check toneInput.program.input toneInput.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry") toneInput.function [.uint8 1]
      (.uint32 10) 10 toneCertificate = false := by
  decide +kernel

/-- The entry program of `tone` at `1` runs to `20` (`Calls.check_sound` at `tone_check`). -/
theorem tone_runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram toneInput.program.input
        (LP64ClightContext.sourceIdentifier "certilean_entry")
        (callEntry toneInput.identifier (LP64ClightContext.freshIdentifier 0) toneInput.function
          [.uint8 1]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 20 :=
  Calls.check_sound tone_check

/-- The check holds at `toneOf`, whose body calls `tone`, the argument `2` (`blue`), the result
`30` and the word `30`. -/
theorem toneOf_check :
    Calls.check toneOfInput.program.input toneOfInput.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry") toneOfInput.function [.uint8 2]
      (.uint32 30) 30 toneOfCertificate = true := by
  decide +kernel

/-! ## A `switch` that the rule refuses -/

/-- `uint32_t breakSwitch(uint8_t c) { switch (c) { case 0: break; case 1: return 1; } }`. -/
def breakSwitch : Clight.Function where
  returnType := .int .i32 .unsigned {}
  callingConvention := {}
  parameters := [(LP64ClightContext.sourceIdentifier "c", .int .i8 .unsigned {})]
  variables := []
  temporaries := []
  body := .switch (.variable (LP64ClightContext.sourceIdentifier "c") (.int .i8 .unsigned {}))
    (.cons (some 0) .break
      (.cons (some 1) (.return (some (.constInt 1 (.int .i32 .unsigned {})))) .nil))

/-- At `0` the selected case reaches `break`: the run gives `none`. -/
theorem breakSwitch_break :
    Calls.callRun (fun _ => none) CompositeEnvironment.empty 64 breakSwitch
      [scalarValue (.uint8 0)] = none := by
  decide +kernel

/-- At `2` no case is selected and there is no `default`: the run reaches the end of the switch
and gives `none`. -/
theorem breakSwitch_end :
    Calls.callRun (fun _ => none) CompositeEnvironment.empty 64 breakSwitch
      [scalarValue (.uint8 2)] = none := by
  decide +kernel

/-- At `1` the selected case returns `1`. -/
theorem breakSwitch_return :
    Calls.callRun (fun _ => none) CompositeEnvironment.empty 64 breakSwitch
      [scalarValue (.uint8 1)] = some (scalarValue (.uint32 1)) := by
  decide +kernel

end CertiLeanTest.EndToEnd.EntryCheck.Calls

/-! ## The base declarations (frozen copies)

The base (991ebab29) `CallsReturn` of `Runtime.Header.Inline`, `runStmt`, `callRun`, `inputCheckAt`
and `check` of `EntryCheck.Calls`, and the tests `nextTwice_stops` and `nextTwice_refused`, word for
word (the names they cite outside their namespace are written in full), under
`CertiLeanTest.CallsBase.<full name>` (the statement dump's FROZEN NAMING rule 1). The current
declarations add the constructor `CallsReturn.switch` and the `switch` arm of `runStmt`: every derivation of
the base `CallsReturn` is one of `CallsReturn` (`callsReturn_of_base`), and the base check still
refuses `nextTwice` (`CallsBase` copies of `nextTwice_stops` and `nextTwice_refused`), which the
check now accepts (`nextTwice_check`). -/

/-! The base (991ebab29) evaluators of `Runtime.Header.Inline` that the base `CallsReturn` reads,
generated from the base source and the declaration ranges of the statement dump of 71b3dbae2 (the
gate's base): `evalExpr?` (CertiLean/Runtime/Header/Inline/Eval.lean lines 45-64), `execStmt?`
(CertiLean/Runtime/Header/Inline/Eval.lean lines 72-100) and `evalArgs?`
(CertiLean/Runtime/Header/Inline/CallSite.lean lines 46-57), each `git show 991ebab29:<file>` at
those lines, with the opens and the `variable` of their modules. The `sizeof`
and `_Alignof` cases of `evalExpr?` are new since the base; `evalExpr?_of_base`, `execStmt?_of_base` and
`evalArgs?_of_base` (below) carry every value of these copies to the current functions. -/

namespace CertiLeanTest.CallsBase.CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open _root_.CertiLean.Runtime.Header.Inline (Outcome)

section

variable (model : Model)

/-- The value of a Clight expression built from constants, variables, temporaries, unary and
binary operations and casts: a variable `x` of type `t` reads `var x t`, a temporary reads
`temps`, and the operations are those of `model` at `memory`. Every other form is `none`. -/
def evalExpr? (var : Clight.Ident → Clight.CType → Option model.Value)
    (temps : TempEnvironment model) (memory : model.Memory) : Clight.Expr → Option model.Value
  | .constInt bits _ => some (model.intValue bits)
  | .constFloat bits _ => some (model.floatValue bits)
  | .constSingle bits _ => some (model.singleValue bits)
  | .constLong bits _ => some (model.longValue bits)
  | .variable x type => var x type
  | .tempVariable x _ => temps x
  | .unary operation value _ =>
    (evalExpr? var temps memory value).bind fun v => model.unary operation v value.typeOf memory
  | .binary operation left right _ =>
    match evalExpr? var temps memory left, evalExpr? var temps memory right with
    | some a, some b => model.binary operation a left.typeOf b right.typeOf memory
    | _, _ => none
  | .cast value type =>
    (evalExpr? var temps memory value).bind fun v => model.cast v value.typeOf type memory
  | .dereference .. | .addressOf .. | .field .. | .sizeOf .. | .alignOf .. => none

/-- The outcome of a statement built from `skip`, `setTemp`, `sequence`, `ifThenElse` and
`return` of an expression, from the temporaries `temps`, with the variables read through `var`
and the memory `memory` unchanged: a returned value is cast to `returnType`, as the `return`
step does. Every other form is `none`. -/
def execStmt? (var : Clight.Ident → Clight.CType → Option model.Value)
    (returnType : Clight.CType) (memory : model.Memory) :
    Clight.Statement → TempEnvironment model → Option (Outcome model)
  | .skip, temps => some (.normal temps)
  | .setTemp x value, temps =>
    (evalExpr? model var temps memory value).map fun v => .normal (temps.set x v)
  | .sequence first second, temps =>
    match execStmt? var returnType memory first temps with
    | some (.normal temps') => execStmt? var returnType memory second temps'
    | some (.returned v) => some (.returned v)
    | none => none
  | .ifThenElse condition thenBranch elseBranch, temps =>
    match evalExpr? model var temps memory condition with
    | some v =>
      match model.boolValue v condition.typeOf memory with
      | some true => execStmt? var returnType memory thenBranch temps
      | some false => execStmt? var returnType memory elseBranch temps
      | none => none
    | none => none
  | .return (some value), temps =>
    (evalExpr? model var temps memory value).bind fun v =>
      (model.cast v value.typeOf returnType memory).map .returned
  | .assign .., _ | .call .., _ | .builtin .., _ | .loop .., _ | .break, _ | .continue, _
  | .return none, _ | .switch .., _ | .label .., _ | .goto .., _ => none
termination_by structural statement => statement

/-- The values of the arguments `args` of a call, each cast to its formal type in `types` with the
operations of `model` at `memory`, as the call step does (`EvalExprList`); `none` when an argument
is outside `evalExpr?`, a cast fails or the lists have different lengths. -/
def evalArgs? (var : Clight.Ident → Clight.CType → Option model.Value)
    (temps : TempEnvironment model) (memory : model.Memory) :
    List Clight.Expr → List Clight.CType → Option (List model.Value)
  | [], [] => some []
  | e :: es, t :: ts =>
    (evalExpr? model var temps memory e).bind fun v =>
      (model.cast v e.typeOf t memory).bind fun c =>
        (evalArgs? var temps memory es ts).map (c :: ·)
  | [], _ :: _ | _ :: _, [] => none

end

end CertiLeanTest.CallsBase.CertiLean.Runtime.Header.Inline

namespace CertiLeanTest.CallsBase.CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open _root_.CertiLean.Runtime.Header.Inline

/-- The base `CallsReturn`, word for word: the constructors `tail`, `setTemp`, `call`, `next`,
`sequence`, `label`, `assign` and `ifThenElse`, with no `switch`. -/
inductive CallsReturn (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        (clightModel program runtime).Value → Prop where
  | tail {var statement pending temps w}
      (h : ∀ memory, execStmt? (clightModel program runtime) var function.returnType memory
        statement temps = some (.returned w)) :
      CallsReturn program runtime function var statement pending temps w
  | setTemp {var x value pending temps u w}
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set x u) w) :
      CallsReturn program runtime function var (.setTemp x value) pending temps w
  | call {var result identifier callee args pending temps vs v w}
      (target : CallTarget program function identifier callee)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (hcallee : Computes program runtime callee vs v)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set result v) w) :
      CallsReturn program runtime function var
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending temps w
  | next {var statement pending temps w}
      (hrest : CallsReturn program runtime function var statement pending temps w) :
      CallsReturn program runtime function var .skip (statement :: pending) temps w
  | sequence {var first second pending temps w}
      (hrest : CallsReturn program runtime function var first (second :: pending) temps w) :
      CallsReturn program runtime function var (.sequence first second) pending temps w
  | label {var name body pending temps w}
      (hbody : CallsReturn program runtime function var body pending temps w) :
      CallsReturn program runtime function var (.label name body) pending temps w
  | assign {var x t value pending temps u v w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
      (hrest : CallsReturn program runtime function (setVariable var x t v) .skip pending temps w) :
      CallsReturn program runtime function var (.assign (.variable x t) value) pending temps w
  | ifThenElse {var condition thenBranch elseBranch pending temps u decision w}
      (hcondition : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory condition = some u)
      (hbool : ∀ memory,
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
      (hbranch : CallsReturn program runtime function var
        (if decision then thenBranch else elseBranch) pending temps w) :
      CallsReturn program runtime function var (.ifThenElse condition thenBranch elseBranch)
        pending temps w

end CertiLeanTest.CallsBase.CertiLean.Runtime.Header.Inline

namespace CertiLeanTest.CallsBase.CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open _root_.CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open _root_.CertiLean.EndToEnd (scalarValue)
open _root_.CertiLean.EndToEnd.EntryCheck (memberCheck wordCheck)
open _root_.CertiLean.EndToEnd.EntryCheck.Calls

attribute [local instance high] Clight.decEqCType

/-- The base `runStmt`, word for word: no `switch` arm. -/
def runStmt (lookup : Clight.Ident → Option Clight.Function) (composites : CompositeEnvironment) :
    Nat → Clight.Function → (Clight.Ident → Clight.CType → Option Value) →
      List (Clight.Ident × Value) → Clight.Statement → List Clight.Statement → Option Value
  | 0, _, _, _, _, _ => none
  | fuel + 1, function, var, known, statement, pending =>
    match statement, pending with
    | .skip, next :: rest => runStmt lookup composites fuel function var known next rest
    | .setTemp x value, _ =>
      (evalAt composites var known value).bind fun u =>
        runStmt lookup composites fuel function var ((x, u) :: known) .skip pending
    | .call (some result) (.variable identifier type) args, _ =>
      match lookup identifier with
      | some callee =>
        if type = ClightSemantics.functionType callee ∧
            identifier ∉ (function.parameters ++ function.variables).map Prod.fst then
          (evalArgsAt composites var known args (callee.parameters.map Prod.snd)).bind
            fun values =>
              if entered composites callee values then
                (runStmt lookup composites fuel callee (parameterValue? callee.parameters values)
                    [] callee.body []).bind fun v =>
                  runStmt lookup composites fuel function var ((result, v) :: known) .skip pending
              else none
        else none
      | none => none
    | .sequence first second, _ =>
      runStmt lookup composites fuel function var known first (second :: pending)
    | .label _ body, _ => runStmt lookup composites fuel function var known body pending
    | .assign (.variable x t) value, _ =>
      if (x, t) ∈ function.parameters ++ function.variables ∧ scalarTypeBEq t t = true then
        (evalAt composites var known value).bind fun u =>
          (Scalar.cast (Scalar.noValidPointer composites) u value.typeOf t ()).bind fun v =>
            runStmt lookup composites fuel function (setVariable var x t v) known .skip pending
      else none
    | .ifThenElse condition thenBranch elseBranch, _ =>
      (evalAt composites var known condition).bind fun u =>
        (Scalar.boolValue (Scalar.noValidPointer composites) u condition.typeOf ()).bind
          fun decision =>
            runStmt lookup composites fuel function var known
              (if decision then thenBranch else elseBranch) pending
    | .return (some value), _ =>
      (evalAt composites var known value).bind fun u =>
        Scalar.cast (Scalar.noValidPointer composites) u value.typeOf function.returnType ()
    | _, _ => none

/-- The base `callRun`, word for word, over the base `runStmt`. -/
def callRun (lookup : Clight.Ident → Option Clight.Function) (composites : CompositeEnvironment)
    (fuel : Nat) (function : Clight.Function) (arguments : List Value) : Option Value :=
  if entered composites function arguments then
    runStmt lookup composites fuel function (parameterValue? function.parameters arguments) []
      function.body []
  else none

/-- The base `inputCheckAt`, word for word, over the base `callRun`. -/
noncomputable def inputCheckAt (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (fuel : Nat)
    (input : _root_.CertiLean.EndToEnd.Closing.Input) : Bool :=
  memberCheck input &&
    decide (entry ∉ input.program.input.definitions.map Prod.fst) &&
    decide (input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    decide (callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites fuel input.function (arguments.map scalarValue) =
        some (scalarValue result)) &&
    wordCheck input.function result word

/-- The base `check`, word for word, over the base `inputCheckAt`. -/
noncomputable def check (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : Certificate) : Bool :=
  match certificate.input? with
  | some closingInput =>
      inputCheckAt entry arguments result word certificate.fuel closingInput &&
        decide (input = closingInput.program.input) &&
        decide (callee = closingInput.identifier) &&
        decide (function = closingInput.function)
  | none => false

end CertiLeanTest.CallsBase.CertiLean.EndToEnd.EntryCheck.Calls

namespace CertiLeanTest.CallsBase.CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open _root_.CertiLean.EndToEnd

/-- The base `nextTwice_stops`, word for word, over the base `callRun`: the base run of the C body
of `nextTwice` at `red` (`0`) gives `none`, since `next`'s body is a `switch`. -/
theorem nextTwice_stops :
    CallsBase.CertiLean.EndToEnd.EntryCheck.Calls.callRun
      (_root_.CertiLean.EndToEnd.EntryCheck.Calls.loweredFunction
        CertiLeanTest.Certify.Calls.nextTwice.certified.input.evaluation.lowered.definitions)
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.program.composites 4096
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.function [scalarValue (.uint8 0)] =
      none := by
  decide +kernel

/-- The base `nextTwice_refused`, word for word, over the base `check`: the base check fails at
`nextTwice`, the argument `0`, the result `2` and the word `2`. -/
theorem nextTwice_refused :
    CallsBase.CertiLean.EndToEnd.EntryCheck.Calls.check
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.program.input
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.identifier
      (LP64ClightContext.sourceIdentifier "certilean_entry")
      CertiLeanTest.Certify.Calls.nextTwice.certified.input.function [.uint8 0] (.uint8 2) 2
      _root_.CertiLeanTest.EndToEnd.EntryCheck.Calls.nextTwiceCertificate = false := by
  decide +kernel

end CertiLeanTest.CallsBase.CertiLeanTest.EndToEnd.EntryCheck.Calls

namespace CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline

/-- A value of the base `evalExpr?` (where `sizeof` and `_Alignof` are `none`) is the value of
`evalExpr?`. -/
theorem evalExpr?_of_base {model : ClightSemantics.Model}
    {var : Clight.Ident → Clight.CType → Option model.Value} {temps : TempEnvironment model}
    {memory : model.Memory} (e : Clight.Expr) :
    ∀ {v : model.Value},
      CallsBase.CertiLean.Runtime.Header.Inline.evalExpr? model var temps memory e = some v →
        evalExpr? model var temps memory e = some v := by
  induction e with
  | unary operation value _ ih =>
    intro v h
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.evalExpr?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    simp only [evalExpr?, ih ha, Option.bind_some, h]
  | binary operation left right _ ihl ihr =>
    intro v h
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.evalExpr?] at h
    cases hl : CallsBase.CertiLean.Runtime.Header.Inline.evalExpr? model var temps memory left <;>
      cases hr : CallsBase.CertiLean.Runtime.Header.Inline.evalExpr? model var temps memory
        right <;>
      simp [hl, hr] at h
    simp only [evalExpr?, ihl hl, ihr hr, h]
  | cast value _ ih =>
    intro v h
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.evalExpr?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    simp only [evalExpr?, ih ha, Option.bind_some, h]
  | _ =>
    intro v
    simp [CallsBase.CertiLean.Runtime.Header.Inline.evalExpr?, evalExpr?]

/-- An outcome of the base `execStmt?` (over the base `evalExpr?`) is the outcome of
`execStmt?`. -/
theorem execStmt?_of_base {model : ClightSemantics.Model}
    {var : Clight.Ident → Clight.CType → Option model.Value} {returnType : Clight.CType}
    {memory : model.Memory} :
    ∀ (s : Clight.Statement) (temps : TempEnvironment model) (o : Outcome model),
      CallsBase.CertiLean.Runtime.Header.Inline.execStmt? model var returnType memory s temps =
          some o →
        execStmt? model var returnType memory s temps = some o
  | .skip, temps, o, h => by
    simpa [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?, execStmt?] using h
  | .setTemp x value, temps, o, h => by
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp only [execStmt?, evalExpr?_of_base value ha, Option.map_some]
  | .sequence first second, temps, o, h => by
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?] at h
    simp only [execStmt?]
    cases h1 : CallsBase.CertiLean.Runtime.Header.Inline.execStmt? model var returnType memory
        first temps with
    | none => simp [h1] at h
    | some o1 =>
      rw [execStmt?_of_base first temps o1 h1]
      cases o1 with
      | normal t => simp only [h1] at h; exact execStmt?_of_base second t o h
      | returned w => simpa [h1] using h
  | .ifThenElse condition thenBranch elseBranch, temps, o, h => by
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?] at h
    simp only [execStmt?]
    cases hc : CallsBase.CertiLean.Runtime.Header.Inline.evalExpr? model var temps memory
        condition with
    | none => simp [hc] at h
    | some u =>
      rw [evalExpr?_of_base condition hc]
      simp only [hc] at h
      cases hb : model.boolValue u condition.typeOf memory with
      | none => simp [hb] at h
      | some d =>
        simp only [hb] at h ⊢
        cases d
        · exact execStmt?_of_base elseBranch temps o h
        · exact execStmt?_of_base thenBranch temps o h
  | .return (some value), temps, o, h => by
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    simp only [execStmt?, evalExpr?_of_base value ha, Option.bind_some, h]
  | .assign .., _, _, h | .call .., _, _, h | .builtin .., _, _, h | .loop .., _, _, h
  | .break, _, _, h | .continue, _, _, h | .return none, _, _, h | .switch .., _, _, h
  | .label .., _, _, h | .goto .., _, _, h => by
    simp [CallsBase.CertiLean.Runtime.Header.Inline.execStmt?] at h

/-- The argument values of the base `evalArgs?` (over the base `evalExpr?`) are those of
`evalArgs?`. -/
theorem evalArgs?_of_base {model : ClightSemantics.Model}
    {var : Clight.Ident → Clight.CType → Option model.Value} {temps : TempEnvironment model}
    {memory : model.Memory} :
    ∀ (args : List Clight.Expr) (types : List Clight.CType) (vs : List model.Value),
      CallsBase.CertiLean.Runtime.Header.Inline.evalArgs? model var temps memory args types =
          some vs →
        evalArgs? model var temps memory args types = some vs
  | [], [], vs, h => by
    simpa [CallsBase.CertiLean.Runtime.Header.Inline.evalArgs?, evalArgs?] using h
  | e :: es, t :: ts, vs, h => by
    simp only [CallsBase.CertiLean.Runtime.Header.Inline.evalArgs?, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨a, ha, c, hc, cs, hcs, rfl⟩ := h
    simp only [evalArgs?, evalExpr?_of_base e ha, Option.bind_some, hc,
      evalArgs?_of_base es ts cs hcs, Option.map_some]
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    simp [CallsBase.CertiLean.Runtime.Header.Inline.evalArgs?] at h

/-- Every derivation of the base `CallsReturn` (no `switch`, over the base evaluators) is a
derivation of `CallsReturn`, at the same arguments: the switch rule and the `sizeof` and
`_Alignof` values of `evalExpr?` only add derivations. -/
theorem callsReturn_of_base {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value}
    (h : CallsBase.CertiLean.Runtime.Header.Inline.CallsReturn program runtime function var
      statement pending temps w) :
    CallsReturn program runtime function var statement pending temps w := by
  induction h with
  | tail h => exact .tail fun memory => execStmt?_of_base _ _ _ (h memory)
  | setTemp hvalue _ ih => exact .setTemp (fun memory => evalExpr?_of_base _ (hvalue memory)) ih
  | call target hargs hcallee _ ih =>
    exact .call target (fun memory => evalArgs?_of_base _ _ _ (hargs memory)) hcallee ih
  | next _ ih => exact .next ih
  | sequence _ ih => exact .sequence ih
  | label _ ih => exact .label ih
  | assign hlocal byValue hvalue hcast _ ih =>
    exact .assign hlocal byValue (fun memory => evalExpr?_of_base _ (hvalue memory)) hcast ih
  | ifThenElse hcondition hbool _ ih =>
    exact .ifThenElse (fun memory => evalExpr?_of_base _ (hcondition memory)) hbool ih

end CertiLeanTest.EndToEnd.EntryCheck.Calls

namespace CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open CertiLean.EndToEnd
open CertiLean.EndToEnd.EntryCheck

/-! ## Bodies with calls: the closure check

**One value at a body with calls.** `Calls.closedCheck` computes the internal
functions that a call of the function reaches (`Calls.callClosure`) and checks that they are
closed under calls, with no external function; then a value that `callRun` gives is the value
that the call returns (`Calls.eq_of_callRun_of_closedCheck`). It holds at three bodies with calls:
`addOne`, whose body calls `lean_uint32_add` of `lean.h` (the closure has the two functions,
`addOne_callClosure`), `nextTwice`, which calls `next`, and `toneOf`, which calls `tone`. -/

/-- The pipeline evaluates on the recording of `addOneCertificate` and its checks pass. -/
theorem addOne_input : addOneCertificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline input of `addOneCertificate`. -/
noncomputable def addOneInput : CertiLean.EndToEnd.Closing.Input :=
  addOneCertificate.input?.get addOne_input

/-- The body of `addOne` has a call. -/
theorem addOne_callFree : addOneInput.function.body.callFree = false := by
  decide +kernel

/-- The closure of `addOne` has two functions: `addOne` and `lean_uint32_add`. -/
theorem addOne_callClosure :
    (Calls.callClosure addOneInput.program addOneInput.identifier).length = 2 := by
  decide +kernel

/-- The closure check holds at `addOne`. -/
theorem addOne_closedCheck : Calls.closedCheck addOneInput = true := by
  decide +kernel

/-- The pipeline input of `nextTwiceCertificate`. -/
noncomputable def nextTwiceInput : CertiLean.EndToEnd.Closing.Input :=
  nextTwiceCertificate.input?.get nextTwice_input

/-- The closure check holds at `nextTwice`, which calls `next`. -/
theorem nextTwice_closedCheck : Calls.closedCheck nextTwiceInput = true := by
  decide +kernel

/-- The closure check holds at `toneOf`, which calls `tone`. -/
theorem toneOf_closedCheck : Calls.closedCheck toneOfInput = true := by
  decide +kernel

end CertiLeanTest.EndToEnd.EntryCheck.Calls

namespace CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLeanTest.Certify.Calls

/-! ## The frozen `nextTwice` tests and the current header tables

The frozen `nextTwice_stops` and `nextTwice_refused` (the `CallsBase` section) were recorded at
71b3dbae2. Six declarations that their statements reach changed since. Four equal their 71b3dbae2
text at every argument: `ToClight.headerBodies` (`ToClight.headerBodies_eq`),
`GeneratedMain.InlineRuntimeHeaderClight.externalSpecs` (`externalSpecs_eq_filter`),
`RuntimeHeaderClight.closureApplySmallSpecs` (`closureApplySmallSpecs_eq_map`), and the
decidable equality of Clight functions, which a `decide` does not read (`decide_function_eq`).
`ToClight.natCompareBodies` equals its text at every unit that does not select `lean_nat_abs`
(`ToClight.natCompareBodies_eq`, `ToClight.selectionDeclarationNames_of_natAbsSelected_eq_false`),
such as the unit of `nextTwice`'s input (`nextTwice_natAbsSelected`). The sixth,
`UIntHeaderClight.definitions` (four more rows), is read only by `headerBodies`, which
at the unit of `nextTwice`'s input is empty over every table (`nextTwice_headerBodies_any`): that
unit defines every function it declares (`nextTwice_declared_defined`). So at `nextTwice`'s input
the two frozen tests read what the current definitions give. -/

/-- Every function that the unit of `nextTwice`'s input declares, the unit defines (the functions
`next` and `nextTwice`). -/
theorem nextTwice_declared_defined :
    (ToClight.functionDeclarationNames nextTwice.certified.input.evaluation.unit.items).all
      (ToClight.functionDefinitionNames
        nextTwice.certified.input.evaluation.unit.items).contains = true := by
  decide +kernel

/-- The entries of a table whose symbols `items` declares, does not define and
`ToClight.headerFunctionNames` does not list (the filter of `ToClight.headerBodies`, and of
`ToClight.natCompareBodies` at a unit that does not select `lean_nat_abs`:
`ToClight.headerBodies_eq`, `ToClight.natCompareBodies_eq`) are none,
over every table, when `items` defines every function it declares. -/
theorem filter_declared_eq_nil {α : Type} (table : List α) (symbol : α → String)
    {items : List Surface.ExternalItem}
    (defined : (ToClight.functionDeclarationNames items).all
      (ToClight.functionDefinitionNames items).contains = true) :
    table.filter (fun entry => (ToClight.functionDeclarationNames items).contains (symbol entry) &&
      !(ToClight.functionDefinitionNames items ++ ToClight.headerFunctionNames).contains
        (symbol entry)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro entry _ selected
  rw [Bool.and_eq_true, Bool.not_eq_true'] at selected
  rw [List.all_eq_true] at defined
  have member := defined _ (List.contains_iff_mem.mp selected.1)
  rw [List.contains_iff_mem] at member
  have : (ToClight.functionDefinitionNames items ++ ToClight.headerFunctionNames).contains
      (symbol entry) = true := List.contains_iff_mem.mpr (List.mem_append_left _ member)
  rw [this] at selected
  exact Bool.noConfusion selected.2

/-- `ToClight.headerBodies` at the unit of `nextTwice`'s input is empty. -/
theorem nextTwice_headerBodies :
    ToClight.headerBodies nextTwice.certified.input.evaluation.unit.items = [] := by
  rw [ToClight.headerBodies_eq]
  exact filter_declared_eq_nil _ _ nextTwice_declared_defined

/-- The filter of `ToClight.headerBodies` at the unit of `nextTwice`'s input is empty over every
table: over `UIntHeaderClight.definitions` at 71b3dbae2 and now (`nextTwice_headerBodies`). -/
theorem nextTwice_headerBodies_any (table : List UIntHeaderClight.Definition) :
    table.filter (fun definition =>
      (ToClight.functionDeclarationNames nextTwice.certified.input.evaluation.unit.items).contains
          definition.symbol &&
        !(ToClight.functionDefinitionNames nextTwice.certified.input.evaluation.unit.items ++
          ToClight.headerFunctionNames).contains definition.symbol) = [] :=
  filter_declared_eq_nil _ _ nextTwice_declared_defined

/-- The unit of `nextTwice`'s input does not select `lean_nat_abs` (it does not declare it). -/
theorem nextTwice_natAbsSelected :
    ToClight.natAbsSelected nextTwice.certified.input.evaluation.unit.items = false := by
  decide +kernel

/-- `ToClight.natCompareBodies` at the unit of `nextTwice`'s input is empty. -/
theorem nextTwice_natCompareBodies :
    ToClight.natCompareBodies nextTwice.certified.input.evaluation.unit.items = [] := by
  rw [ToClight.natCompareBodies_eq,
    ToClight.selectionDeclarationNames_of_natAbsSelected_eq_false nextTwice_natAbsSelected]
  exact filter_declared_eq_nil _ _ nextTwice_declared_defined

/-- A `decide (a = b)` at two Clight functions has the same value at every decidable-equality
instance: at the instance of 71b3dbae2, which compared the names of external functions by
`String.decEq`, and at the current one, which compares them by `EmitC.Utf8.decEq`. -/
theorem decide_function_eq (instance' : DecidableEq Clight.Function) (a b : Clight.Function) :
    @decide (a = b) (instance' a b) = decide (a = b) :=
  congrArg (@decide (a = b)) (Subsingleton.elim _ _)

end CertiLeanTest.EndToEnd.EntryCheck.Calls

namespace CertiLeanTest.EndToEnd.EntryCheck.Calls

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open CertiLean.EndToEnd
open CertiLean.EndToEnd.EntryCheck

/-! ## Progress at bodies with internal calls

`Calls.progressCheckCalls` holds at `addOne`, whose body calls the header function
`lean_uint32_add`, and at `nextTwice`, whose body calls `next` twice, at every shade: the bodies
of their closures pass `Calls.flowCheckCalls`. At `nextTwice`, `Calls.callRun_of_returnsAt_calls`
gives a value of `callRun` at some fuel from the total correctness run `Certify.Calls.nextTwice_returnsAtCalls`
(`nextTwice_callRun`), with no run of `callRun` evaluated. -/

/-- The progress check with calls holds at `addOne` and the argument `3`: the closure has `addOne`
and the header function `lean_uint32_add`. -/
theorem addOne_progressCheckCalls :
    Calls.progressCheckCalls addOneInput [.uint32 3] = true := by
  decide +kernel

/-- The progress check with calls holds at `nextTwice` and every shade: its body calls `next`
twice, and the body of `next` is a `switch` whose cases return. -/
theorem nextTwice_progressCheckCalls (s : CertiLeanTest.Certify.Calls.Shade) :
    Calls.progressCheckCalls nextTwiceInput [.uint8 s.ctorIdx.toUInt8] = true := by
  cases s <;> decide +kernel

/-- The program input of `nextTwiceInput` is that of the total correctness program of `nextTwice`. -/
theorem nextTwice_programInput :
    nextTwiceInput.program.input =
      CertiLeanTest.Certify.Calls.nextTwice.certified.program.input := by
  decide +kernel

/-- The function of `nextTwiceInput` is the total correctness function of `nextTwice`. -/
theorem nextTwice_function :
    nextTwiceInput.function = CertiLeanTest.Certify.Calls.nextTwice.certified.function := by
  decide +kernel

/-- **Progress at a body with internal calls.** At every runtime interface and at every shade `s`,
`callRun` gives a value at some fuel at `nextTwice` on `s`, whose body calls `next` twice:
`Calls.callRun_of_returnsAt_calls` at `nextTwice_closedCheck`, `nextTwice_progressCheckCalls` and
the total correctness run `Certify.Calls.nextTwice_returnsAtCalls` (`ReturnsAt.of_atCalls`). -/
theorem nextTwice_callRun (runtime : Concrete.Runtime.Interface)
    (s : CertiLeanTest.Certify.Calls.Shade) :
    ∃ n w, Calls.callRun (Calls.loweredFunction nextTwiceInput.evaluation.lowered.definitions)
      nextTwiceInput.program.composites n nextTwiceInput.function
        ([CertiLean.Runtime.Scalar.uint8 s.ctorIdx.toUInt8].map scalarValue) = some w := by
  have returns := CertiLeanTest.Certify.Calls.nextTwice_returnsAtCalls runtime s
  rw [← CheckedProgram.eq_of_input nextTwice_programInput, ← nextTwice_function] at returns
  exact Calls.callRun_of_returnsAt_calls nextTwice_closedCheck (nextTwice_progressCheckCalls s)
    (ReturnsAt.of_atCalls returns)

end CertiLeanTest.EndToEnd.EntryCheck.Calls
