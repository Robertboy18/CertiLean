/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm.Entry
import CertiLeanFloat.Cross

/-!
# A complete Clight entry for a scalar function

A single function and an integer-returning main need no globals or composite types.
The program declares CompCert's runtime helpers besides, which instruction selection
looks up in every program: without them no compilation succeeds.
The program construction discharges membership, freshness, initial-state and
translation checks for arbitrary arguments. The remaining backend condition is
successful compilation of that translation. `CertiLeanFloatAsm.Compiled` has a
program that meets it.
-/

namespace CertiLean.IEEE

open CompCert.V318 CompCert.V318.Concrete EndToEnd Source.Claim
open CertiLean.EmitC.EntryPointClight
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

namespace Standalone

/-- A checked program containing just the function being certified. -/
def program (fn : Clight.Function) : CheckedProgram :=
  ⟨{ compositeTypes := [], definitions := [(.one, .function (.internal fn))],
     publicNames := [], main := .one }, _, rfl⟩

/-- The external declarations of CompCert's 19 runtime helpers, with the identifiers 4 to 22. -/
def helpers : List (Clight.Ident × Clight.GlobDef) :=
  FrontendHelpers.definitions (.bit0 (.bit0 .one))

/-- The program with the runtime helpers and an integer entry that calls the function on the requested operands. -/
def call (fn : Clight.Function) (args : List Runtime.Scalar) : Clight.ProgramInput :=
  zeroParameterProgram (Declarations.extend (program fn).input helpers) (.bit0 .one)
    (callEntry .one (.bit1 .one) fn args)

/-- The single function is linked by construction. -/
private def linked (fn : Clight.Function) : Declarations.LinkedInput :=
  ⟨program fn, .one, fn, by simp [program], by simp [program]⟩

/-- The new main has the required type and the program has no global data to initialize. The kernel evaluates the check
for all functions and arguments at once. -/
theorem initial (fn : Clight.Function) (args : List Runtime.Scalar) :
    initialCheck ⟨call fn args, _, rfl⟩ = true :=
  congrFun (congrFun (show (fun fn args => initialCheck ⟨call fn args, _, rfl⟩) = fun _ _ => true by
    kernel_rfl) fn) args

/-- The translation succeeds for any body because its composite environment is empty. -/
theorem translated (fn : Clight.Function) (args : List Runtime.Scalar) :
    ∃ q, Translate.program (call fn args) = .OK q := by
  exact ⟨_, rfl⟩

/-- A call whose scalar result converts to `w` yields an entry whose sole assembly behaviour
is termination with that word, for every successful compilation. -/
theorem exits {fn : Clight.Function} {args : List Runtime.Scalar}
    {result : Runtime.Scalar} {test : Clight.CType → Bool} {w : UInt32}
    (types : fn.parameters.map Prod.snd = args.map scalarCType)
    (tested : test fn.returnType = true)
    (returned : Returns (program fn) fn args result)
    (cast : ∀ body : Clight.Function, test body.returnType = true →
      EntryCheck.wordCheck body result w = true) :
    Exits (call fn args) w := by
  obtain ⟨q, hq⟩ := translated fn args
  let e : Entry Unit (fun _ => args) test :=
    { input := linked fn
      entry := .bit0 .one
      temp := .bit1 .one
      extra := helpers
      seed := ()
      program := ⟨call fn args, _, rfl⟩
      translatedProgram := q
      types := fun _ => rfl
      checked := by
        simp only [Declarations.LinkedInput.checkAt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp [linked, program], types⟩, tested⟩
      fresh := rfl
      entryProgram := rfl
      initial := initial fn args
      translated := hq }
  exact e.exits () returned cast

/-- A total scalar certificate supplies the call on the chosen argument tuple. -/
theorem total {A B : Type} {fn : Clight.Function}
    {enc : A → List Runtime.Scalar} {res : B → Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {spec : A → B}
    {test : Clight.CType → Bool} {w : UInt32}
    (body : ∀ r, TotalCorrect (clightSystem (program fn) r fn)
      (clightCallInputs (program fn) r (fun a => (enc a).map scalarValue))
      (clightOutputs (program fn) r (fun b => scalarValue (res b)) inj) spec)
    (a : A) (types : fn.parameters.map Prod.snd = (enc a).map scalarCType)
    (tested : test fn.returnType = true)
    (cast : ∀ f : Clight.Function, test f.returnType = true →
      EntryCheck.wordCheck f (res (spec a)) w = true) :
    Exits (call fn (enc a)) w :=
  exits types tested (returns_of_total (enc := enc) (res := res) body a) cast

end Standalone

end CertiLean.IEEE
