/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloat.Exit
import CertiLeanFloat.Clight
import CertiLeanAsm.Every

/-!
# Integer exits of programs that return a floating-point result

A C `int` entry converts a floating-point return value by truncation. This file
proves exactly when the conversion is defined, then reuses the translation checks of `computesEvery`
for the actual floating-point result row. A Clight total-correctness proof supplies the return word.
The entry and translation checks have to pass, and compilation must succeed
for the selected arguments.
-/

namespace CertiLean
open CompCert.V318 CompCert.V318.Concrete CertiLean.EndToEnd
open CertiLean.EmitC.EntryPointClight
open CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.X86 CompCert4Lean.Driver.Compiler
open FloatLib.Floats
open FloatLib.Floats.ExecFloat.Binary
namespace IEEE

/-- The observable assembly behavior of an entry, for any successful CompCert compilation. -/
def Exits (source : Clight.ProgramInput) (w : UInt32) : Prop :=
  ∃ q, Translate.program source = .OK q ∧
    ∀ cfg selectionOracle inlineCfg regallocOracle enumerationService tp,
      transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q = .OK tp →
      ∀ xi b, program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w)

/-- The declared source and result types, the entry name and the initial-state check
are shared by all arguments of the same Clight types. -/
structure Entry (α : Type) (enc : α → List CertiLean.Runtime.Scalar) (test : Clight.CType → Bool) where
  /-- The linked function, with checked membership and unique definition names. -/
  input : Declarations.LinkedInput
  /-- The C entry and its return temporary. -/
  entry : Clight.Ident
  /-- The temporary receiving the callee's floating-point result. -/
  temp : Clight.Ident
  /-- Additional definitions, such as initializer declarations. When `input` does not declare CompCert's runtime
  helpers, they have to be here (`FrontendHelpers.definitions`): instruction selection looks up 15 of them in every
  program, also in one that uses none, so without them no compilation succeeds and `Exits` says nothing. -/
  extra : List (Clight.Ident × Clight.GlobDef)
  /-- One argument tuple suffices to check the layout. -/
  seed : α
  /-- The checked Clight entry program at that tuple. -/
  program : CheckedProgram
  /-- Translation at the same tuple. -/
  translatedProgram : CompCert4Lean.Cfrontend.Clight.program
  /-- Changing the argument values cannot change their Clight types. -/
  types (a : α) : (enc a).map scalarCType = (enc seed).map scalarCType
  /-- Entry and parameter checks for the certified function. -/
  checked : input.checkAt test entry (enc seed) = true
  /-- The extra identifiers are fresh. -/
  fresh : Declarations.freshCheck input.program.input entry extra = true
  /-- The entry calls exactly this function with the seed argument values. -/
  entryProgram : program.input = zeroParameterProgram (Declarations.extend input.program.input extra)
    entry (callEntry input.identifier temp input.function (enc seed))
  /-- CompCert's initial-state check. -/
  initial : initialCheck program = true
  /-- Successful translation to CompCert4Lean's Clight. -/
  translated : Translate.program program.input = .OK translatedProgram

/-- Instantiate a checked entry at new argument values. -/
noncomputable def Entry.atArgs {α : Type} {enc test} (e : Entry α enc test) (a : α) : Clight.ProgramInput :=
  zeroParameterProgram (Declarations.extend e.input.program.input e.extra)
    e.entry (callEntry e.input.identifier e.temp e.input.function (enc a))

/-- The argument value may vary. A successful conversion is needed only at the
chosen argument. Other inputs may return NaN or lie outside the integer range. -/
theorem Entry.exits {α : Type} {enc test} (e : Entry α enc test)
    (a : α) {r : CertiLean.Runtime.Scalar} {w : UInt32}
    (returned : Returns e.input.program e.input.function (enc a) r)
    (cast : ∀ fn : Clight.Function, test fn.returnType = true → EntryCheck.wordCheck fn r w = true) :
    Exits (e.atArgs a) w := by
  let p : CheckedProgram := ⟨e.atArgs a, e.input.program.composites, e.input.program.compositeCheck⟩
  have translated := e.translated
  rw [e.entryProgram] at translated
  obtain ⟨q, translatedAt⟩ := Computes.translates (p₂ := p.input) (by rfl) translated
  have checked : e.input.checkAt test e.entry (enc a) = true := by
    unfold Declarations.LinkedInput.checkAt
    rw [e.types a]
    exact e.checked
  exact ⟨q, translatedAt, fun _ _ _ _ _ _ compiled xi b =>
    e.input.computesAt (f := @id Unit) (enc := fun _ => enc a) (res := fun _ => r)
      (word := fun _ => w) (fun _ => cast) (fun _ => returned) () checked e.fresh (program := p) rfl
      ((initialCheck_callEntry rfl e.entryProgram).trans e.initial) translatedAt compiled xi b⟩

/-- A total-correctness theorem for the Clight call provides a returning run in every runtime.
The same argument and result encodings can serve both the certificate and its assembly entry. -/
theorem returns_of_total {A B : Type} {p : CheckedProgram} {fn : Clight.Function}
    {enc : A → List CertiLean.Runtime.Scalar} {res : B → CertiLean.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {spec : A → B}
    (total : ∀ r, Source.Claim.TotalCorrect (Source.Claim.clightSystem p r fn)
      (Source.Claim.clightCallInputs p r (fun a => (enc a).map scalarValue))
      (Source.Claim.clightOutputs p r (fun b => scalarValue (res b)) inj) spec)
    (a : A) : Returns p fn (enc a) (res (spec a)) :=
  returns_iff_forall_returnsAt.mpr fun r =>
    ReturnsAt.of_atCalls (ReturnsAtCalls.of_totalCorrect (enc := enc) (res := res) (total r) a)

/-- Injectivity of the Clight integer constructor through an optional result. -/
private theorem map_int_eq (x : Option UInt32) (w : UInt32) :
    x.map Concrete.Value.int = some (Concrete.Value.int w) ↔ x = some w := by
  cases x <;> simp

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Check the declared return type independently of every argument value. -/
  def returnsFloat (t : Clight.CType) : Bool :=
    match t, scalarCType (.nativeFloatBits 0) with
    | .float a _, .float b _ => decide (a = b)
    | _, _ => false

  /-- The word check succeeds exactly at a finite result whose truncated value fits in `int`. -/
  theorem wordCheck_iff (fn : Clight.Function) (ht : returnsFloat fn.returnType = true)
      (x : ConfiguredBinary) (w : UInt32) :
      EntryCheck.wordCheck fn (.nativeFloatBits (bits x)) w = true ↔ exitWord? (toModel x) = some w := by
    rw [EntryCheck.wordCheck, decide_eq_true_iff]
    revert ht
    cases fn.returnType with
    | float sz _ =>
      cases sz <;> intro ht <;> try contradiction
      change (Concrete.FloatFormat.toWord UInt32 .signed (bits x)).map Concrete.Value.int =
        some (Concrete.Value.int w) ↔ _
      rw [to_exit, map_int_eq]
    | _ => intro ht; contradiction

  /-- Any floating-point specification, at every input for which the entry cast is defined.
  The certificate supplies the raw return word. No new run is assumed for an integer wrapper. -/
  theorem computes_exit {α : Type} {enc : α → List CertiLean.Runtime.Scalar}
      (e : Entry α enc returnsFloat) (f : α → ConfiguredBinary)
      (returns : ∀ a, Returns e.input.program e.input.function (enc a) (.nativeFloatBits (bits (f a))))
      (a : α) {w : UInt32} (defined : exitWord? (toModel (f a)) = some w) :
      Exits (e.atArgs a) w := by
    exact e.exits a (returns a) (fun fn ht => (wordCheck_iff fn ht _ _).mpr defined)

  /-- A total Clight claim discharges the returning-call premise for every argument.
  The only range restriction concerns the result at the selected input. -/
  theorem total_exit {α : Type} {enc : α → List CertiLean.Runtime.Scalar}
      (e : Entry α enc returnsFloat) (f : α → StoredWord)
      (total : ∀ r, Source.Claim.TotalCorrect
        (Source.Claim.clightSystem e.input.program r e.input.function)
        (Source.Claim.clightCallInputs e.input.program r (fun a => (enc a).map scalarValue))
        (Source.Claim.clightOutputs e.input.program r value value_injective) f)
      (a : α) {w : UInt32} (defined : exitWord? (toModel (ofNativeBits (f a))) = some w) :
      Exits (e.atArgs a) w := by
    apply computes_exit e (fun z => ofNativeBits (f z)) _ a defined
    exact returns_of_total (enc := enc) (res := CertiLean.Runtime.Scalar.nativeFloatBits)
      (inj := value_injective) (spec := f) total
}

end IEEE
end CertiLean
