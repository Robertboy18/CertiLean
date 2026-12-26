/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.JoinLit.Certificate
import CertiLeanExamples.KeepOpt.Certificate
import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLeanExamples.ExitSeven.Certificate

section

/-!
# The call of a table function of `lean.h` in `joinLit`

`joinLit` calls `lean_uint8_dec_eq`, a function of the table `EmitC.UIntHeaderClight.definitions`,
so `ToClight.lowerTranslationUnit` adds its table body to the lowered unit (`ToClight.headerBodies`)
and lowers its prototype to no external function. The only function whose prototype the lowering
drops without adding a body is `lean_usize_to_nat` (`ToClight.headerFunctionNames`), which every
header build defines. These checks assemble `joinLit`'s lowered unit with two headers, neither of
which defines `lean_uint8_dec_eq`:

* `RuntimeHeaderClight.build`: no call of the unit is unresolved (`unresolved_clight2_eq`);
* `Clight1.RuntimeHeader.build` (`Config.lp64Facts.header`, `clight1Header_not_defined`): the
  program assembles, the call names a definition (`callee_mem`), and every definition of that name
  is the table body `UInt8DecEqHeaderClight.function` (`callee_eq`).
-/

namespace CertiLean.EndToEnd.JoinLit.HeaderCallChecks

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The identifier of `lean_uint8_dec_eq`. -/
def uint8DecEq : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq"

/-- The identifier of `lean_usize_to_nat`. -/
def usizeToNat : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_usize_to_nat"

/-- `lean_usize_to_nat` is the only function whose prototype the lowering drops without a body. -/
theorem headerFunctionIdentifiers_eq :
    Program.headerFunctionIdentifiers clightContext = [usizeToNat] := by
  decide +kernel

/-- `joinLit` calls `lean_uint8_dec_eq` directly. -/
theorem calls : uint8DecEq ∈ Program.directCallees lowered.function.body := by
  decide +kernel

/-- The lowered unit defines `joinLit` as the lowered function. -/
theorem function_mem_lowered :
    (identifier, .function (.internal lowered.function)) ∈
      programCertificate.clight.lowered.definitions :=
  mem_of_lookup (by kernel_rfl)

/-- The lowered unit defines `lean_uint8_dec_eq` as its table body. -/
theorem uint8DecEq_mem_lowered :
    (uint8DecEq, .function (.internal (UInt8DecEqHeaderClight.function
        (LP64ClightContext.sourceIdentifier "a1") (LP64ClightContext.sourceIdentifier "a2")))) ∈
      programCertificate.clight.lowered.definitions :=
  mem_of_lookup (by kernel_rfl)

/-- The Clight1 header of `Config.lp64Facts.header` does not define `lean_uint8_dec_eq`. -/
theorem clight1Header_not_defined :
    uint8DecEq ∉ Config.lp64Facts.header.definitions.map Prod.fst := by
  decide +kernel

/-- The Clight2 header of `RuntimeHeaderClight.build`, evaluated once. -/
kernel_eval clight2Header : Program.HeaderBoundary := RuntimeHeaderClight.build clightContext []

/-- The Clight2 header does not define `lean_uint8_dec_eq`. -/
theorem clight2Header_not_defined : uint8DecEq ∉ clight2Header.definitions.map Prod.fst := by
  decide +kernel

/--
With the Clight2 header, no call of `joinLit`'s unit to a function whose prototype the lowering
drops is unresolved: the call of `lean_uint8_dec_eq` names the table body of the unit.
-/
theorem unresolved_clight2_eq :
    Program.unresolvedHeaderCallees clightContext programCertificate.clight.lowered.definitions
        (lp64Helpers ++ programCertificate.strings.ordered ++ clight2Header.definitions ++
          programCertificate.clight.lowered.definitions) =
      [] := by
  decide +kernel

/-- A list whose keys are distinct pairs each key with one value. -/
theorem eq_of_mem_of_nodup {α β : Type} {entries : List (α × β)}
    (nodup : (entries.map Prod.fst).Nodup) {key : α} {left right : β}
    (leftMember : (key, left) ∈ entries) (rightMember : (key, right) ∈ entries) :
    left = right := by
  induction entries with
  | nil => cases leftMember
  | cons head tail inductionHypothesis =>
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp leftMember with leftHead | leftTail <;>
        rcases List.mem_cons.mp rightMember with rightHead | rightTail
      · rw [← leftHead] at rightHead
        cases rightHead
        rfl
      · subst leftHead
        exact absurd (List.mem_map.mpr ⟨_, rightTail, rfl⟩) nodup.1
      · subst rightHead
        exact absurd (List.mem_map.mpr ⟨_, leftTail, rfl⟩) nodup.1
      · exact inductionHypothesis nodup.2 leftTail rightTail

/--
With the Clight1 header of `Config.lp64Facts.header`, the call of `lean_uint8_dec_eq` in
`joinLit` names a definition of the assembled program, the table body of the lowered unit.
-/
theorem callee_mem : ∃ definition, (uint8DecEq, definition) ∈ programCertificate.program.definitions :=
  ⟨_, Program.assemble_loweredDefinition_mem _ _ _ _ _ _ uint8DecEq_mem_lowered
    programCertificate.assemble_eq⟩

/--
Every definition of the Clight1-assembled program named `lean_uint8_dec_eq`, among them the
callee of `callee_mem`, is the table body `UInt8DecEqHeaderClight.function`.
-/
theorem callee_eq {definition : Clight.GlobDef}
    (member : (uint8DecEq, definition) ∈ programCertificate.program.definitions) :
    definition =
      .function (.internal (UInt8DecEqHeaderClight.function
        (LP64ClightContext.sourceIdentifier "a1") (LP64ClightContext.sourceIdentifier "a2"))) :=
  eq_of_mem_of_nodup
    (Program.assemble_definitionNamesNodup _ _ _ _ _ _ programCertificate.assemble_eq) member
    uint8DecEq_mem

end CertiLean.EndToEnd.JoinLit.HeaderCallChecks

end

section

/-!
# Header facts of the closed examples

Each example below is one application of a general theorem of the runtime header at the header of
a closed example, with the example's opens:

* the source-stage `lean_box` and literal boundaries of `KeepOpt.header`
  (`InlineRuntimeHeaderClight.boxCertificate_of_build` and `literalCertificate_of_build` at
  `KeepOpt.header_eq`);
* the literal boundary of `ToneOf.header` (`Clight1.LiteralRuntimeHeader.certificate_of_build` at
  `ToneOf.header_eq`);
* the `EmittedProgram.Certificate` of `ExitSeven.adaptedProgram`, the adapted program checked
  against `ExitSeven.header` (`EmittedProgram.Certificate.ofEntryAdapter` at `ExitSeven.adapter`).

These statements restate the retired theorems `KeepOpt.headerCertificates`,
`ToneOf.literalHeader` and `ExitSeven.emittedProgram`.
-/

namespace CertiLean.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The replacement header supplies the source-stage `lean_box` and literal boundaries consumed by
the straight-line `let` edges. -/
example :
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate clightContext header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate clightContext
          header) :=
  ⟨InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ header_eq,
    InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _ header_eq⟩

end CertiLean.EndToEnd.KeepOpt

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The header of `tone` defines the source-stage natural-literal helpers. -/
example : Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate clightContext header) :=
  Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ header_eq

end CertiLean.EndToEnd.ToneOf

namespace CertiLean.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The adapted program keeps every transparent generated-main helper of the inline slice of
`header`, with duplicate-free definition names. -/
example :
    Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
      adaptedProgram :=
  Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofEntryAdapter
    adapter importedInitializers header_eq

end CertiLean.EndToEnd.ExitSeven

end
