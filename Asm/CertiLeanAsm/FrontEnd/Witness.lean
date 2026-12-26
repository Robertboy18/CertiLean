/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLeanAsm.FrontEnd.Headline

/-!
# The headline from CompCert C at the checked entry of a witness

`front_end_witness n` adds, in the namespace `n` of an `entry_witness` (`CertiLeanAsm.Entry`), the
premises of `FrontEnd.headline` (of `FrontEnd.headlineCalls` with `calls`) at the CompCert C
program that `FrontEnd.read` (the reader and `Elab.program`) gives from the C text of the
function section that Lean's emitter prints for the witness's recording, each checked by the
kernel, and the theorem `behavesC`, the statement of the witness's `behaves` from the compilation
of that program by CompCert's C compiler (`transf_c_program`); with `c` the inline-closure flag
`certificate.inlineClosure`:
- `unit`, the Surface unit of the C file of the recording (`unitOf`, `def_eval`), and
  `unit_eq : unitOf recording c = unit` (`kernel_rfl`);
- `chars`, the characters of its text (`def_eval`), and `rendered : unit.renderChars = chars`
  (`kernel_rfl`);
- `reading`, the unit that the reader reads from them (`def_eval`),
  `parsed : parseChars chars = .ok reading` and `reprinted : reading.renderChars = chars`
  (`kernel_rfl`), and `read : parse (unitOf recording c).render = .ok reading` (`parse_render`):
  the reader reads `reading` from the printed text;
- `source`, the CompCert C program of `reading` (`def_eval`),
  `elaborated : Elab.program (table c) reading q = some source` (`kernel_rfl`), and
  `readSource : FrontEnd.read (table c) (unitOf recording c).render q = some source`
  (`read_of_parse`), the premise of `FrontEnd.headline` that names `source`;
- `image`, the SimplExpr image of `source` (`def_eval`), and
  `simplified : SimplExpr.transl_program (context temp) source = .OK image` (`kernel_rfl`);
- `lowered : generated cfg selectionOracle image = generated cfg selectionOracle q` (`kernel_rfl`
  after `Entry.selection_eq`);
- `compiledC : transf_c_program … (context temp) source = .OK tp`, the witness's `compiled` through
  `compiles_eq`, with no second run of the compiler;
- `behavesC`, of the type of `behaves`.
`front_end_checks n` adds the same declarations but `behavesC` in the namespace `n` of a
`computes_witness`, with the witness's `sourceInlineClosure` as `c`: the premises
of `FrontEnd.computesAt` that are not those of `CertiLean.computesAt`, whose result row the caller
then gives.
The module also gives the `Lean.ToExpr` instances of CompCert C that `def_eval` needs; those of the
emitter's C syntax come from `CertiLean.EndToEnd.Evaluation.Certificates`.
-/

namespace CertiLean.FrontEnd

open Lean CertiLean CertiLean.EndToEnd CertiLean.EmitC
open CompCert4Lean CompCert4Lean.Cfrontend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive)

instance : ToExpr Common.Values.block := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Common.Values.val
deriving instance ToExpr for Ctypes.bitfield
deriving instance ToExpr for Cop.incr_or_decr
deriving instance ToExpr for Csyntax.expr
instance : ToExpr Csyntax.label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Csyntax.statement
deriving instance ToExpr for Csyntax.function
instance : ToExpr Csyntax.program := inferInstanceAs (ToExpr (Ctypes.program Csyntax.function))

/-- The Surface unit of the C file that Lean's emitter prints for the recording `recording` under
`Config.lp64With inlineClosure` (`Evaluation.fileUnit`, the unit that `ToClight` lowers); the
empty unit when the evaluation fails. -/
def unitOf (recording : Recording) (inlineClosure : Bool) : Surface.TranslationUnit :=
  let config := Config.lp64With inlineClosure
  match evaluate config recording with
  | .ok e => e.fileUnit config
  | .error _ => ⟨[]⟩

/-- The tables of the elaboration under `Config.lp64With inlineClosure` (`Elab.Table.ofContext`). -/
def table (inlineClosure : Bool) : Elab.Table :=
  Elab.Table.ofContext (Config.lp64With inlineClosure).context

/-- Linking the original immediates changes the header, not the file printed for the recording. -/
theorem unitOf_originalImmediate (recording : Recording) (initializers : List String) :
    (match evaluate (Config.lp64OriginalImmediate initializers) recording with
      | .ok result => result.fileUnit (Config.lp64OriginalImmediate initializers)
      | .error _ => ⟨[]⟩) = unitOf recording false := by
  have evaluations : evaluate (Config.lp64OriginalImmediate initializers) recording =
      evaluate (Config.lp64With false) recording := by
    unfold evaluate
    split <;> first | rfl | (
      simp only [evaluateSection, Config.lp64OriginalImmediate, Config.lp64With]
      repeat' first | rfl | split)
  simp only [unitOf]
  rw [evaluations]
  cases result : evaluate (Config.lp64With false) recording <;> rfl

/-- The printed file uses the original-immediate configuration's actual identifier table. -/
theorem table_originalImmediate (initializers : List String) :
    Elab.Table.ofContext (Config.lp64OriginalImmediate initializers).context = table false := rfl

/-- The fresh-identifier context of SimplExpr whose temporaries start at the identifier of `temp`
(the first temporary of the entry). -/
def context (temp : CertiLean.CompCert.V318.Clight.Ident) : SimplExpr.FreshIdentContext :=
  ⟨.sequential (Translate.ident temp)⟩

/-- The SimplExpr image of `p` at `ctx`; the program with no definitions when SimplExpr fails. -/
def image (ctx : SimplExpr.FreshIdentContext) (p : Csyntax.program) : Clight.program :=
  match SimplExpr.transl_program ctx p with
  | .OK q => q
  | .Error _ => ⟨[], [], .xH, [], _, rfl⟩

open Lean Elab Command in
set_option hygiene false in
/-- The check commands of `front_end_witness` and `front_end_checks` (the module docstring, all
but `behavesC`), with `closure` the inline-closure flag of the recording. -/
def checks (closure : Term) : CommandElabM (Array Command) := do
  return #[
    ← `(set_option maxRecDepth 100000 in
      /-- The Surface unit of the C file of the recording (one example). -/
      def_eval unit : CertiLean.EmitC.Surface.TranslationUnit :=
        CertiLean.FrontEnd.unitOf recording $closure),
    ← `(set_option maxRecDepth 100000 in
      /-- `unit` is the unit of the C file of the recording (one example). -/
      theorem unit_eq : CertiLean.FrontEnd.unitOf recording $closure = unit := by
        kernel_rfl),
    ← `(set_option maxRecDepth 100000 in
      /-- The characters of the text of `unit` (one example). -/
      def_eval chars : List Char := unit.renderChars),
    ← `(set_option maxRecDepth 100000 in
      /-- `chars` are the characters of the text of `unit` (one example). -/
      theorem rendered : unit.renderChars = chars := by
        kernel_rfl),
    ← `(set_option maxRecDepth 100000 in
      /-- The unit that the reader reads from `chars` (one example). -/
      def_eval reading : CertiLean.EmitC.Surface.TranslationUnit :=
        (CertiLean.FrontEnd.parseChars chars).toOption.getD ⟨[]⟩),
    ← `(set_option maxRecDepth 100000 in
      /-- The reader reads `reading` from `chars` (one example). -/
      theorem parsed : CertiLean.FrontEnd.parseChars chars = .ok reading := by
        kernel_rfl),
    ← `(set_option maxRecDepth 100000 in
      /-- `reading` prints as `chars` (one example). -/
      theorem reprinted : reading.renderChars = chars := by
        kernel_rfl),
    ← `(/-- The reader reads `reading` from the text of the unit of the recording (one example). -/
      theorem read : CertiLean.FrontEnd.parse (CertiLean.FrontEnd.unitOf recording $closure).render =
          .ok reading := by
        rw [unit_eq]
        exact CertiLean.FrontEnd.parse_render rendered parsed reprinted),
    ← `(set_option maxRecDepth 100000 in
      /-- The CompCert C program of the reading (one example). -/
      def_eval source : CompCert4Lean.Cfrontend.Csyntax.program :=
        (CertiLean.FrontEnd.Elab.program (CertiLean.FrontEnd.table $closure) reading
          q).getD ⟨[], [], .xH, [], _, rfl⟩),
    ← `(set_option maxRecDepth 100000 in
      /-- The reading elaborates to `source` (one example). -/
      theorem elaborated : CertiLean.FrontEnd.Elab.program
          (CertiLean.FrontEnd.table $closure) reading q = some source := by
        kernel_rfl),
    ← `(/-- The reader and elaborator give `source` from the text of the unit of the recording (one
      example). -/
      theorem readSource : CertiLean.FrontEnd.read (CertiLean.FrontEnd.table $closure)
          (CertiLean.FrontEnd.unitOf recording $closure).render q = some source :=
        CertiLean.FrontEnd.read_of_parse read elaborated),
    ← `(set_option maxRecDepth 100000 in
      /-- The SimplExpr image of `source` (one example). -/
      def_eval image : CompCert4Lean.Cfrontend.Clight.program :=
        CertiLean.FrontEnd.image (CertiLean.FrontEnd.context temp) source),
    ← `(set_option maxRecDepth 100000 in
      /-- SimplExpr translates `source` to `image` (one example). -/
      theorem simplified : CompCert4Lean.Cfrontend.SimplExpr.transl_program
          (CertiLean.FrontEnd.context temp) source = .OK image := by
        kernel_rfl),
    ← `(set_option maxRecDepth 100000 in
      /-- `image` generates the same RTL program as `q` (one example). -/
      theorem lowered : CertiLean.FrontEnd.generated CompCert4Lean.Prototype.cfg
          CompCert4Lean.Prototype.selectionOracle image =
            CertiLean.FrontEnd.generated CompCert4Lean.Prototype.cfg
              CompCert4Lean.Prototype.selectionOracle q := by
        rw [CertiLean.Entry.selection_eq]
        kernel_rfl),
    ← `(/-- CompCert's C compiler compiles `source` to `tp` (one example). -/
      theorem compiledC : CompCert4Lean.Driver.Compiler.transf_c_program
          CompCert4Lean.Prototype.cfg CompCert4Lean.Prototype.selectionOracle
          CompCert4Lean.Prototype.inlineCfg (CertiLean.Oracles.allocation allocated)
          (CertiLean.Oracles.enumeration ordered) (CertiLean.FrontEnd.context temp) source =
            .OK tp :=
        (CertiLean.FrontEnd.compiles_eq simplified lowered).trans compiled)]

open Lean Elab Command in
set_option hygiene false in
/-- `front_end_witness n` (`front_end_witness n calls` for an entry checked with calls) adds in
the namespace `n` of an `entry_witness` the declarations of the module docstring. -/
elab "front_end_witness " n:ident c:(&"calls")? : command => do
  let h ← match c with
    | some _ => `(term| CertiLean.FrontEnd.headlineCalls (fresh := fresh)
        (entryProgram := entryProgram) (initial := initial) (translated := translated)
        (simplified := simplified) (lowered := lowered) (compiled := compiledC)
        (readSource := readSource) (checkedCalls := checked) xi b)
    | none => `(term| CertiLean.FrontEnd.headline (checked := checked) (fresh := fresh)
        (entryProgram := entryProgram) (initial := initial) (translated := translated)
        (simplified := simplified) (lowered := lowered) (compiled := compiledC)
        (readSource := readSource) xi b)
  let commands := #[← `(namespace $n)] ++ (← checks (← `(certificate.inlineClosure))) ++ #[
    ← `(/-- `behaves` from the compilation of `source`, the program that the reader and elaborator
      give from the printed text, by CompCert's C compiler (one example). -/
      theorem behavesC : type_of% @behaves := fun xi b => $h),
    ← `(end $n)]
  elabCommand (mkNullNode (commands.map (·.raw)))

open Lean Elab Command in
set_option hygiene false in
/-- `front_end_checks n` adds in the namespace `n` of a `computes_witness` the declarations of the
module docstring but `behavesC`, using the file-emission context of its recording. -/
elab "front_end_checks " n:ident : command => do
  let commands := #[← `(namespace $n)] ++
    (← checks (← `(whnf% sourceInlineClosure))) ++ #[← `(end $n)]
  elabCommand (mkNullNode (commands.map (·.raw)))

end CertiLean.FrontEnd
