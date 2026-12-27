/- Released under Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanAsm.Oracles
import CertiLeanAsm.Wide

/-!
# Reusing a register allocation across entry arguments

A closed entry calls its callee with literals. Changing a literal can leave the
register assignment and block order intact. We reuse those two proposals and
replace each matching integer load by the immediate from the current RTL.

The validator compares the RTL and LTL instructions. For an open input, even
the equality of a word with itself can block reduction. `pair_eq` discharges
that comparison once for all words. `run_eq` proves that the complete pass,
including failures, agrees exactly with CompCert's original validator.
-/

namespace CertiLean.Oracles.Replay

open CompCert4Lean CompCert4Lean.Backend CompCert4Lean.Common.Errors
open CompCert4Lean.Driver.Compiler CompCert4Lean.Lib.Maps
open CompCert4Lean.Prototype (cfg selectionOracle inlineCfg)
open CertiLean.CompCert.V318
open CompCert4Lean.X86.Op CompCert4Lean.Backend.Allocation

/-- Refresh an integer load and return the shape of its validated pair. Delegate every
other block to the original instruction matcher. -/
def refreshed : RTL.instruction → LTL.bblock → LTL.bblock × Option block_shape
  | .Iop (.Ointconst n) xs r s, .Lop (.Ointconst _) ys dst :: k =>
      let (ms, tail) := extract_moves [] k
      (.Lop (.Ointconst n) ys dst :: k,
        if check_succ s tail then some (BSop (.Ointconst n) xs r [] ys dst ms s)
        else none)
  | i, block => (block, pair_instr_block i block)

/-- The proposed LTL block for this RTL instruction. -/
def refresh (i : RTL.instruction) (b : LTL.bblock) := (refreshed i b).1
/-- The corresponding validation result. -/
def pair (i : RTL.instruction) (b : LTL.bblock) := (refreshed i b).2

/-- Keep an unpaired LTL block for the ordinary validator to inspect. -/
def refreshAt : Option RTL.instruction → LTL.bblock → LTL.bblock
  | some i => refresh i
  | none => id

/-- Use the new immediates at matching nodes of the proposed allocation. -/
def refreshCode (f : RTL.function) (t : LTL.function) : LTL.function :=
  { t with fn_code := PTree.map (fun i => refreshAt (PTree.get i f.fn_code)) t.fn_code }

/-- Only nodes present in both code maps can have a block shape. -/
def paired : Option RTL.instruction → Option LTL.bblock → Option block_shape
  | some i, some block => pair i block
  | _, _ => none

/-- CompCert’s operation comparison succeeds on the same operation, even with an open word. -/
theorem op_refl (op : operation) : eq_operation op op = .left rfl := by
  cases eq_operation op op with
  | left _ => rfl
  | right ne => exact (ne rfl).elim

/-- The computed block shape agrees with the original validator on the refreshed block. -/
theorem pair_eq (i : RTL.instruction) (b : LTL.bblock) :
    pair i b = pair_instr_block i (refresh i b) := by
  unfold pair refresh refreshed
  split
  · rename_i n xs r s _ ys dst k
    change _ = pair_Iop_block (.Ointconst n) xs r s (.Lop (.Ointconst n) ys dst :: k)
    unfold pair_Iop_block
    simp only [extract_moves, is_move_operation, op_refl]
    rfl
  · rfl

/-- Lift block agreement to the two code trees, including unmatched nodes. -/
theorem codes_eq (f : RTL.function) (t : LTL.function) :
    pair_codes f (refreshCode f t) = PTree.combine paired f.fn_code t.fn_code := by
  apply PTree.extensionality
  intro i
  let pair : Option RTL.instruction → Option LTL.bblock → Option block_shape := fun oi ob =>
    match oi, ob with
    | some j, some k => pair_instr_block j k
    | _, _ => none
  refine (PTree.gcombine_proof pair rfl f.fn_code (refreshCode f t).fn_code i).trans ?_
  refine Eq.trans ?_ (PTree.gcombine_proof paired rfl f.fn_code t.fn_code i).symm
  refine (congrArg (pair (PTree.get i f.fn_code))
    (PTree.gmap (fun j => refreshAt (PTree.get j f.fn_code)) i t.fn_code)).trans ?_
  cases PTree.get i f.fn_code <;> cases PTree.get i t.fn_code <;> try rfl
  exact (pair_eq _ _).symm

/-- Use the same dataflow and entry checks on the equal block shapes. Keep the
original error message when analysis fails. -/
def check (cfg : Config.CompilerConfig) (f : RTL.function) (t : LTL.function)
    (env : RTLtyping.regenv) : res Unit :=
  let bsh := PTree.combine paired f.fn_code t.fn_code
  match analyze cfg f env bsh with
  | some a => check_entrypoints cfg f (refreshCode f t) env bsh a
  | none => check_function cfg f (refreshCode f t) env

/-- Refreshing the shapes preserves every success and every error of the function check. -/
theorem check_eq (cfg : Config.CompilerConfig) (f : RTL.function) (t : LTL.function)
    (env : RTLtyping.regenv) :
    check cfg f t env = check_function cfg f (refreshCode f t) env := by
  unfold check
  dsimp only
  split
  · rename_i a h
    simp only [check_function, codes_eq, h]
  · rfl

/-- Register allocation proposals from one compiled entry. -/
abbrev Table := List (RTL.function × LTL.function)
/-- Block orders from the same entry after branch tunneling. -/
abbrev Order := List (LTL.function × List LTL.node)

/-- The entry is appended last. Propose the last nullary allocation for a nullary
function and use exact lookup otherwise. A wrong proposal still has to pass validation. -/
def choose (table : Table) (f : RTL.function) : res LTL.function :=
  if f.fn_sig.sig_args.isEmpty then
    match table.reverse.find? (fun p => p.1.fn_sig.sig_args.isEmpty) with
    | some (_, t) => .OK t
    | none => .Error []
  else allocation table f

/-- The register allocation oracle supplied to CompCert. -/
def allocate (table : Table) : Allocation.RegallocOracle := fun f =>
  match choose table f with
  | .Error e => .Error e
  | .OK t => .OK (refreshCode f t)

/-- Reuse the entry order in the same way. CompCert checks the order before linearization. -/
def enumerate (order : Order) : Linearize.EnumerationService := fun f =>
  if f.fn_sig.sig_args.isEmpty then
    match order.reverse.find? (fun p => p.1.fn_sig.sig_args.isEmpty) with
    | some (_, nodes) => nodes
    | none => []
  else enumeration order f

/-- Type-check the RTL function, propose an allocation and validate it with the new shapes. -/
def validate (cfg : Config.CompilerConfig) (table : Table) (f : RTL.function) : res LTL.function :=
  match RTLtyping.type_function cfg f with
  | .Error e => .Error e
  | .OK env =>
    match choose table f with
    | .Error e => .Error e
    | .OK t =>
      match check cfg f t env with
      | .Error e => .Error e
      | .OK _ => .OK (refreshCode f t)

/-- The proposed function pass agrees with CompCert for every configuration and table. -/
theorem validate_eq (cfg : Config.CompilerConfig) (table : Table) :
    validate cfg table = Allocation.transf_function cfg (allocate table) := by
  funext f
  unfold validate Allocation.transf_function Allocation.regalloc allocate
  cases h : RTLtyping.type_function cfg f with
  | Error _ => rfl
  | OK env =>
    cases h' : choose table f with
    | Error _ => rfl
    | OK t =>
      simp only [check_eq]
      cases check_function cfg f (refreshCode f t) env <;> rfl

/-- Apply the equivalent function pass to the program. -/
def run (cfg : Config.CompilerConfig) (table : Table) : RTL.program → res LTL.program :=
  Common.AST.transform_partial_program (Common.AST.transf_partial_fundef (validate cfg table))

/-- The replay and CompCert passes have identical results on every RTL program. -/
theorem run_eq (cfg : Config.CompilerConfig) (table : Table) :
    run cfg table = Allocation.transf_program cfg (allocate table) := by
  unfold run
  rw [validate_eq]
  rfl

/-- Translate and compile the actual entry with the two checked proposals. -/
noncomputable def attempt (table : Table) (order : Order) (p : Clight.ProgramInput) :
    res X86.Asm.program :=
  apply_partial _ _ (Translate.program p)
    (transf_clight_program cfg selectionOracle inlineCfg (allocate table) (enumerate order))

/-- Test compilation success without forcing the generated instruction stream. -/
def passed {α : Type} : res α → Bool
  | .OK _ => true
  | .Error _ => false

/-- Extract a successful result without choosing a default for a compilation error. -/
def extract {α : Type} : (r : res α) → passed r = true → α
  | .OK a, _ => a
  | .Error _, impossible => False.elim (by contradiction)

/-- The extracted program is exactly the one returned by the compiler. -/
theorem extract_eq {α : Type} (r : res α) (h : passed r = true) :
    r = .OK (extract r h) := by
  cases r with
  | OK _ => rfl
  | Error _ => contradiction

variable {table : Table} {order : Order} {p : Clight.ProgramInput}

/-- The x86-64 program of an entry whose replay succeeds. -/
noncomputable def assembly (h : passed (attempt table order p) = true) : X86.Asm.program :=
  extract _ h

/-- A successful replay supplies the exact compilation premise for any translated entry. -/
theorem compiles {q} (translated : Translate.program p = .OK q)
    (h : passed (attempt table order p) = true) :
    Wide.Compiles cfg q (assembly h) := by
  refine ⟨selectionOracle, inlineCfg, allocate table, enumerate order, ?_⟩
  have eq : attempt table order p = .OK (assembly h) := extract_eq _ h
  unfold attempt at eq
  rw [translated] at eq
  exact eq

end CertiLean.Oracles.Replay
