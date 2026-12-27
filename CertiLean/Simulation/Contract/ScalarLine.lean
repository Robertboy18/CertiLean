/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Contract.RouteLine

import all Lean.Compiler.LCNF.Basic

/-!
# Contract lines that may allocate a scalar box

An ordinary line can box a tagged word. A caller with an invariant that
survives a fresh scalar constructor can opt in to the other boxing helpers.
The body validator checks each helper and its calling convention separately.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ScalarLine

open Lean Lean.Compiler.LCNF

/-- Keep the ordinary contract restrictions on every value except a box. -/
def value (heap : Bool) (outside : List Name) (decls : List (Decl .impure)) :
    LetValue .impure → Bool
  | .box type _ => taggedBoxType? type || heap
  | other => ContractLine.checkValue outside decls other

mutual

/-- Check the shape of a line with a caller-supplied permission for each let. -/
def line (ok : LetValue .impure → Bool) : Code .impure → Bool
  | .let d k => ok d.value && line ok k
  | .inc _ _ _ persistent k _ => persistent && line ok k
  | .cases (.mk _ _ _ ⟨alts⟩) => arms ok alts
  | .return _ | .unreach _ => true
  | _ => false

/-- Match on the alternatives directly so the check reduces structurally in the kernel. -/
def arms (ok : LetValue .impure → Bool) : List (Alt .impure) → Bool
  | [] => true
  | .alt _ _ k _ :: tail | .ctorAlt _ k _ :: tail | .default k :: tail =>
    line ok k && arms ok tail

end

/-- The permitted operations are fixed before checking a body. -/
def check (heap : Bool) (outside : List Name) (decls : List (Decl .impure)) :=
  line (value heap outside decls)

/-- Every accepted arm is itself a checked line. -/
theorem of_arm {ok : LetValue .impure → Bool} {alts : List (Alt .impure)}
    (passed : arms ok alts = true) (alt : Alt .impure) (mem : alt ∈ alts) :
    line ok alt.getCode = true := by
  induction alts with
  | nil => cases mem
  | cons a tail ih =>
    have h : line ok a.getCode = true ∧ arms ok tail = true := by
      cases a <;> exact Bool.and_eq_true_iff.mp passed
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact ih h.2 mem

/-- A checked line cannot begin with a scalar store. -/
theorem strip {ok : LetValue .impure → Bool} {target : FVarId} {code : Code .impure}
    (passed : line ok code = true) : ScalarSetChain.strip target code = code := by
  cases code <;> first | rfl | simp [line] at passed

mutual

/-- The original contract route admits precisely the tagged boxing operations. -/
theorem of_checked {outside : List Name} {decls : List (Decl .impure)}
    {code : Code .impure} (passed : ContractLine.check outside decls code = true) :
    check false outside decls code = true := by
  cases code with
  | «let» d k =>
    obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp passed
    exact Bool.and_eq_true_iff.mpr ⟨by
      cases h : d.value <;> simp_all only [value, Bool.or_false, ContractLine.checkValue],
      of_checked tail⟩
  | inc _ _ _ _ k =>
    obtain ⟨p, tail⟩ := Bool.and_eq_true_iff.mp passed
    exact Bool.and_eq_true_iff.mpr ⟨p, of_checked tail⟩
  | «cases» c =>
    rcases c with ⟨_, _, _, ⟨alts⟩⟩
    exact of_arms passed
  | _ => first | rfl | contradiction

/-- The ordinary check also covers every alternative. -/
theorem of_arms {outside : List Name} {decls : List (Decl .impure)}
    {alts : List (Alt .impure)}
    (passed : ContractLine.checkAlternativeList outside decls alts = true) :
    arms (value false outside decls) alts = true := by
  cases alts with
  | nil => rfl
  | cons a tail =>
    obtain ⟨p, rest⟩ := Bool.and_eq_true_iff.mp passed
    cases a <;> exact Bool.and_eq_true_iff.mpr ⟨of_checked p, of_arms rest⟩

end

end CertiLean.CompCert.V318.Concrete.Runtime.ScalarLine
