/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.BuildString
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info
import all Lean.DocString.Links

/-! Every build string must be readable from initialized memory. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 Concrete
open CertiLean.Tactic.Header.Inline BuildString
open CertiLean.Source.Model (BuildText)

#assert_axioms CertiLean.Tactic.Header.Inline.BuildString.queries

example (q : BuildText) : ∃ (p : CheckedProgram) (m : Memory.State),
    Global.initialMemory p.input = some m ∧ Literal.Ready p q.literal m := by
  obtain ⟨p, _, _, m, _, _, _, _, _, within, init, _⟩ := (queries q).covered
  exact ⟨p, m, init, (queries q).initial within init⟩

run_cmd do
  let env ← getEnv
  for n in BuildText.all.map BuildText.name do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a literal header proof for {n}"
    setEnv env
