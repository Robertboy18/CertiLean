import CertiLeanTest.Certify.CellWord
import CertiLean.Tactic.Certify.Report.Claim.Roles

/-! # Linked readers with a separate checked LP64 startup -/

namespace CertiLeanTest.Certify.LinkedCellWord

open Lean Meta CertiLeanCertify CertiLeanTest.Certify.CellWord
open CertiLean.Tactic.Certify (Certified)

/-- A width-sensitive comparison for the shared initializer. -/
@[noinline] def choose (x y : USize) : Nat := if x < y then 1 else 0

/-- Both readers must initialize this same constant. -/
@[noinline] def shared : Nat := choose 0 40

-- Change the order of the operands while keeping the initializer.
def addAfter (n : Nat) : Nat := n + shared
def addBefore (n : Nat) : Nat := shared + n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addAfter

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addBefore

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms addAfter.certified.refines_initial_cells addAfter.certified.refines_initial_cells_lp64
  addBefore.certified.refines_initial_cells addBefore.certified.refines_initial_cells_lp64

/-- An alias lets each comparison introduce fresh claims. -/
def reader := addAfter

/-- Check aliases of the original proofs under the new certificate names. -/
private def copyClaims (claims : List (Name × Name)) : MetaM Environment :=
    withoutModifyingEnv do
  for (suffix, source) in claims do
    let info ← getConstInfo source
    addDecl <| .thmDecl {
      name := ``reader ++ `certified ++ suffix, type := info.type,
      levelParams := info.levelParams, value := mkConst source (info.levelParams.map Level.param) }
  getEnv

/-- Compare the reader with a certificate reporting a new portable claim and, optionally,
a proof that the same initializers run on LP64. -/
private def accepts (target? : Option Name)
    (principal := ``addAfter.certified.refines_reached) : MetaM Bool := do
  let before ← getEnv
  let base := [(`refines, principal)]
  let first ← copyClaims base
  let claims := base ++ [(`refines_initial_cells, ``addAfter.certified.refines_initial_cells)]
  let second ← copyClaims (claims ++ target?.toList.map (`refines_initial_cells_lp64, ·))
  let readerClaim : Certified := {
    fragment := "counted", refines := ``reader ++ `certified.refines,
    returns? := none, axioms := #[], kernelHeartbeats := #[] }
  withEnv second do
    let result ← compareLinked ``reader readerClaim readerClaim before first {} {}
    return result.isOk

-- Mere availability of a portable claim with supplied initializer runs is insufficient.
-- A genuine LP64 proof of some other initializers cannot justify that claim either.
run_meta do
  let env ← getEnv
  let a := initializersRun env ``addAfter.certified.refines_initial_cells
  let b := initializersRun env ``addBefore.certified.refines_initial_cells
  unless !a.isEmpty && a == b do throwError "different initializer sequences"
  if ← accepts (some ``addBefore.certified.refines_initial_cells_lp64) then
    throwError "accepted a proof for a different reader with the same initializers"
  if ← accepts none then throwError "accepted an unproved startup"
  if ← accepts (some ``lookup.certified.refines_initial_cells_lp64) then
    throwError "accepted a different initializer sequence"
  let target := some ``addAfter.certified.refines_initial_cells_lp64
  -- The general theorem covers numbers beyond the domain of the reached theorem.
  if ← accepts target ``addAfter.certified.refines then
    throwError "accepted a smaller argument domain"
  unless ← accepts target do
    throwError "discarded the corresponding LP64 proof"

end CertiLeanTest.Certify.LinkedCellWord
