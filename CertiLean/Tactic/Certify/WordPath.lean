/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.WordPath
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Recognizing a chain of borrowed object reads

Preserve the identities of the first source and the final local while
recovering a projection chain. The resulting indices are checked again
against the source layout and the reconstructed Clight function.
-/

public meta section

namespace CertiLean.Tactic.Certify.WordPathCall

open Lean Meta Elab Compiler.LCNF CertiLean.EmitC
open Lean.Elab.Term (TermElabM)

/-- An optional source and destination, the intervening fields and the
first instruction which is not an object projection. -/
structure Path where
  endpoints : Option (FVarId × FVarId)
  indices : List Nat
  body : Code .impure

/-- Consecutive getters must use the immediately preceding result. -/
def inspect? (d : Decl .impure) : Option Path := do
  let .code body := d.value | none
  go body none []
where
  go (body : Code .impure) (link : Option (FVarId × FVarId)) (path : List Nat) :
      Option Path := do
    if let .let read tail := body then
      if let .oproj k obj := read.value then
        guard (link.all (·.2 == obj))
        let base := link.elim obj Prod.fst
        return ← go tail (some (base, read.fvarId)) (k :: path)
    return ⟨link, path.reverse, body⟩

/-- Resolve the first source position and check that the terminal word
is the one passed to the operation. -/
def Path.argument? (p : Path) (d : Decl .impure) (operand : FVarId) : Option Nat := do
  guard (p.endpoints.all (·.2 == operand))
  let base := p.endpoints.elim operand Prod.fst
  d.params.findIdx? (·.fvarId == base)

/-- Membership of the corresponding local in the parameter and local list. -/
def localAt (position : Nat) : TermElabM Term := do
  let mut mem ← `((.head _))
  for _ in [:position] do mem ← `((.tail _ $mem))
  `(List.mem_append_right _ $mem)

/-- Check all getter destinations and the availability of the actual
object getter. Direct arguments have no getter obligations. -/
def ready (length : Nat) : TermElabM Term := do
  let mut path ← `(WordPath.Ready.nil)
  for position in (List.range length).reverse do
    let field ← localAt position
    path ← `(WordPath.Ready.cons rfl (by decide +kernel) $field $path)
  return path

end CertiLean.Tactic.Certify.WordPathCall
