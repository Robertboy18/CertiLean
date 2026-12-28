/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.RefCall
public import CertiLean.Simulation.Concrete.Heap.TableKeeping
import all Lean.Compiler.LCNF.Basic

/-!
# Direct accesses to a reference

The source operations for reading or writing a reference require a count.
A claim about a reader that captures a pointer can therefore have a
different scope from one about a body that calls such an operation.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean Lean.Compiler.LCNF
open CertiLean.Source.Model
open CertiLean.Runtime

/-- Does this application directly read or write a reference? -/
def accesses : LetValue .impure → Bool
  | .fap name _ _ => RefOp.all.any fun op => op.accesses && op.name == name
  | _ => false

mutual
/-- Inspect all continuations, join bodies and arms of a declaration. -/
def direct : Code .impure → Bool
  | .let d k => accesses d.value || direct k
  | .jp d k => directJoin d || direct k
  | .cases c => directCases c
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _
  | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => direct k
  | .jmp _ _ | .return _ | .unreach _ => false
  | .fun _ _ _ => true
  termination_by structural c => c

/-- Check the body of a local join. -/
def directJoin : FunDecl .impure → Bool
  | .mk _ _ _ _ body => direct body
  termination_by structural d => d

/-- Check the alternatives of a branch. -/
def directCases : Cases .impure → Bool
  | .mk _ _ _ alts => directAlts alts
  termination_by structural c => c

/-- Read the alternatives in source order. -/
def directAlts : Array (Alt .impure) → Bool
  | ⟨alts⟩ => directList alts
  termination_by structural alts => alts

/-- A direct access in any arm is reported. -/
def directList : List (Alt .impure) → Bool
  | [] => false
  | alt :: rest => directAlt alt || directList rest
  termination_by structural alts => alts

/-- Inspect constructor and default arms. Reject unknown pure forms conservatively. -/
def directAlt : Alt .impure → Bool
  | .alt _ _ _ _ => true
  | .ctorAlt _ k _ | .default k => direct k
  termination_by structural a => a
end

/-- A conservative diagnostic over all declarations in the checked module. -/
def directAccess (decls : List (Decl .impure)) : Bool :=
  decls.any fun d => match d.value with
    | .code body => direct body
    | .extern _ => true

/-- At the calling thread's step a persistent global cannot supply the
count required by a reference getter. -/
theorem no_get {s t : State} {a : Address} {σ α w r : Value}
    (root : s.Persistent (.heap a)) :
    ¬ RefOp.Step .get [σ, α, .heap a, w] s t r := by
  rintro ⟨_, _, _, _, _, _, equal, found, count, _⟩
  obtain ⟨_, there, persistent⟩ := root _ rfl
  cases equal
  cases Option.some.inj (there.symm.trans found)
  rw [persistent] at count
  contradiction

/-- A reference swap cannot write the payload of a persistent root. -/
theorem no_swap {s t : State} {a : Address} {σ α v w r : Value}
    (root : s.Persistent (.heap a)) :
    ¬ RefOp.Step .swap [σ, α, .heap a, v, w] s t r := by
  rintro ⟨_, _, _, _, _, _, eq, _, _, takes, _, _, found, count, _⟩
  cases eq
  obtain ⟨_, there, persistent⟩ := root _ rfl
  cases Option.some.inj ((takes.found there).symm.trans found)
  rw [persistent] at count
  contradiction

/-- Every admitted interleaving preserves a persistent root until the
current thread attempts the reference operation. -/
private theorem no_step_beside {s t : State} {a : Address} {r : Value}
    {gives : ForeignAnswers} {op : RefOp} {args : List Value}
    (bounded : s.HeapBelowNext) (root : s.Persistent (.heap a))
    (blocked : ∀ ⦃x y : State⦄ ⦃z : Value⦄, x.Persistent (.heap a) → ¬ RefOp.Step op args x y z) :
    ¬ CallFamily.Step gives (.fixed .refs) op args s t r := by
  intro step
  obtain ⟨x, _, run, args, first, _, _⟩ := step.beside
  have keeps := (run.enters.frame.2.keepsBelow (first.symm ▸ bounded)).2
  have here : x.entered.Persistent (.heap a) :=
    State.Persistent.of_keeps (first.symm ▸ root) keeps
  have own : RefOp.Step op x.arguments x.entered x.left x.result := run.step
  rw [args] at own
  exact blocked here own

/-- Other threads cannot turn the persistent reference into a counted
one before the read. This covers every admitted interleaving. -/
theorem no_get_beside {s t : State} {a : Address} {σ α w r : Value} {gives : ForeignAnswers}
    (bounded : s.HeapBelowNext) (root : s.Persistent (.heap a)) :
    ¬ CallFamily.Step gives (.fixed .refs) RefOp.get [σ, α, .heap a, w] s t r := by
  exact no_step_beside bounded root (fun _ _ _ => no_get)

/-- Every permitted interleaving keeps the root persistent until the swap. -/
theorem no_swap_beside {s t : State} {a : Address} {σ α v w r : Value}
    {gives : ForeignAnswers} (bounded : s.HeapBelowNext) (root : s.Persistent (.heap a)) :
    ¬ CallFamily.Step gives (.fixed .refs) RefOp.swap [σ, α, .heap a, v, w] s t r := by
  exact no_step_beside bounded root (fun _ _ _ => no_swap)

end CertiLean.EndToEnd.LiveRoot
