/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.EndToEnd.Evaluation.Comparison
import CertiLean.CompCert.V318.Semantics.Rebase

/-!
# A forwarding wrapper around a borrowed Boolean test

The wrapper passes selected parameters unchanged to a checked internal
worker. The worker preserves the caller frame and returns the answer byte.
The direct-call rule then resumes the wrapper, assigns its temporary to its
result local, and frees the wrapper's own frame on return.
-/

@[expose] public section

namespace CertiLean.EmitC.ForwardingTest

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall

local notation "byte" => ScalarClight.uint8Type

/-- Both functions belong to the same translation unit. The selected
arguments are checked against the caller's actual parameter positions. -/
structure Checked {n : Nat} (i j : Closing.Input) (l : DirectCall.Layout) (s : Slots n)
    (fs : List Clight.Ident) : Prop where
  linked : j.program = i.program
  shape : l.Matches byte i.function
  slots : s.Matches l
  target : l.callee = j.identifier
  abi : fundefType (.internal j.function) =
    .function (signature l.operands) byte Clight.defaultCallingConvention
  entry : EntryCheck.memberCheck j = true
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: j.identifier :: fs) = true

/-- The complete, preserving execution of the internal worker under
a specified interpretation of its large numbers. -/
def RunWith (g : MpzGhost) (j : Closing.Input) (vs : List Value)
    (m : Memory.State) (result : Bool) : Prop :=
  let rt := chosenBase j.program g
  ∃ final, m.PreservesExistingBlocks final ∧ ∃ tr,
    Steps (clightModel j.program rt) (Laws.Clight1FunctionEntry j.program rt)
      (.calling (.internal j.function) vs .stop m) tr
      (.returning (.int result.toUInt8.toUInt32) .stop final)

/-- The original extent interpretation for workers without final MPZ releases. -/
def Run (j : Closing.Input) (vs : List Value) (m : Memory.State) (result : Bool) : Prop :=
  RunWith MpzGhost.ofExtent j vs m result

/-- Invoke the worker in the memory after entry to the outer function.
No disjointness of the argument objects or their contents is needed. -/
theorem returnsWith {g : MpzGhost} {n : Nat} {i j : Closing.Input} {l : DirectCall.Layout} {s : Slots n}
    {fs : List Clight.Ident} {xs vs : List Value} {m : Memory.State} {result : Bool}
    (ok : Checked i j l s fs) (select : s.Selects xs vs)
    (cast : ∀ v ∈ vs, Scalar.CanonicalFor object v)
    (inside : ∀ body, m.PreservesExistingBlocks body → RunWith g j vs body result) :
    Numbers.Returns i.program (chosenBase i.program g) i.function
      xs m BinaryTest.answer result := by
  let rt := chosenBase i.program g
  have found := j.function_mem (of_decide_eq_true ok.entry)
  rw [ok.linked, ← ok.target] at found
  let answer := Value.int result.toUInt8.toUInt32
  have ready : ∀ body, m.PreservesExistingBlocks body → ∃ exit v,
      body.PreservesBlocksOutside (fun _ => False) exit ∧
      CastedValue (clightModel i.program rt) byte v ∧
      v = answer ∧
      Resume i.program rt (.internal j.function) vs body exit v := by
    intro body kept
    have step := inside body kept
    unfold RunWith at step
    rw [ok.linked] at step
    obtain ⟨exit, preserved, _, run⟩ := step
    have canonical : CastedValue (clightModel i.program rt) byte answer := by
      unfold answer
      cases result <;> intro <;> rfl
    refine ⟨exit, answer, preserved.outside _, canonical, rfl, ?_⟩
    intro caller tmp locals temps k
    exact ⟨_, run.callReturn tmp caller locals temps k⟩
  obtain ⟨final, v, _, rfl, tr, steps⟩ := DirectCall.executes
    (owned := fun _ => False) (out := fun _ v => v = answer)
    ok.shape (.int _ _ _) i.programCertificate.definitionNamesNodup found ok.abi
    (ok.slots.1.trans select.1) (Slots.passes ok.slots select _ rt)
    (fun v h => (cast v h).cast_eq) (fun _ h => h.elim) (fun body kept => by
      obtain ⟨exit, v, ext, canonical, same, call⟩ := ready body kept
      exact ⟨exit, v, ext, canonical, fun _ _ => same, call⟩)
  exact ⟨_, final, tr, rfl, steps⟩

/-- Invoke an extent-model worker in the memory of the outer call. -/
theorem returns {n : Nat} {i j : Closing.Input} {l : DirectCall.Layout} {s : Slots n}
    {fs : List Clight.Ident} {xs vs : List Value} {m : Memory.State} {result : Bool}
    (ok : Checked i j l s fs) (select : s.Selects xs vs)
    (cast : ∀ v ∈ vs, Scalar.CanonicalFor object v)
    (inside : ∀ body, m.PreservesExistingBlocks body → Run j vs body result) :
    Numbers.Returns i.program (chosenBase i.program MpzGhost.ofExtent) i.function
      xs m BinaryTest.answer result :=
  returnsWith (g := MpzGhost.ofExtent) ok select cast inside

end CertiLean.EmitC.ForwardingTest
