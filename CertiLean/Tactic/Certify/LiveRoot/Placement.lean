/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Graph
public import CertiLean.Tactic.Certify.Built.Cells

/-! # Heap invariants for the supplied root

Some readers need facts about the payload of an uncounted object.
Check the starting state and prove those facts through placement of
the graph and installation of the root. The default construction
requires only the ordinary heap invariant.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- An additional invariant justified at the concrete memory of the
reader. The check runs on the initial heap or on the final replay state. -/
structure Placement (need : RouteNeeds) where
  check : CertiLean.Runtime.State → Bool
  holds : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  realize : ∀ {codes : Name → Value} {s start : CertiLean.Runtime.State} {w : BlockAllocation}
    {m : Memory.State} {reserved : Block → Prop} {strings : Prop},
    check start = true → HeapHeld need codes strings reserved w start m → Graph codes start s →
    ∃ later memory, w.Extends later ∧ later.digits = w.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld need codes strings reserved later s memory ∧ holds later s memory
  store : ∀ {codes : Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
    {m out : Memory.State} {reserved : Block → Prop} {strings : Prop} {slot : Block} {v : Value},
    holds w s m → HeapHeld need codes strings reserved w s m → reserved slot →
    m.store .int64 slot 0 v = some out → holds w s out

/-- Use the ordinary graph realization when the caller needs no extra
facts about uncounted objects. -/
def Placement.basic {need : RouteNeeds} : Placement need where
  check := fun _ => true
  holds := fun _ _ _ => True
  realize := by
    intro _ _ _ _ _ _ _ _ held graph
    obtain ⟨_, _, ext, same, kept, ready⟩ := graph.realize held
    exact ⟨_, _, ext, same, kept, ready, trivial⟩
  store := by intros; trivial

/-- The checked reader receives the extra invariant together with all
of the original warm tables, types, counts and storage facts. -/
def Placement.atCodes {layout : RouteNeeds} (place : Placement layout)
    (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : AfterCells :=
  fun value keep w state m =>
    AfterCells.atCodes need codes program members pointers cells value keep w state m ∧
    place.holds w state m

/-- The original reader is the specialization to ordinary placement. -/
theorem Placement.basicReader {layout need : RouteNeeds} {codes : Name → Value}
    {program : CheckedProgram} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {after : AfterCells}
    (reader : (AfterCells.atCodes need codes program members pointers cells).Implies after) :
    ((basic (need := layout)).atCodes need codes program members pointers cells).Implies after :=
  fun _ _ _ _ _ h => reader h.1

end CertiLean.EndToEnd.LiveRoot
