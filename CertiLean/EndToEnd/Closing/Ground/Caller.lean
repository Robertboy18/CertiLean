/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Ground

/-!
# Calls after the caller has allocated its arguments

The initial world of a ground reader need not have room for a caller's objects.
Keep the initialized blocks and allow any number of new blocks, with arbitrary contents
and permissions. The original globals still point to the same objects in the larger world.
The call needs only the usual correspondence between its source state, arguments and C memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The program has an initial memory and an allocation for its statics. The refinement
holds after any extension of that allocation and memory that keeps the original blocks.
The fresh blocks can hold caller objects of any kind. The call relates their arguments
by the same `ArgumentsRelation` and `ArgumentsCasted` as at program entry. -/
def GroundCallerRefines (program : CheckedProgram) (pointers : List (Name × Clight.Ident))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ initial, Global.initialMemory program.input = some initial ∧
    ∃ (address : Name → SourceAddress) (start : BlockAllocation),
      let statics := GroundStatics.mk pointers address
      let reserved := statics.PointerBlock program.input
      start.targetNext = initial.nextBlock ∧
      (∃ state, AllocationStateRelation dispatcherIds reserved start state initial ∧
        ∀ entry ∈ pointers, ∃ object, state.heap (address entry.1) = some object ∧
          object.header.references = .uncounted) ∧
      ∀ allocation memory, start.Extends allocation → initial.PreservesExistingBlocks memory →
        GroundCallRefinesFrom program statics reserved allocation memory function declaration code

/-- The initial memory supplies the placement proof once. Extending the allocation preserves
the meaning of the addresses, and keeping the old blocks preserves each pointer load. -/
theorem GroundInitialRefines.caller {program : CheckedProgram}
    {pointers : List (Name × Clight.Ident)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (initial : GroundInitialRefines program pointers function declaration code)
    (general : ∀ address, GroundCallRefines program ⟨pointers, address⟩ function declaration code) :
    GroundCallerRefines program pointers function declaration code := by
  obtain ⟨memory, initialized, address, start, placed, valid, _, frontier, state, _⟩ := initial
  refine ⟨memory, initialized, address, start, frontier, state, ?_⟩
  intro allocation later extension kept
  exact (general address).from_placed (fun block h => kept.validBlock (valid block h))
    (GroundStatics.placed_iff.mpr ((GroundStatics.placed_iff.mp placed).transport extension
      (kept.preservesReservedBlocks valid)))

end CertiLean.EndToEnd
