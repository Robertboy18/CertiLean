/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import all CertiLean.Contract.BuildText
import all CertiLean.Contract.Platform
import all CertiLean.EndToEnd.Closing.Route.CellTable
import CertiLean.Tactic.Axioms
import all Lean.DocString.Links

/-! # Build queries in initializers

Check the installed toolchain against the recorded literals. Check the source
calls on every initial heap and reject any argument other than unit.
-/

open CertiLean.CompCert.V318
open CertiLean CertiLean.Source.Model CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- The contract table uses the actual external query names. -/
example : contract_rows% [System.Platform.getTarget, Lean.version.getSpecialDesc,
    Lean.getGithash, Lean.getManualRoot] =
    BuildText.all.map Build.entry := rfl

section

open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Source.Claim

/-- **A runtime with one outcome per call meets the contracts of all the build queries**: here one that copies the text
from a buffer of its own. The contracts admit other memories too, and ask for one call. -/
theorem texts_functional (ghost : MpzGhost) : ∃ runtime : Interface,
    ContractLayer.IncludesOf (BuildText.all.map Build.entry) runtime ghost ∧
      ∀ {external args m t t' v v' out out'}, runtime.externalCall external args m t v out →
        runtime.externalCall external args m t' v' out' → v = v' ∧ out = out' := by
  refine ⟨externalUnion .empty fun external args m t v out => t = Interface.empty.emptyTrace ∧
    ∃ q : BuildText, external = (Build.entry q).external ∧ args = [.long (taggedWord 0)] ∧
      PrintBuffer.run m q.literal = some (v, out), ⟨fun member part is args m _ _ rule _ => ?_⟩,
    fun first second => ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp member
    obtain rfl : part = .all := is
    obtain ⟨rfl, -⟩ := rule
    obtain ⟨v, out, run, made⟩ := Build.model q ghost m
    exact ⟨v, out, made, trivial, .inr ⟨rfl, q, rfl, rfl, run⟩⟩
  · rcases first with first | ⟨-, q, rfl, -, run⟩
    · exact (show False from first).elim
    rcases second with second | ⟨-, q', same, -, run'⟩
    · exact (show False from second).elim
    obtain rfl : q = q' := by
      cases q <;> cases q' <;> first
        | rfl
        | exact absurd same (by decide +kernel)
    exact Prod.mk.inj (Option.some.inj (run.symm.trans run'))

/-- **The contracts admit what the C functions do**: `lean_mk_string` copies the literal into a new string and
allocates nothing else. The literal is a C string of the memory, as the runtime has it from `version.h`. -/
theorem texts_copied (q : BuildText) (ghost : MpzGhost) {m : Memory.State} {source : Value}
    (literal : LiteralStringArgumentMemory m source q.literal) : ∃ out,
      (Build.entry q).rule ghost [.long (taggedWord 0)] m (.pointer m.nextBlock Offset.zero) out ∧
        out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock :=
  have ⟨_, out, _, made, held, _⟩ := stringAllocationMemory_fresh literal q.wellFormed.2
  ⟨out, ⟨rfl, .copied made held⟩, (stringAllocationMemory_objectAllocationMemory made).nextBlock⟩

/-- There is a memory with the literal, above every memory. -/
example (q : BuildText) (ghost : MpzGhost) (m : Memory.State) : ∃ start out,
    start.nextBlock = FrontendHelpers.positiveSucc m.nextBlock ∧
      (Build.entry q).rule ghost [.long (taggedWord 0)] start (.pointer start.nextBlock Offset.zero) out :=
  have ⟨start, literal, next⟩ := exists_literalStringArgumentMemory m q.literal
  have ⟨out, called, _⟩ := texts_copied q ghost literal
  ⟨start, out, next, called⟩

#assert_axioms texts_functional texts_copied

end

/-- Each initializer allocates a fresh copy of the corresponding build literal. -/
example (q : BuildText) (s : Runtime.State) :
    CellReplay.table q.name [.tagged 0] s = some (s.allocate (.initialString q.literal)) := by
  cases q <;> rfl

/-- The source rule excludes all positive tags, even for empty header strings. -/
example (q : BuildText) (s : Runtime.State) (n : Nat) :
    CellReplay.table q.name [.tagged (n+1)] s = none := by
  cases q <;> rfl

/-- info: true -/
#guard_msgs in
#eval BuildText.target.literal == System.Platform.target &&
  BuildText.specialDesc.literal == Lean.version.specialDesc &&
  BuildText.githash.literal == Lean.githash &&
  BuildText.manualRoot.literal == Lean.getManualRoot ()

open CertiLean.Tactic.Header.Inline

/-- The numeric contracts include the flags in the installed version header. -/
example : contract_rows% [Lean.version.getIsRelease, Lean.Internal.isStage0] =
    Constant.all.map BuildNumber.entry := rfl

/-- Every numeric query, including the private externs, preserves the input heap. -/
example (q : Constant) (s : Runtime.State) :
    CellReplay.table q.source [.tagged 0] s = some (s, q.result) := by
  cases q <;> rfl

/-- A nonunit argument cannot give a version result. -/
example (q : Constant) (s : Runtime.State) (n : Nat) :
    CellReplay.table q.source [.tagged (n+1)] s = none := by
  cases q <;> rfl

/-- info: true -/
#guard_msgs in
#eval Constant.major.number == Lean.version.major &&
  Constant.minor.number == Lean.version.minor && Constant.patch.number == Lean.version.patch &&
  (Constant.isRelease.number == 1) == Lean.version.isRelease &&
  (Constant.isStage0.number == 1) == Lean.Internal.isStage0 ()
