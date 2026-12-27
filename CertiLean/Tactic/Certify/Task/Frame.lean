/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.StepsTo
public import CertiLean.EndToEnd.Contract.ReleasedTie
public import CertiLean.Runtime.Header.Inline.Read
public import CertiLean.Simulation.Concrete.Body.Once.Mark
public import CertiLean.Simulation.Concrete.Heap.NewObject

/-!
# A call that can both update old objects and allocate new ones

Clight allocates the parameters and locals of a call before it runs the body.
Reserve these blocks during the body so that the heap can grow past them. Only
the blocks of this frame are freed when the body returns.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace CallFrame

variable {before inner exit final : Memory.State} {reserved : Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {w start later : BlockAllocation}
  {s t : CertiLean.Runtime.State} {v : Value}

/-- The new frame owns the blocks allocated between the two frontiers.
All the caller's reservations stay in force. -/
def protect (reserved : Block → Prop) (before inner : Memory.State) (b : Block) : Prop :=
  reserved b ∨ ¬ before.validBlock b ∧ inner.validBlock b

/-- A function can change blocks passed by its caller and allocate beyond its own frame. -/
def writable (before inner : Memory.State) (b : Block) : Prop :=
  before.validBlock b ∨ inner.nextBlock.toNat ≤ b.toNat

/-- A step that respects the frame leaves all local variables alone. -/
theorem outside {m : Memory.State}
    (kept : m.PreservesReservedBlocks (protect reserved before inner) exit) :
    m.PreservesBlocksOutside (writable before inner) exit :=
  ⟨kept.frontierMonotone, fun b _ other =>
    kept.agrees b (.inr ⟨fun old => other (.inl old), Nat.lt_of_not_ge (fun fresh => other (.inr fresh))⟩)⟩

/-- The postcondition of the body, before the caller's frame is restored. -/
def Finished (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (w : BlockAllocation) (m : Memory.State) (t : CertiLean.Runtime.State)
    (post : BlockAllocation → Value → Prop) (out : Memory.State) (v : Value) : Prop :=
  ∃ later, StepsTo good ids reserved w m later t out ∧ post later v

/-- No object, including any new object, can be in a block that the return frees. -/
theorem leave (jump : KeepsJumpUp good)
    (valid : ∀ b, reserved b → before.validBlock b)
    (entered : before.PreservesExistingBlocks inner) (ext : w.Extends start)
    (steps : StepsTo good ids (protect reserved before inner) start inner later t exit)
    (leaves : Leaves before inner exit final) :
    StepsTo good ids reserved w before later t final := by
  have same (a : SourceAddress) (h : a < later.sourceNext) :
      exit.AgreesAt final (later.embedding a) := by
    apply leaves.agrees
    by_cases old : before.validBlock (later.embedding a)
    · exact .inl old
    · exact .inr fun here => steps.relation.avoidsReserved a h (.inr ⟨old, here⟩)
  have frontier : exit.nextBlock.toNat ≤ final.nextBlock.toNat := by
    rw [leaves.frontier]
    exact Nat.le_refl _
  have frame : before.PreservesReservedBlocks reserved final := by
    refine ⟨Nat.le_trans entered.frontierMonotone (Nat.le_trans steps.frame.frontierMonotone frontier), ?_⟩
    intro b h
    exact (entered.agrees b (valid b h)).trans
      ((steps.frame.agrees b (.inl h)).trans (leaves.agrees b (.inl (valid b h))))
  exact ⟨ext.trans steps.extension, frame,
    { steps.relation with
      targetNext_eq := leaves.frontier.trans steps.relation.targetNext_eq
      avoidsReserved := fun a h inside => steps.relation.avoidsReserved a h (.inl inside)
      constructors := steps.relation.constructors.ofAgreesAt
        (fun _ _ => steps.relation.heapAddressBelow) leaves.frontier same },
    jump steps.relation rfl (.refl _) frontier
      (fun a _ found => same a (steps.relation.heapAddressBelow found)) steps.tied⟩

/-- Execute an inline body with its own local variables reserved. The world of
the result includes any objects the body allocated, even after freeing its locals. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface}
    {fn : Clight.Function} {args : List Value} {post : BlockAllocation → Value → Prop}
    (jump : KeepsJumpUp good) (rel : AllocationStateRelation ids reserved w s before)
    (held : good w s before) (valid : ∀ b, reserved b → before.validBlock b)
    (names : ((fn.parameters ++ fn.variables).map Prod.fst).Nodup)
    (types : (fn.parameters.map Prod.snd).all byValue = true)
    (length : fn.parameters.length = args.length)
    (casts : ParametersCasted (clightModel program runtime) fn.parameters args)
    (body : ∀ {locals temps inner start} {Q : Memory.State → Value → Prop}, w.Extends start →
      AllocationStateRelation ids (protect reserved before inner) start s inner →
      good start s inner → (∀ b, protect reserved before inner b → inner.validBlock b) →
      (∀ out v, Finished good ids (protect reserved before inner) start inner t post out v → Q out v) →
      BodyRuns program runtime fn locals (writable before inner) Q
        true fn.body [] inner (declaredParameterValue? fn.parameters args) temps) :
    ∃ v out later, StepsTo good ids reserved w before later t out ∧ post later v ∧
      CallReturns program runtime fn args before out v := by
  obtain ⟨v, out, _, ⟨last, steps, result⟩, returned⟩ := returns_of_bodyRuns
    (function := fn) (arguments := args) (program := program) (runtime := runtime)
    (G := Finished good ids reserved w before t post) before.validBlock (fun _ => id)
    names (fun p inside => byValueType_of_byValue
      (List.all_eq_true.mp types p.2 (List.mem_map_of_mem inside))) length casts
    (fun {locals temps inner} entered _ => by
      obtain ⟨start, ext, size, next⟩ := rel.preserveTarget entered
      have avoids : start.embedding.Avoids (protect reserved before inner) := by
        intro a h bad
        have h' : a < w.sourceNext := size ▸ h
        rw [ext.toBlock_eq h'] at bad
        rcases bad with old | ⟨new, -⟩
        · exact rel.avoidsReserved a h' old
        · apply new
          unfold Memory.State.validBlock
          rw [rel.targetNext_eq]
          exact w.embedding.maps_below h'
      have live (b : Block) (h : protect reserved before inner b) : inner.validBlock b :=
        h.elim (fun old => entered.validBlock (valid b old)) And.right
      refine body (locals := locals) (temps := temps) ext (next.withReserved avoids)
        (jump.keepsPreserveTarget rel ext entered held) live ?_
      rintro _ _ ⟨_, done, answer⟩ _ leaves
      exact ⟨_, leave jump valid entered ext done leaves, answer⟩)
  exact ⟨v, out, last, steps, result, returned⟩

end CallFrame
end CertiLean.Tactic.Header.Inline
