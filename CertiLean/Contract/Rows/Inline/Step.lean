/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Calls
public import CertiLean.Contract.Rows.Inline.Computed
public import CertiLean.Contract.Rows.Int.ArithCounted
public import CertiLean.Runtime.Header.Inline.Run

/-!
# Source steps stated by the Lean function

A row for a function between words, natural numbers and integers states its source step with the
Lean function itself: `Step.unary UInt8.toNat` relates the arguments and the result of every call of
`UInt8.toNat`. Two classes say how the values of a type are represented:

* `Argument α`: the C type (`type`), which source value represents `a : α` at a state (`Is`), and
  what the C function knows of the value it is passed (`Passed`).
* `Outcome β`: which source value and state represent the result `b : β` of a step (`Is`), and what
  the C function has to return (`Returns`). `Outcome.run` turns a call that returns this into the
  run of `Refines`.

The instances cover the types whose values are words (`Word`: `UInt8`, …, `ISize`, `Bool`, `Char`),
natural numbers (`Natural`: `Nat`, `BitVec w`) and `Int`.

`refines_unary` and `refines_guarded` give the claim of a row from the calls of the body: in every
setting of the code (`Setting`), the call on the C values of the arguments returns the C value of
the result (`Returned`). No argument is returned, so the tie is the one of the big numbers
(`MpzTied`), with nothing about reference counts.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline (Leaves Returned)
open CertiLean.EmitC
open CertiLean.Source.Model (NatRep IntRep IntSmall IntResult)

/-! ## The representation of the types -/

/-- The C value of a word. -/
def Word.target {α : Type} [Word α] (a : α) : Value :=
  Header.scalarValue (Word.kind α) (Word.word a)

/-- The value `v` points to a new object: a block allocated after `memory`, valid in `final`, whose
count is 1 and writable. -/
def Fresh (memory final : Memory.State) (v : Value) : Prop :=
  ∃ block : Block, v = .pointer block Offset.zero ∧
    memory.nextBlock.toNat ≤ block.toNat ∧ block.toNat < final.nextBlock.toNat ∧
    DecRef.CountAt final block Offset.zero 1 ∧
    final.validAccess .int32 block 0 .writable = true

/-- The C value `v` is the natural number `n` in `final`, in a new object when it is not small. -/
def ReturnsNat (ghost : MpzGhost) (memory : Memory.State) (n : Nat) (final : Memory.State)
    (v : Value) : Prop :=
  ghost.natOf final v = some n ∧ (Source.Model.bound ≤ n → Fresh memory final v)

/-- The C value `v` is the integer `i` in `final`, in a new object when it is not small. -/
def ReturnsInt (ghost : MpzGhost) (memory : Memory.State) (i : Int) (final : Memory.State)
    (v : Value) : Prop :=
  ghost.intOf final v = some i ∧ (¬ IntSmall i → Fresh memory final v)

/-- The end of a call keeps a new object of its body, and it is new for the caller. -/
theorem Fresh.leaves {entry body exit final : Memory.State} {v : Value}
    (entered : entry.PreservesExistingBlocks body) (leaves : Leaves entry body exit final)
    (fresh : Fresh body exit v) : Fresh entry final v := by
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh
  have agrees := leaves.agrees block (.inr (Nat.not_lt.mpr above))
  refine ⟨block, rfl, Nat.le_trans entered.frontierMonotone above, ?_, ?_, ?_⟩
  · rw [leaves.frontier]
    exact below
  · unfold DecRef.CountAt at count ⊢
    rw [← agrees.load]
    exact count
  · rw [← agrees.validAccess]
    exact writable

/-- The end of a call keeps a natural number that its body returns. -/
theorem ReturnsNat.leaves {ghost : MpzGhost} (framed : ghost.Framed)
    {entry body exit final : Memory.State} {n : Nat} {v : Value}
    (entered : entry.PreservesExistingBlocks body) (leaves : Leaves entry body exit final)
    (returns : ReturnsNat ghost body n exit v) : ReturnsNat ghost entry n final v := by
  obtain ⟨reads, fresh⟩ := returns
  refine ⟨?_, fun large => (fresh large).leaves entered leaves⟩
  rcases Contract.NatComparison.natOf_shape reads with ⟨w, rfl, -, -⟩ | ⟨block, rfl⟩
  · exact reads
  · obtain ⟨other, same, above, -⟩ := fresh (NatArithRun.mpzOf_of_natOf reads).1
    cases same
    have agrees := leaves.agrees block (.inr (Nat.not_lt.mpr above))
    simp only [MpzGhost.natOf, framed.agrees agrees] at reads ⊢
    exact reads

/-- The end of a call keeps an integer that its body returns. -/
theorem ReturnsInt.leaves {ghost : MpzGhost} (framed : ghost.Framed)
    {entry body exit final : Memory.State} {i : Int} {v : Value}
    (entered : entry.PreservesExistingBlocks body) (leaves : Leaves entry body exit final)
    (returns : ReturnsInt ghost body i exit v) : ReturnsInt ghost entry i final v := by
  obtain ⟨reads, fresh⟩ := returns
  refine ⟨?_, fun large => (fresh large).leaves entered leaves⟩
  rcases Contract.NatComparison.read_shape (c := .intEq) reads with ⟨w, rfl, -⟩ | ⟨block, rfl⟩
  · exact reads
  · obtain ⟨other, same, above, -⟩ := fresh (IntArithRun.mpzOf_of_intOf reads).1
    cases same
    have agrees := leaves.agrees block (.inr (Nat.not_lt.mpr above))
    simp only [MpzGhost.intOf, framed.agrees agrees] at reads ⊢
    exact reads

/-- The number results of `CallReturnsNat`. -/
theorem _root_.CertiLean.Tactic.Header.NatArithBig.CallReturnsNat.returned
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {function : Clight.Function} {arguments : List Value} {memory : Memory.State} {n : Nat}
    (returns : NatArithBig.CallReturnsNat program runtime ghost function arguments memory n) :
    Returned program runtime function arguments memory (ReturnsNat ghost memory n) := by
  obtain ⟨v, final, preserved, reads, fresh, run⟩ := returns
  exact ⟨v, final, preserved, ⟨reads, fresh⟩, run⟩

/-- The number results of `CallReturnsInt`. -/
theorem _root_.CertiLean.Tactic.Header.IntArithBig.CallReturnsInt.returned
    {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {function : Clight.Function} {arguments : List Value} {memory : Memory.State} {i : Int}
    (returns : IntArithBig.CallReturnsInt program runtime ghost function arguments memory i) :
    Returned program runtime function arguments memory (ReturnsInt ghost memory i) := by
  obtain ⟨v, final, preserved, reads, fresh, run⟩ := returns
  exact ⟨v, final, preserved, ⟨reads, fresh⟩, run⟩

/-- In every memory that preserves the blocks of a related memory, the ghost ties the source heap and
the outcomes of the contracts exist. -/
theorem tied_later {ghost : MpzGhost} {entry : BlockAllocation} (route : ghost.Route entry)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks later) :
    ghost.Ties allocation state.heap later ∧ Contract.Satisfiable ghost later := by
  refine ⟨(MpzTied.of_preservesExistingBlocks route.framed relation tied (.refl allocation)
    preserved).2, route.satisfiable fun address below => ?_⟩
  rw [← tied.1.toBlock_eq below]
  apply preserved.validBlock
  unfold Memory.State.validBlock
  rw [relation.targetNext_eq]
  exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)

/-- The C type of a kind of words. -/
def wordType : Source.ScalarKind → Clight.CType
  | .uint8 => ScalarClight.uint8Type
  | .uint16 => ScalarClight.uint16Type
  | .uint32 => ScalarClight.uint32Type
  | .uint64 | .usize => ScalarClight.uint64Type

/-- C passes a word as it is. -/
theorem word_casted (kind : Source.ScalarKind) (w : kind.Word) (program : CheckedProgram)
    (runtime : Runtime.Interface) (memory : Memory.State) :
    ArgumentsCasted program runtime memory [wordType kind] [Header.scalarValue kind w] := by
  refine .cons (Scalar.cast_canonical (memory := memory)
    (Memory.scalarContext program.composites) ?_) .nil
  cases kind <;>
    simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, wordType,
      Header.scalarValue, ScalarClight.uint8Type, ScalarClight.uint16Type, ScalarClight.uint32Type,
      ScalarClight.uint64Type]

/-- C passes the source value `v`, which `Sample` represents, as it is to a parameter of the type
`type`. -/
def Sample.Passes (type : Clight.CType) (v : CertiLean.Runtime.Value) : Prop :=
  shown v = true ∧ ∀ (program : CheckedProgram) (runtime : Runtime.Interface),
    ArgumentsCasted program runtime memory [type] [value v]

/-- How the arguments of a type are represented. -/
class Argument (α : Type) where
  /-- The C type. -/
  type : Clight.CType
  /-- The source value represents `a` at the state. -/
  Is : CertiLean.Runtime.State → α → CertiLean.Runtime.Value → Prop
  /-- The C value represents `a` in every memory that preserves the blocks of the given one. -/
  Passed : MpzGhost → Memory.State → α → Value → Prop
  /-- The C value of a represented argument. -/
  passed : ∀ {ghost : MpzGhost} {entry : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} {a : α} {v : CertiLean.Runtime.Value} {x : Value},
    ghost.Route entry → AllocationStateRelation ids reserved allocation state memory →
      MpzTied ghost entry allocation state memory → Is state a v → allocation.ValueRelation v x →
        Passed ghost memory a x
  /-- Some value of the type is one that C passes in the memory of `Sample`. -/
  sample : ∃ a v, Is Sample.state a v ∧ Sample.Passes type v

/-- How the results of a type are represented. -/
class Outcome (β : Type) where
  /-- The step from the first state with the result `b` ends in the second state with the source
  value. -/
  Is : CertiLean.Runtime.State → β → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop
  /-- The C value represents the result `b` of a call from the first memory in the second one. -/
  Returns : MpzGhost → Memory.State → β → Memory.State → Value → Prop
  /-- A call that returns the C value of the result has the run of the step. -/
  run : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry : BlockAllocation}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {b : β} {result : CertiLean.Runtime.Value},
    ghost.Route entry →
    (∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
      ⦃xs : List Value⦄,
      AllocationStateRelation ids reserved allocation state memory →
        MpzTied ghost entry allocation state memory → allocation.ArgumentsRelation arguments xs →
          Returned program runtime function xs memory (Returns ghost memory b)) →
    Is state b finalState result →
      ClightCallRunAt (MpzTied ghost entry) program runtime ids function (fun _ => True) arguments
        state finalState result
  /-- Every result has a step from every state. -/
  total : ∀ state b, ∃ finalState result, Is state b finalState result

/-- The word of a scalar of a kind. -/
theorem word_scalar (kind : Source.ScalarKind) (w : kind.Word) :
    kind.word? (kind.scalar w) = some w := by
  cases kind <;> rfl

instance {α : Type} [Word α] : Argument α where
  type := wordType (Word.kind α)
  Is _ a v := v = Word.source a
  Passed _ _ a x := x = Word.target a
  passed _ _ _ is related := by
    subst is
    exact Header.value_of_word? (kind := .word (Word.kind α)) (word_scalar _ _) related
  sample := by
    have value (kind : Source.ScalarKind) (w : kind.Word) :
        Sample.value (.scalar (kind.scalar w)) = Header.scalarValue kind w := by cases kind <;> rfl
    exact ⟨Word.some, _, rfl, rfl, fun program runtime => by
      rw [Word.source, value]
      exact word_casted _ _ program runtime _⟩

instance {β : Type} [Word β] : Outcome β where
  Is state b finalState result := finalState = state ∧ result = Word.source b
  Returns _ _ b _ v := v = Word.target b
  run := by
    rintro program runtime ids ghost entry function arguments state finalState b result route
      returns ⟨rfl, rfl⟩
    refine clightCallRunAt_of_returns (MpzTied.of_preservesExistingBlocks route.framed)
      (fun _ _ _ _ relation tied related => ?_) trivial
    obtain ⟨v, final, preserved, rfl, run⟩ := returns relation tied related
    exact ⟨_, final, preserved, fun later _ => Header.scalarValue_related later _ _, run⟩
  total state b := ⟨state, _, rfl, rfl⟩

instance {α : Type} [Natural α] : Argument α where
  type := objectPointer
  Is state a v := NatRep state (Natural.number a) v
  Passed ghost memory a x := ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    ghost.natOf later x = some (Natural.number a)
  passed route relation tied is related later preserved :=
    MpzGhost.natOf_of_natRep (tied_later route relation tied preserved).1 is related
  sample := ⟨Natural.zero, .tagged 0, by rw [Natural.number_zero]; exact Sample.natZero,
    by decide +kernel, fun _ _ => .cons rfl .nil⟩

instance {β : Type} [Natural β] : Outcome β where
  Is state b := CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
    (.nat (Natural.number b)) state
  Returns ghost memory b := ReturnsNat ghost memory (Natural.number b)
  run {_ _ _ _ _ _ _ _ _ _ _} route returns is := by
    refine NatArithRun.clightCallRunAt_ofLiteral
      (fun _ _ memory _ relation tied related => ?_)
      (MpzTied.of_preservesExistingBlocks route.framed)
      (fun _ _ allocates _ _ _ _ _ relation tied extension next preserved reading _ _ => by
        subst allocates
        exact NatArithRun.mpzTied_grows rfl relation tied extension next preserved reading)
      is trivial
    obtain ⟨v, final, preserved, ⟨reads, fresh⟩, run⟩ := returns relation tied related
    exact ⟨memory, relation, tied, .refl _ _, v, final, preserved, reads, fresh, run⟩
  total state b := Source.Model.natLiteral_exists state _

instance : Argument Int where
  type := objectPointer
  Is := IntRep
  Passed ghost memory i x := ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    ghost.intOf later x = some i
  passed route relation tied is related later preserved :=
    MpzGhost.intOf_of_intRep (tied_later route relation tied preserved).1 is related
  sample := ⟨0, .tagged 0, Sample.intZero, by decide +kernel, fun _ _ => .cons rfl .nil⟩

instance : Outcome Int where
  Is state i := IntResult state i
  Returns ghost memory i := ReturnsInt ghost memory i
  run {_ _ _ _ _ _ _ _ _ _ _} route returns is := by
    refine IntArithRun.clightCallRunAt_ofResult
      (fun _ _ memory _ relation tied related => ?_)
      (MpzTied.of_preservesExistingBlocks route.framed)
      (fun j _ allocates _ _ _ _ _ relation tied extension next preserved reading _ _ => by
        subst allocates
        exact NatArithRun.mpzTied_grows (object := Source.Model.intObject j) rfl relation tied
          extension next preserved reading) is trivial
    obtain ⟨v, final, preserved, ⟨reads, fresh⟩, run⟩ := returns relation tied related
    exact ⟨v, final, preserved, reads, fresh, run⟩
  total state i := IntResult.exists state i

/-! ## The steps -/

/-- The calls of a function of one argument. -/
def Step.unary {α β : Type} [Argument α] [Outcome β] (f : α → β) : Step :=
  fun arguments state finalState result =>
    ∃ a v, arguments = [v] ∧ Argument.Is state a v ∧ Outcome.Is state (f a) finalState result

/-- The calls of a function of one argument and a proof about it, whose run-time value the C
function does not take. -/
def Step.guarded {α β : Type} [Argument α] [Outcome β] {P : α → Prop} (f : ∀ a, P a → β) : Step :=
  fun arguments state finalState result =>
    ∃ a v proof, ∃ h : P a, arguments = [v, proof] ∧ Argument.Is state a v ∧
      Outcome.Is state (f a h) finalState result

/-! ## The claims from the calls -/

/-- What a call of the function of `code` from `memory` may use: the program has the code, the
runtime has the data layers and the contracts, and the outcomes of the contracts exist in every
later memory. -/
structure Setting (code : Code) (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost) (memory : Memory.State) :
    Prop where
  within : code.In program
  framed : ghost.Framed
  data : DataRuntimeIncludes runtime program ids
  contracts : ContractLayer.IncludesOf code.contracts runtime ghost
  ready : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
    Contract.Satisfiable ghost later

/-- The facts about a code that need no run: its names are distinct, its fields are those of
`lean.h`, and no contract is about the C function itself. -/
structure Code.Sound (code : Code) : Prop where
  names : (code.definitions.map Prod.fst).Nodup
  placed : code.placed = true
  foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol

variable {code : Code}

/-- The facts do not depend on the arguments that the C function does not take. -/
theorem Code.Sound.drop (sound : code.Sound) (dropped : List Bool) :
    { code with dropped := dropped }.Sound where
  names := sound.names
  placed := by
    have fields : { code with dropped := dropped }.fields = code.fields := rfl
    have sizes : { code with dropped := dropped }.sizes = code.sizes := rfl
    have placed := sound.placed
    unfold Code.placed at placed ⊢
    rw [fields, sizes]
    exact placed
  foreign := sound.foreign

/-- The setting of a call in a program of the claim. -/
theorem setting_of {program : CheckedProgram} (within : code.In program)
    {ids : ProjectionHeaderClight.Identifiers} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {entry : BlockAllocation} (route : ghost.Route entry)
    (data : DataRuntimeIncludes runtime program ids)
    (contracts : ContractLayer.IncludesOf code.contracts runtime ghost)
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory) :
    Setting code program runtime ids ghost memory :=
  ⟨within, route.framed, data, contracts, fun _ preserved =>
    (tied_later route relation tied preserved).2⟩

/-- The claim of a function of one argument. -/
theorem refines_unary {α β : Type} [Argument α] [Outcome β] {f : α → β} (sound : code.Sound)
    (dropped : code.dropped = [])
    (types : code.function.parameters.map Prod.snd = [Argument.type α])
    (returns : ∀ {program runtime ids ghost memory}, Setting code program runtime ids ghost memory →
      ∀ {a : α} {x : Value}, Argument.Passed ghost memory a x →
        Returned program runtime code.function [x] memory (Outcome.Returns ghost memory (f a))) :
    Refines (Step.unary f) MpzTied code where
  run := by
    rintro program within ids runtime ghost entry route data contracts _ state finalState result
      ⟨a, v, rfl, is, step⟩
    rw [dropped]
    refine Outcome.run route (fun _ _ _ _ relation tied related => ?_) step
    cases related with
    | cons relatedHead relatedTail =>
      cases relatedTail
      exact returns (setting_of within route data contracts relation tied)
        (Argument.passed route relation tied is relatedHead)
  foreign := sound.foreign
  covered := by
    obtain ⟨a, v, is, shown, casted⟩ := Argument.sample (α := α)
    obtain ⟨finalState, result, step⟩ := Outcome.total Sample.state (f a)
    refine Sample.covers sound.names sound.placed Sample.mpzTied
      ⟨[v], finalState, result, ⟨a, v, rfl, is, step⟩, ?_⟩
    unfold Sample.Passed
    rw [dropped, types]
    exact ⟨by simpa [presentBy] using shown, casted⟩

/-- The claim of a function of one argument and a proof about it, which the C function does not
take. -/
theorem refines_guarded {α β : Type} [Argument α] [Outcome β] {P : α → Prop} {f : ∀ a, P a → β}
    (sound : code.Sound) (types : code.function.parameters.map Prod.snd = [Argument.type α])
    (inhabited : ∃ a v, P a ∧ Argument.Is Sample.state a v ∧ Sample.Passes (Argument.type α) v)
    (returns : ∀ {program runtime ids ghost memory}, Setting code program runtime ids ghost memory →
      ∀ {a : α} (h : P a) {x : Value}, Argument.Passed ghost memory a x →
        Returned program runtime code.function [x] memory (Outcome.Returns ghost memory (f a h))) :
    Refines (Step.guarded f) MpzTied { code with dropped := [false, true] } where
  run := by
    rintro program within ids runtime ghost entry route data contracts _ state finalState result
      ⟨a, v, proof, h, rfl, is, step⟩
    refine Outcome.run route (fun _ _ _ _ relation tied related => ?_) step
    cases related with
    | cons relatedHead relatedTail =>
      cases relatedTail
      exact returns (setting_of (code := code)
        ⟨within.nodup, within.defines, within.offsets, within.sizes⟩ route data contracts
        relation tied) h (Argument.passed route relation tied is relatedHead)
  foreign := sound.foreign
  covered := by
    obtain ⟨a, v, h, is, shown, casted⟩ := inhabited
    obtain ⟨finalState, result, step⟩ := Outcome.total Sample.state (f a h)
    refine Sample.covers sound.names (sound.drop _).placed Sample.mpzTied
      ⟨[v, .erased], finalState, result, ⟨a, v, .erased, h, rfl, is, step⟩, ?_⟩
    unfold Sample.Passed
    show (List.all [v] Sample.shown = true) ∧ _
    rw [types]
    exact ⟨by simpa using shown, casted⟩

end CertiLean.Tactic.Header.Inline
