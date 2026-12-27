/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.ReplayApply

import all CertiLean.Contract.ReplayHeap
import all CertiLean.EndToEnd.ReplayApply
import all CertiLean.EndToEnd.ReplayLiteral
import all CertiLean.EndToEnd.ReplayNat

/-!
# Completeness of reference-count replay

Every call of the reference-count layer has a finite worklist bound for
both the heap and application checkers. The proof follows the runtime
derivation, including shared counts, tagged fields and mixed deletion queues.
-/

public section

namespace CertiLean.EndToEnd.Replay
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime (SpecialTag)

/-- Count decoding recovers the signed value represented by the header word. -/
theorem countAt?_complete {memory : Memory.State} {block : Block} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc) : countAt? memory block = some rc := by
  unfold DecRef.CountAt at count
  rw [countAt?, count]
  rfl

/-- A bounded header field survives the conversion through a 32-bit word. -/
theorem headerField?_complete {memory : Memory.State} {block : Block} {position width value : Nat}
    (read : Memory.dereference ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned position width) (.int (UInt32.ofNat value)))
    (fit : value < UInt32.size) : headerField? memory block position width = some value := by
  unfold Memory.dereference at read
  simp only [headerField?, read, UInt32.toNat_ofNat_of_lt' fit]

/-- Every constructor free replays with the same final memory. The tag bound
also guarantees that reading the tag as a word loses no information. -/
theorem free_complete {m m' : Memory.State} {b : Block}
    (h : ConstructorFree m b m') : free m b = some ⟨m', h⟩ := by
  cases h with
  | intro read fit freed =>
    have tag := headerField?_complete read (Nat.lt_of_le_of_lt fit (by decide))
    simp only [free, Option.attach_eq_some _ ⟨_, tag⟩, Option.bind_eq_bind, Option.bind_some,
      dite_eq_left fit, Option.attach_eq_some _ ⟨_, freed⟩]
    rfl

open CertiLean.Runtime.RcModel in
/-- Every count increment replays with the same final memory. An unchanged
count may be stored or left in place, with identical effects by functionality. -/
theorem increment_complete {m m' : Memory.State} {b : Block} {n : Nat}
    (h : IncrementMemory m b (USize.ofNat n) m') : increment m b n = some ⟨m', h⟩ := by
  obtain ⟨rc, read, effect⟩ := id h
  have eq : (if n ≤ 0x10000 then
      if isSt rc then rc + (UInt32.ofNat n).toInt32
      else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then rc - (UInt32.ofNat n).toInt32
      else rc
    else incRefN rc (USize.ofNat n)) = incRefN rc (USize.ofNat n) := by
    split
    · exact (incRefN_ofNat rc (by assumption)).symm
    · rfl
  simp only [increment, Option.attach_eq_some _ ⟨_, countAt?_complete read⟩,
    Option.bind_eq_bind, Option.bind_some, eq]
  split
  · rename_i same
    have unchanged : IncrementMemory m b (USize.ofNat n) m := ⟨rc, read, .inr ⟨same, rfl⟩⟩
    cases IncrementMemory.functional unchanged h
    rfl
  · rename_i different
    have store := effect.resolve_right (fun same => different same.1)
    rw [← eq] at store
    rw [Option.attach_eq_some _ ⟨_, store⟩]
    rfl

/-- Each semantic field drop selects the same count branch, store and
worklist update in the executable checker. -/
theorem fieldDrop?_complete {memory later : Memory.State} {todo laterTodo : List Block}
    {field : Value} (step : FieldDrop memory todo field later laterTodo) :
    fieldDrop? memory todo field = some (later, laterTodo) := by
  cases step with
  | scalar odd => simp [fieldDrop?, odd]
  | shared count above store =>
    simp only [fieldDrop?, ↓reduceIte, countAt?_complete count, Int32.not_le.mp above, store, Option.map_some]
  | last count => simp [fieldDrop?, countAt?_complete count]
  | neverFreed count notAbove notOne frozen =>
    simp only [fieldDrop?, ↓reduceIte, countAt?_complete count, notAbove, notOne, frozen]
  | threaded count notAbove notOne live notLast store =>
    simp only [fieldDrop?, ↓reduceIte, countAt?_complete count, notAbove, notOne,
      UInt32.not_le.mpr live, notLast, store, Option.map_some]
  | threadedLast count =>
    simp only [fieldDrop?, ↓reduceIte, countAt?_complete count,
      (by decide : ¬ (1 : Int32) < -1), (by decide : (-1 : Int32) ≠ 1),
      (by decide : ¬ (-1 : Int32).toUInt32 ≤
        CertiLean.Runtime.RcModel.LEAN_RC_STICKY_DROP.toUInt32)]

/-- Walk the fields in order, carrying the exact memory and worklist left
by each drop into the next read. -/
theorem fieldDrops?_complete {block : Block} {index count : Nat} {memory later : Memory.State}
    {todo laterTodo : List Block} (steps : FieldDrops block index count memory todo later laterTodo) :
    fieldDrops? block index count memory todo = some (later, laterTodo) := by
  induction steps with
  | done => rfl
  | next read fresh drop _ ih =>
    simp only [fieldDrops?, read, fresh, ite_true, fieldDrop?_complete drop, ih]

/-- Skip the null words and walk the others in order. No field drop starts at a null word, so the
checker takes the branch of the derivation. -/
theorem nullableDrops?_complete {block : Block} {words : List Nat} {memory later : Memory.State}
    {todo laterTodo : List Block}
    (steps : NullableDrops block words memory todo later laterTodo) :
    nullableDrops? block words memory todo = some (later, laterTodo) := by
  induction steps with
  | done => rfl
  | null read _ ih => simp only [nullableDrops?, read, ite_true, ih]
  | drop first _ ih =>
    simp only [nullableDrops?, first.not_null, ite_false, fieldDrops?_complete first, ih]

/-- Recover both header fields, replay the child drops and free the
constructor in the resulting memory. -/
theorem constructorRelease?_complete {memory finalMemory : Memory.State} {block : Block}
    {todo laterTodo : List Block} (step : ConstructorRelease memory block todo finalMemory laterTodo) :
    constructorRelease? memory block todo = some (finalMemory, laterTodo) := by
  cases step with
  | intro tagRead tagFit otherRead otherFit drops freed =>
    have fit := Nat.lt_of_le_of_lt tagFit (by decide : RuntimeLimits.lean64.maxCtorTag < UInt32.size)
    simp [constructorRelease?, headerField?_complete tagRead fit,
      headerField?_complete otherRead otherFit, tagFit, fieldDrops?_complete drops, freed]

/-- A finite deletion derivation supplies one fuel bound for the whole worklist.
The loop visits pending children in exactly the order prescribed by the runtime. -/
theorem cascade_complete {m m' : Memory.State} {todo : List Block} (h : Cascade m todo m') :
    ∃ bound, ∀ n ≥ bound, cascade n m todo = some ⟨m', h⟩ := by
  induction h with
  | done => exact ⟨0, fun _ _ => by rw [cascade]⟩
  | next step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    have executed := constructorRelease?_complete step
    cases step with
    | @intro tag _ _ _ _ read fits _ _ _ _ =>
      have small : tag < UInt32.size := Nat.lt_of_le_of_lt fits (by decide)
      have notSpecial : ∀ kind : SpecialTag, tag ≠ kind.encode := fun kind eq =>
        absurd (eq ▸ fits : kind.encode ≤ RuntimeLimits.lean64.maxCtorTag)
          (by cases kind <;> decide)
      have notCell : cellWords? tag = none := by
        rw [cellWords?, dite_eq_right (notSpecial .thunk), dite_eq_right (notSpecial .ref)]
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read small⟩]
      simp only [bind, Option.bind, dite_eq_right (notSpecial .closure),
        dite_eq_right (notSpecial .array), notCell,
        ite_eq_left fits, Option.attach_eq_some _ ⟨_, executed⟩, ok n (by omega)]
      rfl
  | mpz step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    cases step with
    | intro read freed =>
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read (by decide)⟩]
      simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, freed⟩, ok n (by omega)]
      rfl
  | scalar step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    cases step with
    | intro kind read sized freed =>
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rcases kind with rfl | rfl | rfl <;>
        rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read (by decide)⟩] <;>
        simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, freed⟩, ok n (by omega),
          dite_eq_left sized] <;>
        rfl
  | closure step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    cases step with
    | intro read fixed fit fields freed =>
      have drops := fieldDrops?_complete fields
      rw [← UInt32.toNat_ofNat_of_lt' fit] at drops
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read (by decide)⟩]
      simp only [bind, Option.bind, dite_true, Option.attach_eq_some _ ⟨_, fixed⟩,
        Option.attach_eq_some _ ⟨_, drops⟩,
        Option.attach_eq_some _ ⟨_, freed⟩, ok n (by omega)]
      rfl
  | array step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    cases step with
    | intro read size fields sized freed =>
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read (by decide)⟩]
      simp only [bind, Option.bind, Option.attach_eq_some _ ⟨_, size⟩,
        Option.attach_eq_some _ ⟨_, fieldDrops?_complete fields⟩, dite_eq_left sized,
        Option.attach_eq_some _ ⟨_, freed⟩, ok n (by omega)]
      rfl
  | cell step _ ih =>
    obtain ⟨bound, ok⟩ := ih
    cases step with
    | @intro kind words _ _ _ slots read drops freed =>
      have dropped := nullableDrops?_complete drops
      obtain ⟨cell, found⟩ : ∃ cell, cellWords? (SpecialTag.encode kind) = some ⟨words, cell⟩ := by
        cases kind <;> cases slots <;> exact ⟨_, rfl⟩
      have notClosure : SpecialTag.encode kind ≠ SpecialTag.encode .closure := by
        cases kind <;> cases slots <;> decide
      have notArray : SpecialTag.encode kind ≠ SpecialTag.encode .array := by
        cases kind <;> cases slots <;> decide
      have small : SpecialTag.encode kind < UInt32.size := by
        cases kind <;> cases slots <;> decide
      refine ⟨bound + 1, ?_⟩
      rintro (_ | n) ge
      · omega
      rw [cascade, Option.attach_eq_some _ ⟨_, headerField?_complete read small⟩]
      simp only [bind, Option.bind, dite_eq_right notClosure, dite_eq_right notArray, found,
        Option.attach_eq_some _ ⟨_, dropped⟩, Option.attach_eq_some _ ⟨_, freed⟩, ok n (by omega)]
      rfl

/-- Once a cold release reaches zero, only the deletion worklist needs fuel.
Retaining an object or updating its shared count succeeds at any budget. -/
theorem cold_complete {m m' : Memory.State} {b : Block} {rc : Int32}
    (count : DecRef.CountAt m b Offset.zero rc) (h : ColdRelease m b m') :
    ∃ bound, ∀ n ≥ bound, cold n m b rc count = some ⟨m', h⟩ := by
  cases h with
  | retained read keep =>
    cases DecRef.CountAt.unique count read
    refine ⟨0, fun n _ => ?_⟩
    rw [cold]
    split <;> rename_i eq <;> rw [keep] at eq <;> cases eq
    rw [dite_eq_left rfl]
    rfl
  | counted read update different write =>
    cases DecRef.CountAt.unique count read
    refine ⟨0, fun n _ => ?_⟩
    rw [cold]
    split <;> rename_i eq <;> rw [update] at eq <;> cases eq
    rw [dite_eq_right different, Option.attach_eq_some _ ⟨_, write⟩]
    rfl
  | released read zero cascade =>
    cases DecRef.CountAt.unique count read
    obtain ⟨bound, ok⟩ := cascade_complete cascade
    refine ⟨bound, fun n large => ?_⟩
    rw [cold]
    split <;> rename_i eq <;> rw [zero] at eq <;> cases eq
    rw [ok n large]
    rfl

/-- A semantic decrement always replays to exactly the stated memory, including
persistent objects, shared objects and recursively freed children. -/
theorem release_complete {m m' : Memory.State} {b : Block}
    (h : DecRefRuntimeLayer.Release m b m') :
    ∃ bound, ∀ n ≥ bound, release n m b = some ⟨m', h⟩ := by
  cases h with
  | decrement read above write =>
    refine ⟨0, fun n _ => ?_⟩
    simp only [release, Option.attach_eq_some _ ⟨_, countAt?_complete read⟩, bind, Option.bind,
      dite_eq_left (Int32.not_le.mp above), Option.attach_eq_some _ ⟨_, write⟩]
    rfl
  | persistent read =>
    refine ⟨0, fun n _ => ?_⟩
    rw [release, Option.attach_eq_some _ ⟨_, countAt?_complete read⟩]
    rfl
  | cold read small nonzero step =>
    obtain ⟨bound, ok⟩ := cold_complete read step
    refine ⟨bound, fun n large => ?_⟩
    simp only [release, Option.attach_eq_some _ ⟨_, countAt?_complete read⟩, bind, Option.bind,
      dite_eq_right small, dite_eq_right nonzero, ok n large]
    rfl

/-- Read a semantic known-count release as a field traversal, preserving the
intermediate memory of each child release. This is the converse of `Fields.known`. -/
theorem Fields.of_known {b i n m m'} (h : KnownDrops b i n m m') :
    Fields DecRefRuntimeLayer.Release b i n m m' := by
  induction h with
  | done => exact .done
  | scalar read odd _ ih => exact .scalar read odd ih
  | heap read dec _ ih => exact .heap read dec ih

/-- Replay a semantic field traversal once every child release has enough fuel.
Each invocation of `step` receives the same fuel. The maximum of the individual
bounds therefore suffices, even when later child reads depend on earlier stores. -/
theorem Fields.drops_complete {drop : Drop} {b i n m m'} (h : Fields drop b i n m m')
    (step : Nat → ∀ m b, Option {m' // drop m b m'})
    (complete : ∀ {m b m'} (dec : drop m b m'),
      ∃ bound : Nat, ∀ fuel ≥ bound, step fuel m b = some ⟨m', dec⟩) :
    ∃ bound : Nat, ∀ fuel ≥ bound, drops (step fuel) b i m n = some ⟨m', h⟩ := by
  induction h with
  | done => exact ⟨0, fun _ _ => rfl⟩
  | scalar read odd rest ih =>
    obtain ⟨bound, replay⟩ := ih
    refine ⟨bound, fun fuel enough => ?_⟩
    rw [drops, Option.attach_eq_some _ ⟨_, read⟩]
    simp only [Option.bind_eq_bind, Option.bind_some, dite_eq_left odd, replay fuel enough]
    rfl
  | heap read dec rest ih =>
    obtain ⟨child, run⟩ := complete dec
    obtain ⟨tail, replay⟩ := ih
    refine ⟨max child tail, fun fuel enough => ?_⟩
    have first := Nat.le_trans (Nat.le_max_left child tail) enough
    have later := Nat.le_trans (Nat.le_max_right child tail) enough
    rw [drops, Option.attach_eq_some _ ⟨_, read⟩]
    simp only [Option.bind_eq_bind, Option.bind_some, run fuel first, replay fuel later]
    rfl

/-- Every reference-count rule can be replayed by the heap dispatcher once
the deletion worklist has enough fuel. The result carries its own effect
certificate, so it agrees with every semantic outcome of that call. -/
theorem heap_refCount_complete (p : CheckedProgram) {base : Runtime.Interface}
    {ef vs m t v m'} (call : RefCountRuntimeLayer.Call base ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (heap p n ef vs m).isSome = true := by
  cases call with
  | taggedInc odd | taggedIncN odd | taggedDel odd | taggedDec odd =>
    refine ⟨0, fun n _ => ?_⟩
    rw [heap]
    simp only [dite_eq_left odd]
    rfl
  | heapInc which inc =>
    have ok := increment_complete (n := 1) inc
    refine ⟨0, fun n _ => ?_⟩
    rcases which with rfl | rfl <;> rw [heap] <;> simp only [ok] <;> rfl
  | @heapIncN _ _ _ _ amount which inc =>
    have ok := increment_complete (n := amount.toNat) (by rw [USize.ofNat_uInt64ToNat]; exact inc)
    refine ⟨0, fun n _ => ?_⟩
    rw [heap]
    simp only [dite_eq_left which, dite_true, ok]
    rfl
  | heapDel h =>
    refine ⟨0, fun n _ => ?_⟩
    rw [heap]
    simp only [free_complete h]
    rfl
  | heapDec which h =>
    obtain ⟨bound, ok⟩ := release_complete h
    refine ⟨bound, fun n large => ?_⟩
    rcases which with rfl | rfl <;> rw [heap] <;> simp only [ok n large] <;> rfl
  | @decRefCold m _ b h =>
    have count : ∃ rc, DecRef.CountAt m b Offset.zero rc := by
      cases h with
      | retained read _ | counted read _ _ _ | released read _ _ => exact ⟨_, read⟩
    obtain ⟨rc, read⟩ := count
    obtain ⟨bound, ok⟩ := cold_complete read h
    refine ⟨bound, fun n large => ?_⟩
    rw [heap]
    simp only [Option.attach_eq_some _ ⟨_, countAt?_complete read⟩, bind, Option.bind, ok n large]
    rfl
  | heapDecKnownShared read notOne h =>
    obtain ⟨bound, ok⟩ := release_complete h
    refine ⟨bound, fun n large => ?_⟩
    rw [heap]
    simp only [Option.attach_eq_some _ ⟨_, countAt?_complete read⟩, bind, Option.bind,
      dite_eq_right notOne, ok n large]
    rfl
  | heapDecKnownExclusive read fields hf =>
    obtain ⟨bound, ok⟩ := (Fields.of_known fields).drops_complete release release_complete
    refine ⟨bound, fun n large => ?_⟩
    rw [heap]
    simp only [Option.attach_eq_some _ ⟨_, countAt?_complete read⟩, bind, Option.bind,
      dite_true, ok n large, free_complete hf]
    rfl

/-- Reference counting is never intercepted by literal, application or
one-time initialization handlers. The heap certificate and its budget
therefore suffice for cached replay as well. -/
theorem applications_refCount_complete (p : CheckedProgram) {base : Runtime.Interface}
    {ef vs m t v m'} (call : RefCountRuntimeLayer.Call base ef vs m t v m') :
    ∃ bound, ∀ n ≥ bound, (applications p n ef vs m).isSome = true := by
  obtain ⟨bound, ok⟩ := heap_refCount_complete p call
  refine ⟨bound, fun n large => ?_⟩
  have checked := ok n large
  cases call with
  | heapInc which _ | heapIncN which _ | heapDec which _ =>
    rcases which with rfl | rfl <;>
      exact applications_of_literals rfl (by decide) (literals_of_heap rfl checked)
  | _ => exact applications_of_literals rfl (by decide) (literals_of_heap rfl checked)
end CertiLean.EndToEnd.Replay
