module

public import CertiLean.EndToEnd.Closing.Route.CellCount
public import CertiLean.EndToEnd.Closing.Route.CellTable

/-! # Pushing onto a previously published array -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.Runtime CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule pushCapacity)

/-- Check every element before sharing the array contents with a new allocation. -/
def frozen (s : State) : Value → Bool
  | .tagged _ => true
  | .heap a => (s.heap a).any fun o => match o.header.references with
    | .uncounted => true
    | _ => false
  | _ => false

/-- Retaining a list of persistent objects leaves the source heap unchanged. -/
theorem frozen_increments {s : State} {xs : List Value} (h : xs.all (frozen s) = true) :
    Increments xs s s := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [List.all_cons] at h
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp h
    refine .cons (retain_sound ?_) (ih rest)
    cases x with
    | scalar => contradiction
    | tagged => rfl
    | heap a =>
      unfold frozen at ok
      cases found : s.heap a with
      | none => simp [found] at ok
      | some o =>
        cases refs : o.header.references <;> simp [found, refs, retain] at ok ⊢

/-- Copy a persistent array of persistent elements under either capacity rule.
The source increments and the release of the original keep the heap. -/
theorem copyFrozen {s : State} {a : Address} {o : HeapObject} {old : Nat} {xs : List Value}
    {rule : CopyRule} (found : s.heap a = some o) (refs : o.header.references = .uncounted)
    (payload : o.payload = .array xs.length old xs)
    (fits : CapacityFits (rule.capacity xs.length old)) (shared : xs.all (frozen s) = true) :
    CopiesArray rule a s (s.allocate (arrayObject (rule.capacity xs.length old) xs)).1 s.next := by
  have drop : DecrementNonfinal (.heap a) true false none s s := by
    have same : o.header.references.decrementNonfinal = some o.header.references := by
      rw [refs]; rfl
    have run : DecrementNonfinal (.heap a) true false none s _ := .heap found same
    rwa [State.replaceObject_withReferences_self found] at run
  have many : o.header.references ≠ .singleThreaded 1 := by rw [refs]; nofun
  exact ⟨o, old, xs, s, found, payload, fun eq => absurd eq many, fits,
    .shared found many (frozen_increments shared) drop, rfl⟩

/-- Copy an uncounted array, then write the new slot in the exclusive copy. -/
def copyPush (s : State) (a : Address) (v : Value) : Option (State × Value) := do
  let o ← s.heap a
  let .uncounted := o.header.references | none
  let .array n old xs := o.payload | none
  let cap := pushCapacity n old
  if n = xs.length ∧ 24 + 8 * cap < 2 ^ 64 ∧ n < cap ∧
      xs.all (frozen s) = true ∧ objectSlot v = true then
    let copy := arrayObject cap xs
    let middle := (s.allocate copy).1
    some (middle.replaceObject s.next { copy with payload := .array (n + 1) cap (xs ++ [v]) },
      .heap s.next)
  else none

/-- The old array and its elements survive the counted copy and the subsequent append. -/
theorem copyPush_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address}
    {v r : Value}
    (ty : Value) (h : copyPush s a v = some (t, r)) :
    (p.withTables gives).call ``Array.push [ty, .heap a, v] s t r := by
  obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i refs
  split at step <;> try contradiction
  rename_i n old xs payload
  dsimp only at step
  split at step <;> try contradiction
  rename_i ok
  obtain ⟨rfl, fits, room, shared, valid⟩ := ok
  cases step
  have copied := copyFrozen (rule := .push) found refs payload fits shared
  refine .inl (.inl (.inl (.inr ⟨ArrayOp.push, rfl, .inr (.inr
    ⟨ty, a, [v], _, _, rfl, copied, ty, _, _, v, xs.length, _, xs, rfl,
      State.allocate_lookup _ _, rfl, rfl, room, ?_, rfl, rfl⟩)⟩)))
  cases v <;> first | trivial | contradiction


/-- Append one byte to a published buffer by allocating the runtime's copy. -/
def copyByte (s : State) (a : Address) (b : UInt8) : Option (State × Value) := do
  let o ← s.heap a
  let .uncounted := o.header.references | none
  let .scalarArray 1 n c ys := o.payload | none
  let edit : ByteWriteOp.Edit Address := .push b
  let cap := edit.capacity c ys
  if o.header.other = 1 ∧ n = ys.length ∧
      CertiLean.Source.Claim.arrayDataOffset + cap < UInt64.size then
    some (s.allocate (ByteWriteOp.buffer cap (edit.result ys)))
  else none

/-- Copying a persistent buffer consumes its reference without changing the old block. -/
theorem copyByte_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address}
    {b : UInt8} {v : Value}
    (h : copyByte s a b = some (t, v)) :
    (p.withTables gives).call ``ByteArray.push [.heap a, .scalar (.uint8 b)] s t v := by
  obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i refs
  split at step <;> try contradiction
  rename_i n c ys payload
  dsimp only at step
  split at step <;> try contradiction
  rename_i ok
  obtain ⟨other, rfl, fits⟩ := ok
  cases step
  have kept : dropOne s true (.heap a) = some s := by
    rw [dropOne, release]
    simp [found, refs, release]
  exact .inr ⟨.fixed .writes, ByteWriteOp.push, rfl, .push b, a, o, ys, c,
    rfl, rfl, found, other, payload, trivial,
    .copy rfl trivial (.inl (by rw [refs]; rfl)) fits (dropOne_sound kept)⟩

end CertiLean.EndToEnd.CellReplay
