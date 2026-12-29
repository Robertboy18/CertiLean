/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.FieldEquality
public import CertiLean.EndToEnd.Evaluation.ForwardingTest

/-!
# The caller for a sequence of field equalities

The compiler emits all getters for the first argument, all getters for
the second, and the comparisons in short-circuit order. Check this entire
function and prove termination for every pair of represented inputs.
-/

@[expose] public section

namespace CertiLean.EmitC.FieldEquality

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)

local notation "byte" => ScalarClight.uint8Type
local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- Read the local names for a comparison from the actual generated function.
The caller check verifies all uses, including field order and helper names. -/
def column (fn : Clight.Function) (n i field : Nat) (k : NumericField.Kind)
    (target : Clight.Ident) (ids : NatCompareClight.Identifiers) : Option Column := do
  let localPair (j : Nat) := do
    let (tmp, _) ← fn.temporaries.reverse[j]?
    let (dst, _) ← fn.variables[j]?
    return (tmp, dst)
  let (a, x) ← localPair i
  let (b, y) ← localPair (n + i)
  let (t, z) ← localPair (n + n + i)
  if h : field < 255 then
    let index : Fin 256 := ⟨field, Nat.lt_succ_of_lt h⟩
    return ⟨⟨a, x, index⟩, ⟨b, y, index⟩, ⟨target, t, z⟩, k, ids⟩
  none

/-- Two object parameters and the sequence of comparisons on their fields. -/
structure Layout where
  x : Clight.Ident
  y : Clight.Ident
  start : Clight.Ident
  columns : List Column

/-- Read the names of the two arguments and the entry label. -/
def inspect (fn : Clight.Function) (cs : List Column) : Option Layout := do
  let [(x, _), (y, _)] := fn.parameters | none
  let .label start _ := fn.body | none
  return ⟨x, y, start, cs⟩

/-- The parameter read by the first sequence of getters. -/
def Layout.first (l : Layout) : Keep.Layout := ⟨[], l.x, [(l.y, object)], l.start, true⟩

/-- The parameter read by the second sequence of getters. -/
def Layout.second (l : Layout) : Keep.Layout := ⟨[(l.x, object)], l.y, [], l.start, true⟩

/-- The full function, with all temporaries in reverse order of emission. -/
def Layout.function (l : Layout) : Clight.Function :=
  let left := l.columns.map Column.first
  let right := l.columns.map Column.second
  let slots := left ++ right
  { returnType := byte
    callingConvention := Clight.defaultCallingConvention
    parameters := [(l.x, object), (l.y, object)]
    variables := slots.map (fun s => (s.dst, object)) ++ l.columns.map (fun c => (c.test.dst, byte))
    temporaries := (slots.map (fun s => (s.tmp, object)) ++
      l.columns.map (fun c => (c.test.tmp, byte))).reverse
    body := .label l.start (NumberSlots.setup l.first
      (NumberSlots.setup l.second (statement l.columns) right) left) }

/-- Both getter groups write to declared object locals. -/
theorem Layout.firstLocal (l : Layout) : ∀ s ∈ l.columns.map Column.first,
    (s.dst, object) ∈ l.function.parameters ++ l.function.variables := by
  intro s h
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_append_left _ h)))

/-- Every right-hand field has its own declared local. -/
theorem Layout.secondLocal (l : Layout) : ∀ s ∈ l.columns.map Column.second,
    (s.dst, object) ∈ l.function.parameters ++ l.function.variables := by
  intro s h
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_append_right _ h)))

/-- Each side uses distinct field positions. This keeps the input
representation inhabited for arbitrary choices of its payloads. -/
def Distinct (cs : List Column) : Prop :=
  ((cs.map Column.first).map Slot.field).Nodup ∧
  ((cs.map Column.second).map Slot.field).Nodup

/-- A conjunction with one independently checked helper slice per comparison. -/
def AllValid (p : CheckedProgram) (fn : Clight.Function) : List Column → Prop
  | [] => True
  | c :: cs => Valid p fn c ∧ AllValid p fn cs

private theorem AllValid.get {p : CheckedProgram} {fn : Clight.Function} {cs : List Column}
    (h : AllValid p fn cs) : ∀ c ∈ cs, Valid p fn c := by
  induction cs with
  | nil => exact fun _ mem => nomatch mem
  | cons c cs ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h.1
    · exact ih h.2 d tail

/-- Check both projection sequences and the actual comparison callees. -/
structure Checked (i : Closing.Input) (l : Layout) (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function
  distinct : ((l.function.parameters ++ l.function.variables).map Prod.fst).Nodup
  inline : i.inlineClosure = true
  getter : getField ∉ (l.function.parameters ++ l.function.variables).map Prod.fst
  slots : Distinct l.columns
  first : NumberSlots.Valid l.function l.first (l.columns.map Column.first)
  second : NumberSlots.Valid l.function l.second (l.columns.map Column.second)
  arg : l.y ∉ (l.columns.map Column.first).map Slot.dst
  apart : ∀ s ∈ l.columns.map Column.first, s.dst ∉ (l.columns.map Column.second).map Slot.dst
  nonempty : l.columns.isEmpty = false
  valid : AllValid i.program l.function l.columns
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: (fs ++ NumericField.helpers)) = true

/-- Every represented pair of arguments, allowing even the two parents
to alias when the selected words meet both representation conditions. -/
def inputs (p : CheckedProgram) (rt : Interface) (items : List Item)
    (slots : Distinct (items.map Item.column)) : Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ x y, call.arguments = [.pointer x .zero, .pointer y .zero] ∧
    NumberSlots.Placed (items.map Item.first) call.memory x ∧
    NumberSlots.Placed (items.map Item.second) call.memory y
  covers _ := by
    obtain ⟨m, x, _, first⟩ := NumberSlots.place Memory.empty (fs := items.map Item.first)
      (by simpa only [List.map_map, Function.comp_def, Item.first] using slots.1)
    obtain ⟨t, y, ext, second⟩ := NumberSlots.place m (fs := items.map Item.second)
      (by simpa only [List.map_map, Function.comp_def, Item.second] using slots.2)
    exact ⟨⟨[.pointer x .zero, .pointer y .zero], t, .stop⟩, x, y, rfl,
      first.preserved ext, second⟩

/-- The Boolean result of the source comparison in the generated runtime. -/
def Computes (i : Closing.Input) (items : List Item) (slots : Distinct (items.map Item.column))
    (result : Bool) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt items slots).atCalls fun _ _ h => h)
    (BinaryTest.answer.outputs i.program rt) (fun _ => result)

/-- Run the worker without changing any earlier block, including those of
a forwarding caller. -/
theorem execute {i : Closing.Input} {l : Layout} {fs : List Clight.Ident}
    (ok : Checked i l fs) (items : List Item) (same : items.map Item.column = l.columns)
    (result : Bool) (eqn : items.all Item.same = result)
    {x y : Block} {m : Memory.State}
    (left : NumberSlots.Placed (items.map Item.first) m x)
    (right : NumberSlots.Placed (items.map Item.second) m y) :
    ForwardingTest.Run i [.pointer x .zero, .pointer y .zero] m result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have a : (items.map Item.first).map NumberSlots.Field.slot = l.columns.map Column.first := by
    rw [← same]
    simp only [List.map_map, Function.comp_def, Item.first]
  have b : (items.map Item.second).map NumberSlots.Field.slot = l.columns.map Column.second := by
    rw [← same]
    simp only [List.map_map, Function.comp_def, Item.second]
  have ne : items ≠ [] := by
    intro empty
    have nonempty := ok.nonempty
    rw [← same, empty] at nonempty
    contradiction
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  unfold ForwardingTest.Run ForwardingTest.RunWith
  rw [ok.shape]
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt l.function
    [.pointer x .zero, .pointer y .zero] m ok.distinct
    (by
      intro param member
      rcases List.mem_cons.mp member with rfl | h
      · exact byValueType_of_byValue rfl
      obtain rfl := List.mem_singleton.mp h
      exact byValueType_of_byValue rfl)
    rfl
  have first := initialRead entry
    (Keep.middle (model := clightModel p rt) (before := []) (front := []) rfl
      l.x (.pointer x .zero) [(l.y, object)] [.pointer y .zero]) (fun _ => rfl)
  have second := initialRead entry
    (Keep.middle (model := clightModel p rt) (before := [(l.x, object)]) (front := [.pointer x .zero])
      rfl l.y (.pointer y .zero) [] []) (fun _ => rfl)
  let tail := NumberSlots.setup l.second (statement l.columns) (l.columns.map Column.second)
  obtain ⟨_, mid, active, xs, keep, _, run⟩ := NumberSlots.prepare
    (arg := l.first) (rest := tail) ok.inline ok.getter
    (a.symm ▸ ok.first) left entry (.ofEntry entry) first ts
  have second' := keep (by rw [a]; exact ok.arg) second
  obtain ⟨stored, latest, frame, ys, move, _, next⟩ := NumberSlots.prepare
    (arg := l.second) (rest := statement l.columns) ok.inline ok.getter
    (b.symm ▸ ok.second) right entry active second' mid
  have saved : NumberSlots.Loaded p rt locals m stored (items.map Item.first) := by
    intro f h
    obtain ⟨v, read, num⟩ := xs f h
    have member := List.mem_map_of_mem (f := NumberSlots.Field.slot) h
    rw [a] at member
    exact ⟨v, move (by rw [b]; exact ok.apart _ member) read, num⟩
  obtain ⟨final, preserved, _, done⟩ := compare ne (same.symm ▸ ok.valid.get) scalar
    (Code.registry _ _) entry frame rfl saved ys latest
  rw [a] at run
  rw [b] at next
  rw [same, eqn] at done
  exact ⟨final, preserved, _, .cons (.internalFunction entry) <| .cons .label <|
    run.trans (next.trans done)⟩

/-- Execute both projection sequences and every needed comparison. The
last premise connects this sequence to the complete source operation. -/
theorem total {i : Closing.Input} {l : Layout} {fs : List Clight.Ident}
    (ok : Checked i l fs) (items : List Item) (same : items.map Item.column = l.columns)
    (result : Bool) (eqn : items.all Item.same = result) :
    Computes i items (same.symm ▸ ok.slots) result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (inputs p rt items (same.symm ▸ ok.slots))
    (fun _ _ h => h) BinaryTest.answer result ?_
  rintro call ⟨x, y, args, left, right⟩
  rw [args]
  obtain ⟨final, _, tr, run⟩ := execute ok items same result eqn left right
  exact ⟨_, final, tr, rfl, run⟩

/-- Forward both object arguments, preserving their positions. -/
def pair : DirectCall.Slots 2 := ⟨2, [0, 1], rfl, by decide, by decide⟩

/-- An instance can consist of one call to a separately compiled worker.
Check that exact wrapper in addition to the worker body. -/
theorem forward {i j : Closing.Input} {l : Layout} {fs : List Clight.Ident}
    {outer : DirectCall.Layout}
    (ok : Checked j l fs)
    (wrapper : ForwardingTest.Checked i j outer pair (fs ++ NumericField.helpers))
    (items : List Item) (same : items.map Item.column = l.columns)
    (result : Bool) (eqn : items.all Item.same = result) :
    Computes i items (same.symm ▸ ok.slots) result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total wrapper.member wrapper.closed (inputs p rt items (same.symm ▸ ok.slots))
    (fun _ _ h => h) BinaryTest.answer result ?_
  rintro call ⟨x, y, args, left, right⟩
  rw [args]
  apply ForwardingTest.returns wrapper (vs := [.pointer x .zero, .pointer y .zero]) ⟨rfl, rfl⟩
  · intro v mem
    rcases List.mem_cons.mp mem with rfl | h
    · trivial
    obtain rfl := List.mem_singleton.mp h
    trivial
  · intro m ext
    exact execute ok items same result eqn (left.preserved ext) (right.preserved ext)

end CertiLean.EmitC.FieldEquality
