/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TagArm

/-! # Binary constructor tests followed by numerical field equality

Inspect the two nested tests in the actual Clight body. Literal arms
return a checked Boolean. The other arms run two getters and the
validated comparison on the two observed slot values, preserving
the tag observations and every block of the input memory.
-/

@[expose] public section
namespace CertiLean.EmitC.TagPair
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open FieldEquality (Item Column)
local notation "byte" => ScalarClight.uint8Type
local notation "ids" => Program.GeneratedMainInlineHeader.identifiers

structure Layout where
  start : Clight.Ident
  x : Clight.Ident
  y : Clight.Ident
  first : Arm
  second : Arm
  leaf : Clight.Statement

def inspect (fn : Clight.Function) (a b : UInt8) : Option Layout := do
  let [(x, _), (y, _)] := fn.parameters | none
  let .label start body := fn.body | none
  let first ← arm? body
  let second ← arm? (← first.test.selected a)
  let leaf ← second.test.selected b
  return ⟨start, x, y, first, second, leaf⟩

def Layout.left (l : Layout) : Keep.Layout := ⟨[], l.x, [(l.y, object)], l.start, true⟩

def Layout.right (l : Layout) : Keep.Layout := ⟨[(l.x, object)], l.y, [], l.start, true⟩

/-- Only identify local names here. The complete selected statement
must equal the one built with the checked slots and comparison. -/
private def read? : Clight.Statement → Option (Clight.Ident × Clight.Ident × Clight.Statement)
  | .sequence (.sequence (.sequence .skip (.call (some tmp) _ _))
      (.assign (.variable dst _) _)) rest => some (tmp, dst, rest)
  | _ => none

@[no_expose] def column (l : Layout) (x y : Nat) (k : NumericField.Kind) (dec : Clight.Ident)
    (names : NatCompareClight.Identifiers) : Option Column := do
  let (a, left, more) ← read? l.leaf
  let (b, right, rest) ← read? more
  let (c, result, _) ← read? rest
  if h : x < 255 ∧ y < 255 then
    return ⟨⟨a, left, ⟨x, Nat.lt_succ_of_lt h.1⟩⟩, ⟨b, right, ⟨y, Nat.lt_succ_of_lt h.2⟩⟩,
      ⟨dec, c, result⟩, k, names⟩
  none

def destination? (l : Layout) : Option Clight.Ident := do
  let .sequence (.sequence .skip (.assign (.variable dst _) _)) _ := l.leaf | none
  return dst

/-- The graph includes the tag helper, both getters and all numeric callees. -/
def helpers (fs : List Clight.Ident) : List Clight.Ident :=
  [(ids).objectTag, (ids).unbox, (ids).pointerTag] ++ fs ++ NumericField.helpers

structure Checked (i : Closing.Input) (l : Layout) (a b : UInt8) (fs : List Clight.Ident) :
    Prop where
  shape : i.function.body = .label l.start (l.first.body l.x)
  params : i.function.parameters = [(l.x, object), (l.y, object)]
  returns : i.function.returnType = byte
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  inline : i.inlineClosure = true
  helper : (ids).objectTag ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  first : l.first.Valid i.function
  second : l.second.Valid i.function
  one : l.first.test.selected a = some (l.second.body l.y)
  two : l.second.test.selected b = some l.leaf
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: helpers fs) = true

def Layout.compare (l : Layout) (c : Column) : Clight.Statement :=
  NumberSlots.setup l.left
    (NumberSlots.setup l.right (FieldEquality.statement [c]) [c.second]) [c.first]

structure CheckedColumn (i : Closing.Input) (l : Layout) (c : Column) : Prop where
  body : l.leaf = l.compare c
  getter : (ids).projection.objectGet ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  first : NumberSlots.Valid i.function l.left [c.first]
  second : NumberSlots.Valid i.function l.right [c.second]
  arg : l.y ≠ c.first.dst
  apart : c.first.dst ≠ c.second.dst
  tmpLeft : i.function.temporaries.find? (·.1 == c.first.tmp) = some (c.first.tmp, object)
  tmpRight : i.function.temporaries.find? (·.1 == c.second.tmp) = some (c.second.tmp, object)
  tmpResult : i.function.temporaries.find? (·.1 == c.test.tmp) = some (c.test.tmp, byte)
  valid : FieldEquality.Valid i.program i.function c

/-- The inspected destination is declared at the expected C type. -/
theorem variableOf (fn : Clight.Function) (x : Clight.Ident) (ty : Clight.CType)
    (ok : fn.variables.find? (·.1 == x) = some (x, ty)) :
    (x, ty) ∈ fn.parameters ++ fn.variables :=
  List.mem_append_right _ (List.mem_of_find?_eq_some ok)

/-- Single getter validity from the destination and the selected argument. -/
theorem one (fn : Clight.Function) (arg : Keep.Layout) (slot : NaturalOperands.Slot)
    (var : fn.variables.find? (·.1 == slot.dst) = some (slot.dst, object))
    (fresh : arg.argument ≠ slot.dst) :
    NumberSlots.Valid fn arg [slot] := by
  refine ⟨by simp, by simpa using fresh, ?_⟩
  intro s mem
  cases List.mem_singleton.mp mem
  exact variableOf fn _ _ var

variable {i : Closing.Input} {a b : UInt8} {l : Layout} {fs : List Clight.Ident}

def Computes (i : Closing.Input) (a b : UInt8)
    (left right : Option NumberSlots.Field) (answer : Bool) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt a b left right).atCalls fun _ _ h => h)
    (BinaryTest.answer.outputs i.program rt) (fun _ => answer)

/-- At the selected arm, both original arguments are still available.
No test has overwritten a pending field or the other formal parameter. -/
private theorem execute (ok : Checked i l a b fs)
    {left right : Option NumberSlots.Field} {answer : Bool}
    (finish : let rt := chosenBase i.program MpzGhost.ofExtent
      ∀ {x y m locals temps start current},
      Holds a left m x → Holds b right m y →
      Laws.Clight1FunctionEntry i.program rt i.function [x, y] m locals temps start →
      Memory.ActiveLocals i.program rt locals m current →
      Reads i.program rt locals current l.x x → Reads i.program rt locals current l.y y →
      ∀ latest, CompareBranch.Returns i.program rt i.function locals m l.leaf latest current
        answer.toUInt8) :
    Computes i a b left right answer := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine DirectCall.total ok.member ok.closed (inputs p rt a b left right)
    (fun _ _ h => h) BinaryTest.answer answer ?_
  rintro call ⟨x, y, args, first, second⟩
  rw [args]
  obtain ⟨locals, ts, start, entry⟩ := Laws.functionEntry_nonempty p rt i.function [x, y]
    call.memory ok.distinct (by
      intro param mem
      rw [ok.params] at mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact .pointer _ _
      obtain rfl := List.mem_singleton.mp h
      exact .pointer _ _) (by rw [ok.params]; rfl)
  have leftRead : Reads p rt locals start l.x x := initialRead entry
    (by rw [ok.params]; exact .head _ _)
    (Partial.Word.cast (i := i) (v := x) (by cases first.1 <;> trivial) rt)
  have rightRead : Reads p rt locals start l.y y := initialRead entry
    (by
      rw [ok.params]
      exact Keep.middle (model := clightModel p rt) (before := [(l.x, object)])
        (front := [x]) rfl l.y y [] [])
    (Partial.Word.cast (i := i) (v := y) (by cases second.1 <;> trivial) rt)
  have run : CompareBranch.Returns p rt i.function locals call.memory (l.first.body l.x)
      ts start answer.toUInt8 := by
    apply Arm.run ok.first ok.inline ok.helper scalar entry (.ofEntry entry) ts first.1
      leftRead ok.one
    intro later mid active preserve
    apply Arm.run ok.second ok.inline ok.helper scalar entry active mid second.1
      (preserve rightRead) ok.two
    intro current latest frame keep
    exact finish first second entry frame (keep (preserve leftRead)) (keep (preserve rightRead)) latest
  obtain ⟨final, _, trace, steps⟩ := run
  let e := (clightModel p rt).emptyTrace
  refine ⟨_, final, e :: e :: trace, rfl, .cons (.internalFunction entry) ?_⟩
  rw [ok.shape]
  exact .cons .label steps

/-- A constant arm still executes both tests and the byte assignment. -/
theorem literal (ok : Checked i l a b fs) (dst : Clight.Ident) (value answer : Bool)
    (arm : l.leaf = CompareBranch.arm dst value.toUInt8)
    (mem : (dst, byte) ∈ i.function.parameters ++ i.function.variables)
    (eqn : value = answer) : Computes i a b none none answer := by
  subst answer
  apply execute ok
  dsimp only
  intro x y m locals ts start current _ _ entry active _ _ latest
  rw [arm]
  exact returnsArm entry active ok.returns mem latest _

/-- A payload arm executes the two getter calls at their declared slots
before the chosen numerical comparison. -/
theorem numeric (ok : Checked i l a b fs) (s : Item)
    (checked : CheckedColumn i l s.column) (answer : Bool) (eqn : s.same = answer) :
    Computes i a b (some s.first) (some s.second) answer := by
  subst answer
  let rt := chosenBase i.program MpzGhost.ofExtent
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  apply execute ok
  dsimp only
  intro x y m locals ts start current left right entry active readX readY latest
  obtain ⟨u, rfl, first⟩ := left.2 s.first rfl
  obtain ⟨v, rfl, second⟩ := right.2 s.second rfl
  let tail := NumberSlots.setup l.right (FieldEquality.statement [s.column]) [s.column.second]
  obtain ⟨_, mid, frame, xs, keep, _, run⟩ := NumberSlots.prepare
    (fields := [s.first]) (arg := l.left) (rest := tail) ok.inline checked.getter checked.first first
    entry active readX latest
  have nextRead := keep (x := l.y) (by simpa [Item.first] using checked.arg) readY
  obtain ⟨stored, last, ready, ys, move, _, next⟩ := NumberSlots.prepare
    (fields := [s.second]) (arg := l.right) (rest := FieldEquality.statement [s.column]) ok.inline checked.getter
    checked.second second entry frame nextRead mid
  have saved : NumberSlots.Loaded i.program rt locals m stored [s.first] := by
    intro f h
    have same := List.mem_singleton.mp h
    subst f
    obtain ⟨w, read, num⟩ := xs s.first (List.mem_singleton_self _)
    exact ⟨w, move (by simpa [Item.first, Item.second] using checked.apart) read, num⟩
  obtain ⟨final, kept, _, done⟩ := FieldEquality.compare (items := [s]) (List.cons_ne_nil _ _)
    (by
      intro c mem
      have same : c = s.column := List.mem_singleton.mp mem
      exact same ▸ checked.valid)
    scalar (Code.registry _ _) entry ready ok.returns saved ys last
  rw [List.all_cons, List.all_nil, Bool.and_true] at done
  rw [checked.body]
  exact ⟨final, kept, _, run.trans (next.trans done)⟩

end CertiLean.EmitC.TagPair
