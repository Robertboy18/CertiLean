/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumberReads
public import CertiLean.EndToEnd.Evaluation.CompareResult

/-!
# Short-circuiting equality on numerical fields

Each comparison uses the natural or signed integer helper for the selected
pair. On a mismatch the generated branch returns that helper's zero byte.
On agreement all remaining fields are still available in the caller frame.
-/

@[expose] public section

namespace CertiLean.EmitC.FieldEquality

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)
open NaturalOperands (Slot)
open NumericField (Kind)
open NumberSlots (Loaded)

local notation "byte" => ScalarClight.uint8Type

/-- The getters for one pair of fields and the comparison of their values. -/
structure Column where
  first : Slot
  second : Slot
  test : Test
  kind : Kind
  ids : NatCompareClight.Identifiers

/-- The source operands of this particular comparison. -/
structure Item where
  column : Column
  x : column.kind.type
  y : column.kind.type

/-- One numerical equality contract for each representation. -/
def operation : Kind → NatComparison
  | .natural => .eq
  | .integer => .intEq

/-- The integer input to the contract. -/
def lift : (k : Kind) → k.type → Int
  | .natural, x => Int.ofNat x
  | .integer, x => x

/-- The left operand, stored in the first source object. -/
def Item.first (s : Item) : NumberSlots.Field := ⟨s.column.first, s.column.kind, s.x⟩

/-- The right operand, stored in the second source object. -/
def Item.second (s : Item) : NumberSlots.Field := ⟨s.column.second, s.column.kind, s.y⟩

/-- The result computed by one call. -/
def Item.same (s : Item) : Bool :=
  (operation s.column.kind).test (lift _ s.x) (lift _ s.y)

/-- Comparison agrees precisely with source equality at this field. -/
theorem Item.same_iff (s : Item) : s.same = true ↔ s.x = s.y := by
  rcases s with ⟨⟨_, _, _, k, _⟩, x, y⟩
  cases k <;> simp only [same, operation, lift, NatComparison.test, decide_eq_true_eq]
  · exact Int.ofNat_inj
  · rfl

/-- A failed comparison returns a local directly. -/
def Column.stop (c : Column) : Clight.Statement :=
  .sequence .skip (.return (some (.variable c.test.dst byte)))

/-- All comparisons except the last branch on their result byte. -/
def statement : List Column → Clight.Statement
  | [] => .skip
  | [c] => c.test.tail c.first.dst c.second.dst
  | c :: d :: cs => c.test.branch c.first.dst c.second.dst (statement (d :: cs)) c.stop

/-- Each comparison has its own checked callee in this program. -/
def Valid (p : CheckedProgram) (fn : Clight.Function) (c : Column) : Prop :=
  CompareBranch.Valid p fn c.test (operation c.kind) c.ids

private theorem stable {k : Kind} {m : Memory.State} {v : Value} {a : k.type}
    (h : Numbers.Reads k.codec MpzGhost.ofExtent m v a) :
    BinaryTest.Stable (operation k) m v (lift k a) := by
  intro t ext
  have read := (h.preserved Numbers.extent.framed ext).value
  cases k with
  | integer => exact read
  | natural =>
    change (MpzGhost.ofExtent.natOf t v).map Int.ofNat = some _
    rw [show MpzGhost.ofExtent.natOf t v = some a from read]
    rfl

/-- Follow the actual branches from any active frame with all operands
present. A completed call to the comparison helper preserves every object
local, regardless of sharing between the fields. -/
theorem compare {p : CheckedProgram} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel p rt)}
    {temps : TempEnvironment (clightModel p rt)}
    {m initial current : Memory.State} {xs : List Value}
    {items : List Item} (nonempty : items ≠ [])
    (ok : ∀ c ∈ items.map Item.column, Valid p fn c)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (ret : fn.returnType = byte)
    (left : Loaded p rt locals m current (items.map Item.first))
    (right : Loaded p rt locals m current (items.map Item.second))
    (latest : TempEnvironment (clightModel p rt)) :
    Returns p rt fn locals m (statement (items.map Item.column)) latest current
      (items.all Item.same).toUInt8 := by
  induction items generalizing current latest with
  | nil => contradiction
  | cons s ss ih =>
    have valid := ok s.column (.head _)
    obtain ⟨u, first, a⟩ := left s.first (.head _)
    obtain ⟨v, second, b⟩ := right s.second (.head _)
    have x := stable (k := s.column.kind) (a := s.x) a
    have y := stable (k := s.column.kind) (a := s.y) b
    cases ss with
    | nil =>
      rw [List.all_cons, List.all_nil, Bool.and_true]
      exact Test.finish valid scalar contracts x y entry frame ret first second latest
    | cons t ts =>
      rw [List.all_cons, List.map_cons, List.map_cons, statement]
      apply branchRead valid scalar contracts x y entry frame first second latest
      intro mem next active keep read
      change Returns _ _ _ _ _ (if s.same then _ else _) _ _ _
      obtain ⟨loc, atLocal, value⟩ := read
      change Memory.dereference byte mem loc .zero .full (.int (if s.same then 1 else 0)) at value
      cases answer : s.same with
      | false =>
        rw [answer] at value
        obtain ⟨final, free, kept⟩ := active.free entry
        refine ⟨final, kept, _, .cons .sequence <| .cons .skipSequence <|
          .single (.returnSome (.lvalue (.local atLocal) value) ?_ free)⟩
        rw [ret]
        rfl
      | true =>
        refine ih (List.cons_ne_nil _ _) (fun c h => ok c (.tail _ h)) active ?_ ?_ next
        · intro f h
          obtain ⟨w, localRead, num⟩ := left _ (.tail _ h)
          exact ⟨w, keep localRead, num⟩
        · intro f h
          obtain ⟨w, localRead, num⟩ := right _ (.tail _ h)
          exact ⟨w, keep localRead, num⟩

end CertiLean.EmitC.FieldEquality
