/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareLiteral
public import CertiLean.EndToEnd.Evaluation.NaturalFields

/-!
# Preparing two natural numbers in one caller

The compiler may pass an argument to the final call with a literal,
project one field before the literal, or read two fields of the same
object. In each case the operand reads are in the original heap and the
corresponding locals are available together in the extended frame.
-/

@[expose] public section

namespace CertiLean.EmitC.NaturalOperands

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch

local notation "getField" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet
local notation "fromUInt" => LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat"

/-- The temporary and destination of a getter, and its object slot. -/
structure Slot where
  tmp : Clight.Ident
  dst : Clight.Ident
  field : Fin 256

/-- All getters use the same parameter. -/
def Slot.layout (s : Slot) (arg : Keep.Layout) : NumericField.Layout :=
  ⟨arg.before, arg.argument, arg.after, arg.start, s.dst, s.tmp, s.field⟩

/-- Two field reads can supply independently chosen values when their
slot numbers are distinct. The corresponding payloads may alias. -/
inductive Setup where
  | direct (lit : Literal)
  | projected (first : Slot) (lit : Literal)
  | pair (first second : Slot) (distinct : first.field ≠ second.field)

/-- The local or parameter holding the first operand. -/
def Setup.first (s : Setup) (arg : Keep.Layout) : Clight.Ident :=
  match s with
  | .direct _ => arg.argument
  | .projected x _ | .pair x _ _ => x.dst

/-- The local holding the second operand. -/
def Setup.second : Setup → Clight.Ident
  | .direct l | .projected _ l => l.dst
  | .pair _ y _ => y.dst

/-- The natural value of the second operand, including any literal. -/
def Setup.value (s : Setup) (b : Nat) : Nat :=
  match s with
  | .direct l | .projected _ l => l.value.toNat
  | .pair _ _ _ => b

/-- Object variables in declaration order. -/
def Setup.variables : Setup → List (Clight.Ident × Clight.CType)
  | .direct l => [(l.dst, object)]
  | .projected x l => [(x.dst, object), (l.dst, object)]
  | .pair x y _ => [(x.dst, object), (y.dst, object)]

/-- Call temporaries in reverse execution order. -/
def Setup.temps : Setup → List (Clight.Ident × Clight.CType)
  | .direct l => [(l.tmp, object)]
  | .projected x l => [(l.tmp, object), (x.tmp, object)]
  | .pair x y _ => [(y.tmp, object), (x.tmp, object)]

/-- The prepared operands are passed to the remaining statements. -/
def Setup.statement (s : Setup) (arg : Keep.Layout) (rest : Clight.Statement) : Clight.Statement :=
  match s with
  | .direct l => l.setup rest
  | .projected x l => (x.layout arg).setup (l.setup rest)
  | .pair x y _ => (x.layout arg).setup ((y.layout arg).setup rest)

/-- Only the helpers actually reached by the preparation are required. -/
def Setup.helpers : Setup → List Clight.Ident
  | .direct _ => Literal.helpers
  | .projected _ _ => Literal.helpers ++ NumericField.helpers
  | .pair _ _ _ => NumericField.helpers

/-- An argument and any selected words in its original allocation. -/
def Setup.Holds (s : Setup) (m : Memory.State) (w : Value) (a b : Nat) : Prop :=
  match s with
  | .direct _ => Numbers.Reads Numbers.nat MpzGhost.ofExtent m w a
  | .projected x _ => ∃ block u, w = .pointer block .zero ∧
      NumericField.Holds .natural m block x.field u a
  | .pair x y _ => ∃ block u v, w = .pointer block .zero ∧
      NumericField.Holds .natural m block x.field u a ∧
      NumericField.Holds .natural m block y.field v b

/-- Each argument is realizable, with no upper bound on the represented
natural number. Unused parameters are unconstrained. -/
def inputs (p : CheckedProgram) (rt : Interface) (arg : Keep.Layout) (s : Setup) (a b : Nat) :
    Inputs Unit (ClightCall p rt) where
  Rep _ call := ∃ front w back, call.arguments = front ++ w :: back ∧
    arg.before.length = front.length ∧ arg.after.length = back.length ∧
    s.Holds call.memory w a b
  covers _ := by
    have place : ∃ m w, s.Holds m w a b := by
      cases s with
      | direct lit =>
        obtain ⟨m, v, _, live, value⟩ := Numbers.nat.build (Numbers.extent.ready Memory.empty) a
        exact ⟨m, v, value, live⟩
      | projected x lit =>
        obtain ⟨m, block, v, holds⟩ := NumericField.place .natural x.field a
        exact ⟨m, _, block, v, rfl, holds⟩
      | pair x y diff =>
        obtain ⟨m, block, u, v, left, right⟩ := NumericField.placePair diff a b
        exact ⟨m, _, block, u, v, rfl, left, right⟩
    obtain ⟨m, w, holds⟩ := place
    let front := List.replicate arg.before.length (Value.long 1)
    let back := List.replicate arg.after.length (Value.long 1)
    exact ⟨⟨front ++ w :: back, m, .stop⟩, front, w, back, rfl,
      (List.length_replicate ..).symm, (List.length_replicate ..).symm, holds⟩

/-- Conditions for using the parameter as a Clight object argument. -/
theorem Setup.cast {s : Setup} {m : Memory.State} {w : Value} {a b : Nat}
    {p : CheckedProgram} {rt : Interface} (h : s.Holds m w a b) :
    CastedValue (clightModel p rt) object w := by
  cases s with
  | direct lit => exact (NumericField.canonical (k := .natural) h).cast_eq
  | projected x lit => obtain ⟨_, _, rfl, _⟩ := h; exact fun _ => rfl
  | pair x y diff => obtain ⟨_, _, _, rfl, _⟩ := h; exact fun _ => rfl

/-- Every literal made here is a tagged natural in every memory. -/
private theorem tagged (l : Literal) (m : Memory.State) :
    Numbers.Reads Numbers.nat MpzGhost.ofExtent m (.long (taggedWord l.value.toNat)) l.value.toNat := by
  refine ⟨MpzGhost.natOf_taggedWord MpzGhost.ofExtent m (n := l.value.toNat) ?_, fun _ _ h => nomatch h⟩
  have bound := l.value.toNat_lt
  change l.value.toNat < 2 ^ 63
  omega

/-- Assignments go to declared locals and preserve the next operand.
Neither helper name may be shadowed by the caller. -/
structure Valid (fn : Clight.Function) (arg : Keep.Layout) (s : Setup) : Prop where
  distinct : s.first arg ≠ s.second
  second : (s.second, object) ∈ fn.parameters ++ fn.variables
  literal : fromUInt ∉ (fn.parameters ++ fn.variables).map Prod.fst
  getter : getField ∉ (fn.parameters ++ fn.variables).map Prod.fst

/-- Non-direct preparation needs a local distinct from the parameter. -/
def Setup.initial (s : Setup) (arg : Keep.Layout) (fn : Clight.Function) : Prop :=
  match s with
  | .direct _ => True
  | .projected x _ | .pair x _ _ =>
    (x.dst, object) ∈ fn.parameters ++ fn.variables ∧ arg.argument ≠ x.dst

/-- A projection requires the inline-closure header. Literal-only callers
can also use the ordinary LP64 header. -/
def Setup.ready (s : Setup) (i : Closing.Input) : Prop :=
  match s with
  | .direct _ => True
  | .projected _ _ | .pair _ _ _ => i.inlineClosure = true

/-- Execute all preparatory calls before the final operation. The original
heap supplies the numerical representations for the final call, even after
entry to an enclosing frame. -/
theorem prepareFrom {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m caller body : Memory.State} {xs : List Value} {w : Value} {a b : Nat}
    {arg : Keep.Layout} {s : Setup} {rest : Clight.Statement}
    (inline : s.ready i) (ok : Valid fn arg s)
    (initial : s.initial arg fn) (h : s.Holds m w a b)
    (kept : m.PreservesExistingBlocks caller)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs caller locals temps body)
    (src : Reads i.program rt locals body arg.argument w) :
    ∃ mem ts u v, Memory.ActiveLocals i.program rt locals caller mem ∧
      Reads i.program rt locals mem (s.first arg) u ∧
      Reads i.program rt locals mem s.second v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (s.value b) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (s.statement arg rest) .stop locals temps body) tr
        (.executing fn rest .stop locals ts mem) := by
  cases s with
  | direct lit =>
    obtain ⟨_, _, frame, left, right, _, run⟩ := lit.prepare (rest := rest)
      entry (.ofEntry entry) src ok.distinct ok.second ok.literal temps
    exact ⟨_, _, _, _, frame, left, right, h, tagged lit m, _, run⟩
  | projected x lit =>
    obtain ⟨_, _, rfl, first⟩ := h
    obtain ⟨_, ts, active, read, _, _, get⟩ :=
      (x.layout arg).prepare (rest := lit.setup rest) inline ok.getter initial.1
        (first.preserved kept) entry (.ofEntry entry) src temps
    obtain ⟨_, _, frame, left, right, _, run⟩ := lit.prepare (rest := rest)
      entry active read ok.distinct ok.second ok.literal ts
    exact ⟨_, _, _, _, frame, left, right, first.number, tagged lit m, _, get.trans run⟩
  | pair x y diff =>
    obtain ⟨_, _, _, rfl, first, second⟩ := h
    obtain ⟨_, ts, active, read, keeps, _, get⟩ :=
      (x.layout arg).prepare (rest := (y.layout arg).setup rest) inline ok.getter initial.1
        (first.preserved kept) entry (.ofEntry entry) src temps
    obtain ⟨_, _, frame, right, live, _, run⟩ :=
      (y.layout arg).prepare (rest := rest) inline ok.getter ok.second
        (second.preserved kept) entry active (keeps initial.2 src) ts
    exact ⟨_, _, _, _, frame, live ok.distinct read, right, first.number, second.number,
      _, get.trans run⟩

/-- Prepare the two operands when no enclosing frame is needed. -/
theorem prepare {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m body : Memory.State} {xs : List Value} {w : Value} {a b : Nat}
    {arg : Keep.Layout} {s : Setup} {rest : Clight.Statement}
    (inline : s.ready i) (ok : Valid fn arg s)
    (initial : s.initial arg fn) (h : s.Holds m w a b)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps body)
    (src : Reads i.program rt locals body arg.argument w) :
    ∃ mem ts u v, Memory.ActiveLocals i.program rt locals m mem ∧
      Reads i.program rt locals mem (s.first arg) u ∧
      Reads i.program rt locals mem s.second v ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a ∧
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v (s.value b) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (s.statement arg rest) .stop locals temps body) tr
        (.executing fn rest .stop locals ts mem) :=
  prepareFrom inline ok initial h (.refl m) entry src

end CertiLean.EmitC.NaturalOperands
