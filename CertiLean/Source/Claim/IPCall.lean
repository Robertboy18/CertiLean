/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.IP

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Source steps for the four pure address conversions

Each call borrows one object. A failed parse returns a tagged zero.
A successful parse allocates the address vector first, then the one-field
constructor for `some`. Rendering allocates just the result string.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- The pure libuv wrappers on addresses. -/
inductive IPOp where
  | parse (p : IP)
  | render (p : IP)
  deriving DecidableEq

namespace IPOp

/-- One row for each direction and address family. -/
def all : List IPOp := [.parse .v4, .parse .v6, .render .v4, .render .v6]

/-- All four conversions occur in the table. -/
theorem mem_all (op : IPOp) : op ∈ all := by
  cases op with
  | parse p | render p => cases p <;> simp [all]

/-- The declaration of the opaque Lean operation. -/
def name : IPOp → Name
  | .parse .v4 => ``Std.Net.IPv4Addr.ofString
  | .parse .v6 => ``Std.Net.IPv6Addr.ofString
  | .render .v4 => ``Std.Net.IPv4Addr.toString
  | .render .v6 => ``Std.Net.IPv6Addr.toString

/-- The symbol in `src/runtime/uv/net_addr.cpp`. -/
def symbol : IPOp → String
  | .parse .v4 => "lean_uv_pton_v4"
  | .parse .v6 => "lean_uv_pton_v6"
  | .render .v4 => "lean_uv_ntop_v4"
  | .render .v6 => "lean_uv_ntop_v6"

/-- A Lean name determines the address family and direction. -/
theorem name_inj {x y : IPOp} (eq : x.name = y.name) : x = y := by
  cases x with
  | parse p | render p =>
    cases y with
    | parse q | render q => cases p <;> cases q <;> first | rfl | contradiction

/-- Each wrapper takes a borrowed object, with no erased arguments. -/
def dropped (_ : IPOp) := [false]

/-- The source type of the borrowed argument. -/
abbrev Input : IPOp → Type
  | .parse _ => String
  | .render p => p.Addr

/-- Only the content of a supplied buffer matters. Its capacity can exceed its size. -/
def Reads : (op : IPOp) → op.Input → Payload → Prop
  | .parse _, s, o => ∃ size cap len, o = .string size cap len (stringRuntimeBytes s)
  | .render p, a, o => ∃ cap, o = .array p.size cap ((p.words a).map Value.tagged)

/-- One represented argument fixes its logical value. -/
theorem Reads.unique {op : IPOp} {x y : op.Input} {o : Payload}
    (left : op.Reads x o) (right : op.Reads y o) : x = y := by
  cases op with
  | parse p =>
    obtain ⟨_, _, _, rfl⟩ := left
    obtain ⟨_, _, _, h⟩ := right
    exact stringRuntimeBytes_inj.mp (Payload.string.inj h).2.2.2
  | render p =>
    obtain ⟨_, rfl⟩ := left
    obtain ⟨_, h⟩ := right
    have eq := (Payload.array.inj h).2.2
    exact IP.words_inj ((List.map_inj_right (f := Value.tagged) (fun _ _ => Value.tagged.inj)).mp eq)

/-- A successful parse creates an array with no unused slots. -/
def vector (p : IP) (a : p.Addr) : HeapObject :=
  arrayObject p.size ((p.words a).map Value.tagged)

/-- The array contains only immediate values, so allocation needs no reference increments. -/
theorem valid_vector (p : IP) (a : p.Addr) : (vector p a).Valid RuntimeLimits.lean64 := by
  refine ArrayOp.arrayObject_valid (by simp) ?_
  simp [allObjectValues, Value.IsObject]

/-- The second allocation on a successful parse is the single-field `Option.some`. -/
def someInfo : Compiler.LCNF.CtorInfo := ⟨``Option.some, 1, 1, 0, 0⟩

/-- The result of the two return paths of the parser. -/
def parsed (p : IP) (s : State) : Option p.Addr → State × Value
  | none => (s, .tagged 0)
  | some a =>
    let (next, val) := s.allocate (vector p a)
    next.allocateConstructor someInfo [val]

/-- The rendered string needs one terminator and the fixed LP64 string header. -/
def Fits : (op : IPOp) → op.Input → Prop
  | .parse _, _ => True
  | .render p, a => 32 + ((p.render a).utf8ByteSize + 1) < UInt64.size

/-- The output state and the result of the original wrapper. -/
def run : (op : IPOp) → op.Input → State → State × Value
  | .parse p, s, st => parsed p st (p.read s)
  | .render p, a, st => st.allocate (.initialString (p.render a))

/-- A borrowed, represented input and enough room for the result determine a call. -/
def Step (op : IPOp) (args : List Value) (s t : State) (r : Value) : Prop :=
  ∃ a o, ∃ x : op.Input, args = [.heap a] ∧ s.heap a = some o ∧
    op.Reads x o.payload ∧ op.Fits x ∧ op.run x s = (t, r)

/-- These externs preserve every source local. -/
theorem Step.reads {op : IPOp} {vs : List Value} {s t : State} {r : Value}
    (step : op.Step vs s t r) : ∀ x, t.read x = s.read x := by
  obtain ⟨_, _, x, _, _, _, _, eq⟩ := step
  have final : (op.run x s).1 = t := congrArg Prod.fst eq
  subst t
  cases op with
  | parse p =>
    simp only [run]
    cases p.read x <;> exact fun _ => rfl
  | render => exact fun _ => rfl

/-- Each input has at most one result and post-state. -/
theorem Step.unique {op : IPOp} {args : List Value} {s t u : State} {r q : Value}
    (left : op.Step args s t r) (right : op.Step args s u q) : t = u ∧ r = q := by
  obtain ⟨a, o, x, rfl, found, hx, _, h⟩ := left
  obtain ⟨b, v, y, same, found', hy, _, h'⟩ := right
  cases same
  cases Option.some.inj (found.symm.trans found')
  cases hx.unique hy
  exact Prod.mk.inj (h.symm.trans h')

/-- No equation about the opaque library function is required to construct the step. -/
theorem step {op : IPOp} {s : State} {a : Address} {o : HeapObject} {x : op.Input}
    (found : s.heap a = some o) (reads : op.Reads x o.payload) (fit : op.Fits x) :
    op.Step [.heap a] s (op.run x s).1 (op.run x s).2 :=
  ⟨a, o, x, rfl, found, reads, fit, rfl⟩

/-- Register the shared call semantics of the address operations. -/
def table : CallTable IPOp := ⟨name, symbol, dropped, Step, name_inj⟩

end IPOp

end CertiLean.Source.Model
