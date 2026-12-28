/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.IOReplay
public import CertiLean.Tactic.Certify.Publication.IOOutcome

/-! # Byte and error replies to an initializer

The checked foreign row requests eight bytes. A successful reply need
not be deterministic. The error payload can use every constructor of
`IO.Error`, including those with an optional path.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean CertiLean.Runtime CertiLean.Source.Model

/-- A foreign operation at the actual table index. -/
def atIndex (i : Nat) (inside : foreignCalls[i]?.isSome = true) : ForeignOp :=
  ⟨foreignCalls[i]?.get inside, List.mem_of_getElem? (Option.eq_some_of_isSome inside)⟩

/-- The argument to the operation and its unshared return wrapper. -/
def bytes (capacity : Nat) (data : List UInt8) : Answer := .node 0 [.bytes capacity data] []

/-- The checked little-endian word, retaining all sixty-four bits. -/
def decoded (a b c d e f g h : UInt8) : UInt64 :=
  (h.toUInt64 <<< 56) ||| (g.toUInt64 <<< 48) ||| (f.toUInt64 <<< 40) |||
    (e.toUInt64 <<< 32) ||| (d.toUInt64 <<< 24) ||| (c.toUInt64 <<< 16) |||
    (b.toUInt64 <<< 8) ||| a.toUInt64

/-- Only rows with this exact signature and no argument-specific
narrowing can supply a byte reply or any well-typed IO error. -/
structure ByteRow (op : ForeignOp) : Prop where
  params : op.1.params = [.scalar .usize UInt64.size, .erased]
  synchronous : (CallFamily.foreign op).concurrent () = false
  result : op.1.result = .either (.node 0 [.bytes] []) (.node 1 [Shape.ioError] [])
  strings : op.1.strings = []
  unrestricted : ∀ x, op.1.Narrow [.scalar (.usize 8)] x

variable {op : ForeignOp} {gives : ForeignAnswers}

/-- Only membership in the answer relation is requested of the caller
for a byte array with a valid capacity. Its type is proved here. -/
theorem ByteRow.success (row : ByteRow op) {data : List UInt8} {capacity : Nat}
    (length : data.length ≤ capacity) (size : 24 + capacity < UInt64.size)
    (given : gives.has op.1 [.scalar (.usize 8)] (bytes capacity data)) :
    Reply op 8 (bytes capacity data) gives := by
  refine ⟨row.params, row.synchronous, given, ?_, row.unrestricted _, ?_, rfl⟩
  · rw [row.result]
    exact .inl ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨Nat.zero_le _, (by decide : 1 < RuntimeLimits.lean64.maxCtorFields), by decide,
      rfl, ⟨length, size⟩, trivial⟩

/-- The possible allocation shapes of an IO error. Scalar bytes and
strings are arbitrary. Shape constraints are checked by the row. -/
inductive ErrorData : Answer → Prop where
  | immediate : ErrorData (.tagged IO.Error.unexpectedEof.ctorIdx)
  | detail (tag : Nat) (area : List UInt8) (text : String) :
    ErrorData (.node tag [.text text] area)
  | path (tag : Nat) (area : List UInt8) (path text : String) :
    ErrorData (.node tag [.text path, .text text] area)
  | absent (tag : Nat) (area : List UInt8) (text : String) :
    ErrorData (.node tag [.tagged 0, .text text] area)
  | present (tag : Nat) (area : List UInt8) (path text : String) :
    ErrorData (.node tag [.node 1 [.text path] [], .text text] area)

/-- Check all branches of a sum before using this finite case split. -/
private def supported : Shape → Bool
  | .either l r => supported l && supported r
  | .nullary n => n == IO.Error.unexpectedEof.ctorIdx
  | .node _ [.text] _ | .node _ [.text, .text] _ |
    .node _ [.either (.nullary 0) (.node 1 [.text] []), .text] _ => true
  | _ => false

/-- Strings must be freshly allocated since the request has no string
argument that can be reused in its answer. -/
private theorem text_fresh {x : Answer} (h : Shape.text.Has [] x) :
    ∃ text, x = .text text := by
  rcases h with result | ⟨_, bad, _⟩
  · exact result
  · contradiction

/-- A successful shape check covers all values of the declared type. -/
private theorem supported_data {shape : Shape} {x : Answer} (ok : supported shape = true)
    (h : shape.Has [] x) : ErrorData x := by
  induction shape using supported.induct generalizing x with
  | case1 l r left right =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    rcases h with one | one
    · exact left a one
    · exact right b one
  | case2 n =>
    change x = .tagged n at h
    change (n == _) = true at ok
    rw [h, beq_iff_eq.mp ok]
    exact .immediate
  | case3 =>
    obtain ⟨_, _, rfl, ⟨_, _, rfl, one, rfl⟩, _⟩ := h
    obtain ⟨_, rfl⟩ := text_fresh one
    exact .detail ..
  | case4 =>
    obtain ⟨_, _, rfl, ⟨_, _, rfl, one, _, _, rfl, two, rfl⟩, _⟩ := h
    obtain ⟨_, rfl⟩ := text_fresh one
    obtain ⟨_, rfl⟩ := text_fresh two
    exact .path ..
  | case5 =>
    obtain ⟨_, _, rfl, ⟨_, _, rfl, one, _, _, rfl, two, rfl⟩, _⟩ := h
    obtain ⟨_, rfl⟩ := text_fresh two
    rcases one with none | ⟨_, _, rfl, ⟨_, _, rfl, named, rfl⟩, area⟩
    · change _ = Answer.tagged 0 at none
      rw [none]
      exact .absent ..
    · obtain ⟨_, rfl⟩ := text_fresh named
      change _ = [] at area
      rw [area]
      exact .present ..
  | case6 sh a b c d e =>
    rw [supported.eq_6 sh a b c d e] at ok
    contradiction

/-- Every allowed IO error can be replayed. The scalar request leaves
no reference-count obligation for the result's fields. -/
theorem ByteRow.error (row : ByteRow op) {e : Answer} (typed : Shape.ioError.Has [] e)
    (fits : (Answer.node 1 [e] []).Fits)
    (given : gives.has op.1 [.scalar (.usize 8)] (.node 1 [e] [])) :
    ErrorData e ∧ Reply op 8 (.node 1 [e] []) gives := by
  have form := supported_data (by decide : supported Shape.ioError = true) typed
  refine ⟨form, row.params, row.synchronous, given, ?_, row.unrestricted _, fits, ?_⟩
  · rw [row.result, row.strings]
    exact .inr ⟨_, _, rfl, ⟨_, _, rfl, typed, rfl⟩, rfl⟩
  · cases form <;> rfl

end CertiLean.EndToEnd.IOPublication
