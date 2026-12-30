/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Cached.Readback

/-! # Reading scalar arrays from placed initializer graphs -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (State HeapObject Text)

open CertiLean.Source.Model (ScalarKind)
open CertiLean.Tactic.Certify

variable {a : BlockAllocation} {s : State} {m last : Memory.State}
  {v : SourceValue} {cv : Value}

/-- A getter that observes a scalar array needs its live elements as well
as the ordinary object graph. Other getters keep their original domain. -/
structure ArraysPlaced (a : BlockAllocation) (s : State) (m : Memory.State) : Prop where
  objects : Placed a s m
  arrays : ∀ addr obj, s.heap addr = some obj → ∀ k : ScalarKind,
    ScalarArrayCall.Held k obj.payload m (.pointer (a.embedding addr) Offset.zero)

/-- Full placement includes both widths. A reserved slot may have changed,
but every heap object still has its original layout. -/
theorem ArraysPlaced.of_all {res : Block → Prop}
    (held : HeapHeld .all (fun _ => .int 0) True res a s m) :
    ArraysPlaced a s m := by
  refine ⟨held.of_all.objects, ?_⟩
  intro addr obj found k
  cases k with
  | byte => exact (held.objects addr obj found).byteArrays rfl
  | float => exact (held.objects addr obj found).floatArrays rfl

/-- Only the requested element width is accepted. In particular, reading
one binary64 element as eight bytes is not an admissible decoding. -/
def arrayPiece (s : State) (v : SourceValue) (k : ScalarKind) : Option Piece := do
  let .heap addr := v | none
  let o ← s.heap addr
  let .scalarArray width _ _ bytes := o.payload | none
  if width = k.width then some (.elements k (k.elements bytes)) else none

/-- Use the same field paths and constructor reads for all object layouts.
An additional read recovers the full list of elements of a scalar array. -/
def arrayView (s : State) (v : SourceValue) : View :=
  fun path r => (follow s v path).bind fun field =>
    match r with
    | .elements k => arrayPiece s field k
    | _ => inspect s field r

/-- The width, length and load for each element determine the content in
every memory preserving the block. The same proof handles both widths. -/
theorem ArraysPlaced.observes {k : ScalarKind} {val : Piece}
    (placed : ArraysPlaced a s m) (root : a.ValueRelation v cv)
    (read : arrayPiece s v k = some val) (kept : m.PreservesExistingBlocks last) :
    observe last cv (.elements k) = some val := by
  cases v <;> try contradiction
  next addr =>
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp root
    obtain ⟨obj, found, data⟩ := Option.bind_eq_some_iff.mp read
    cases eq : obj.payload <;> simp only [eq] at data <;> try contradiction
    next width n cap bytes =>
      by_cases same : width = k.width
      · subst width
        obtain rfl : Piece.elements k (k.elements bytes) = val := by simpa using data
        have holds := placed.arrays addr obj found k n cap bytes eq
        have valid := (placed.objects _ _ found).valid
        have later := ScalarKind.holds_agrees holds (kept.agrees _ valid)
        simp [observe, readPiece_of_holds (piece := Piece.elements k) later]
      · simp [same] at data

/-- The final memory determines the decoded result even when a field is a
byte or float array. The proof follows each edge only after a successful read. -/
theorem Decoder.readbackArrays {A : Type} {d : Decoder A} {x : A}
    (ids : ProjectionHeaderClight.Identifiers)
    (placed : ArraysPlaced a s m) (root : a.ValueRelation v cv)
    (decoded : d.run (arrayView s v) = some x) (kept : m.PreservesExistingBlocks last) :
    (d.result ids).holds last x cv := by
  apply d.keeps _ decoded
  intro path r val read
  obtain ⟨field, followed, ok⟩ := Option.bind_eq_some_iff.mp read
  have stable := placed_later placed.objects kept
  obtain ⟨word, reached, rel⟩ := walk_of_follow ids stable root followed
  refine Option.bind_eq_some_iff.mpr ⟨word, reached, ?_⟩
  cases r with
  | elements k => exact placed.observes rel ok kept
  | _ => exact observe_of_inspect stable rel ok

end CertiLean.EndToEnd.Cached
