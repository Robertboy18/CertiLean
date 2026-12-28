/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Text
public import CertiLean.Source.Claim.Represent

/-! # A shared decoder for source objects and Clight memory -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (State HeapObject Text)

/-- The two pointer-bearing positions in a closed tree. -/
inductive Edge
  | field (index : Nat)
  | element (index : Nat)

/-- The last edge is written first so a decoder can extend a path cheaply. -/
abbrev Path := List Edge

/-- Each observation has a concrete memory read. For the trailing byte the
field count determines the offset after the object fields. -/
inductive Read
  | head
  | size
  | text
  | flag (objects : Nat)

/-- Tagged words and heap constructor tags remain distinct. -/
inductive Piece
  | tagged (value : Nat)
  | ctor (tag : Nat)
  | size (n : Nat)
  | text (s : String)
  | flag (b : Bool)

/-- The data visible from a returned root. -/
abbrev View := Path → Read → Option Piece

/-- A view of memory must give the same answer to every successful source read. -/
def Extends (source memory : View) : Prop :=
  ∀ p r a, source p r = some a → memory p r = some a

/-- Sequential decoders use only successful reads. Missing fields can never
be used as evidence for a particular constructor or flag. -/
structure Decoder (A : Type) where
  run : View → Option A
  keeps : ∀ {s m : View}, Extends s m → ∀ {a}, run s = some a → run m = some a

instance : Monad Decoder where
  pure a := ⟨fun _ => some a, fun {_ _} _ {_} h => h⟩
  bind d f := ⟨fun s => (d.run s).bind fun a => (f a).run s, by
    intro s m more a ok
    obtain ⟨b, read, done⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨b, d.keeps more read, (f b).keeps more done⟩⟩

/-- Unsupported layouts and exhausted depth are rejected. -/
def reject {A : Type} : Decoder A := ⟨fun _ => none, fun {_ _} _ {_} h => nomatch h⟩

/-- Read one component of an object. -/
def get (p : Path) (r : Read) : Decoder Piece :=
  ⟨fun s => s p r, fun {_ _} h {_} ok => h p r _ ok⟩

/-- Read a small tagged natural number. -/
def nat (p : Path) : Decoder Nat := do
  let .tagged n ← get p .head | reject
  pure n

/-- Read a complete UTF-8 string. -/
def text (p : Path) : Decoder String := do
  let .text s ← get p .text | reject
  pure s

/-- Read a Boolean stored as a byte following the object fields. -/
def flag (p : Path) (objects : Nat) : Decoder Bool := do
  let .flag b ← get p (.flag objects) | reject
  pure b

/-- Follow object fields or array elements, checking the source layout. -/
def child (o : HeapObject) (edge : Edge) : Option SourceValue :=
  match edge, o.payload with
  | .field i, .constructor fields _ _ => fields[i]?
  | .element i, .array n _ values => if i < n then values[i]? else none
  | _, _ => none

/-- Follow the path from the source root. -/
def follow (s : State) (v : SourceValue) : Path → Option SourceValue
  | [] => some v
  | e :: p => do
    let .heap a ← follow s v p | none
    let obj ← s.heap a
    child obj e

/-- The only valid flag bytes are zero and one. -/
def boolean : Nat → Option Piece
  | 0 => some (.flag false)
  | 1 => some (.flag true)
  | _ => none

/-- Interpret a read against the actual source heap, using its UTF-8 bytes. -/
def inspect (s : State) (v : SourceValue) (r : Read) : Option Piece := do
  match v with
  | .tagged n =>
    match r with
    | .head => if n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 then some (.tagged n) else none
    | _ => none
  | .scalar _ => none
  | .heap a =>
    let obj ← s.heap a
    match r, obj.payload with
    | .head, .constructor .. => some (.ctor obj.header.tag)
    | .size, .array n _ _ => some (.size n)
    | .text, .string _ _ _ bytes => (Text.ofBytes? bytes).map fun t => .text t.string
    | .flag n, .constructor fields [] (b :: _) =>
      if fields.length = n then boolean b.toNat else none
    | _, _ => none

/-- The view rooted at the value obtained by replaying the initializers. -/
def source (s : State) (v : SourceValue) : View :=
  fun path r => (follow s v path).bind fun field => inspect s field r

end CertiLean.EndToEnd.Cached
