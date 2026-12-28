/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Cached.View

/-! # Readback of Lean names, syntax trees and parser descriptions -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

/-- `Lean.Name` stores its prefix and component in the two object fields.
The hash cache is auxiliary to the inductive value. -/
def name : Nat → Path → Decoder Name
  | 0, _ => reject
  | n + 1, p => do
    match ← get p .head with
    | .tagged 0 => pure .anonymous
    | .ctor 1 => pure (.str (← name n (.field 0 :: p)) (← text (.field 1 :: p)))
    | .ctor 2 => pure (.num (← name n (.field 0 :: p)) (← nat (.field 1 :: p)))
    | _ => reject

/-- A shared list traversal for syntax metadata. -/
def list {A : Type} (read : Path → Decoder A) : Nat → Path → Decoder (List A)
  | 0, _ => reject
  | n + 1, p => do
    match ← get p .head with
    | .tagged 0 => pure []
    | .ctor 1 => pure ((← read (.field 0 :: p)) :: (← list read n (.field 1 :: p)))
    | _ => reject

/-- The array length is read from the object. Every slot is traversed in order. -/
def elements {A : Type} (read : Path → Decoder A) (p : Path) : Nat → Decoder (Array A)
  | 0 => pure #[]
  | i + 1 => do
    let previous ← elements read p i
    pure (previous.push (← read (.element i :: p)))

/-- Both positions are byte indices in the original string. -/
def substring (p : Path) : Decoder Substring.Raw := do
  let .ctor 0 ← get p .head | reject
  pure ⟨← text (.field 0 :: p), ⟨← nat (.field 1 :: p)⟩, ⟨← nat (.field 2 :: p)⟩⟩

/-- Original and synthetic locations are distinct. Synthetic locations retain their flag. -/
def info (p : Path) : Decoder SourceInfo := do
  match ← get p .head with
  | .tagged 2 => pure .none
  | .ctor 0 => pure (.original (← substring (.field 0 :: p)) ⟨← nat (.field 1 :: p)⟩
      (← substring (.field 2 :: p)) ⟨← nat (.field 3 :: p)⟩)
  | .ctor 1 => pure (.synthetic ⟨← nat (.field 0 :: p)⟩ ⟨← nat (.field 1 :: p)⟩ (← flag p 2))
  | _ => reject

/-- Namespaces and declarations use separate constructors of `Syntax.Preresolved`. -/
def preresolved (n : Nat) (p : Path) : Decoder Syntax.Preresolved := do
  match ← get p .head with
  | .ctor 0 => pure (.namespace (← name n (.field 0 :: p)))
  | .ctor 1 => pure (.decl (← name n (.field 0 :: p)) (← list text n (.field 1 :: p)))
  | _ => reject

/-- Read all fields of the four constructors in Lean's `Init.Prelude`. -/
def syntaxValue : Nat → Path → Decoder Syntax
  | 0, _ => reject
  | n + 1, p => do
    match ← get p .head with
    | .tagged 0 => pure .missing
    | .ctor 1 =>
      let array := Edge.field 2 :: p
      let .size size ← get array .size | reject
      pure (.node (← info (.field 0 :: p)) (← name n (.field 1 :: p))
        (← elements (syntaxValue n) array size))
    | .ctor 2 => pure (.atom (← info (.field 0 :: p)) (← text (.field 1 :: p)))
    | .ctor 3 => pure (.ident (← info (.field 0 :: p)) (← substring (.field 1 :: p))
        (← name n (.field 2 :: p)) (← list (preresolved n) n (.field 3 :: p)))
    | _ => reject

/-- Parser names, symbols, precedences, child parsers and the trailing flags
of each constructor are recovered from the corresponding paths. -/
def parser : Nat → Path → Decoder ParserDescr
  | 0, _ => reject
  | n + 1, p => do
    let atField := fun i => Edge.field i :: p
    let sub := fun i => parser n (atField i)
    match ← get p .head with
    | .ctor 0 => pure (.const (← name n (atField 0)))
    | .ctor 1 => pure (.unary (← name n (atField 0)) (← sub 1))
    | .ctor 2 => pure (.binary (← name n (atField 0)) (← sub 1) (← sub 2))
    | .ctor 3 => pure (.node (← name n (atField 0)) (← nat (atField 1)) (← sub 2))
    | .ctor 4 => pure (.trailingNode (← name n (atField 0)) (← nat (atField 1))
        (← nat (atField 2)) (← sub 3))
    | .ctor 5 => pure (.symbol (← text (atField 0)))
    | .ctor 6 => pure (.nonReservedSymbol (← text (atField 0)) (← flag p 1))
    | .ctor 7 => pure (.cat (← name n (atField 0)) (← nat (atField 1)))
    | .ctor 8 => pure (.parser (← name n (atField 0)))
    | .ctor 9 => pure (.nodeWithAntiquot (← text (atField 0)) (← name n (atField 1)) (← sub 2))
    | .ctor 10 => pure (.sepBy (← sub 0) (← text (atField 1)) (← sub 2) (← flag p 3))
    | .ctor 11 => pure (.sepBy1 (← sub 0) (← text (atField 1)) (← sub 2) (← flag p 3))
    | .ctor 12 => pure (.unicodeSymbol (← text (atField 0)) (← text (atField 1)) (← flag p 2))
    | _ => reject

end CertiLean.EndToEnd.Cached
