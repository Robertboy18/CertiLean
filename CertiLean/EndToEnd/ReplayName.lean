/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.EndToEnd.ReplayNat

/-! # Borrowed Name comparisons in closed Clight replay -/

public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC CertiLean.Source.Claim

/-- Decode a Name from the LP64 object layout. Each link has a prefix, a string or
number and a cached hash. Validate that word against the same hash as ground literals.
Acyclic prefixes visit at most one constructor per block, so the next block number
bounds traversal even when a malformed object would create a cycle. -/
private def nameAt (text : Block → Option String) (m : Memory.State) :
    Nat → Value → Option (Lean.Name × UInt64)
  | 0, _ => none
  | _ + 1, .long w => if w == 1 then some (.anonymous, 1723) else none
  | fuel + 1, .pointer b o => do
    guard (o = Offset.zero)
    let .int header ← m.load .int32 b 4 | none
    let pre ← m.load .int64 b 8
    let component ← m.load .int64 b 16
    let .long cached ← m.load .int64 b 24 | none
    let (p, hash) ← nameAt text m fuel pre
    if header == packedConstructorHeader 1 2 32 then
      let .pointer s off := component | none
      guard (off = Offset.zero)
      let str ← text s
      guard (cached == ToClight.mixHash64 hash (ToClight.stringHash str))
      return (.str p str, cached)
    else
      guard (header == packedConstructorHeader 2 2 32)
      let n ← numbers.natOf m component
      guard (cached == ToClight.mixHash64 hash (ToClight.numHash n))
      return (.num p n, cached)
  | _ + 1, _ => none

/-- The runtime compares the full names and borrows both arguments. The checker
uses byte comparison and proves it agrees with structural equality. -/
def nameEquality (text : Memory.State → Block → Option String) : Operation where
  rule vs m v m' := ∃ x y a b,
    vs = [x, y] ∧ nameAt (text m) m m.nextBlock.toNat x = some a ∧
    nameAt (text m) m m.nextBlock.toNat y = some b ∧
    v = .int (if Lean.Name.beq a.1 b.1 then 1 else 0) ∧ m' = m
  unique := by
    -- Equal reads from the same memory determine both names and hence the comparison.
    rintro _ _ _ _ _ _ ⟨_, _, _, _, rfl, ha, hb, rfl, rfl⟩
      ⟨_, _, _, _, eq, ha', hb', rfl, rfl⟩
    cases eq
    cases Option.some.inj (ha.symm.trans ha')
    cases Option.some.inj (hb.symm.trans hb')
    exact ⟨rfl, rfl⟩
  check _
    | [x, y], m => do
      let ⟨a, ha⟩ ← (nameAt (text m) m m.nextBlock.toNat x).attach
      let ⟨b, hb⟩ ← (nameAt (text m) m m.nextBlock.toNat y).attach
      return ⟨(.int (if Utf8.Name.bytesEq a.1 b.1 then 1 else 0), m),
        x, y, a, b, rfl, ha, hb, by simp only [Utf8.Name.bytesEq_eq], rfl⟩
    | _, _ => none

end CertiLean.EndToEnd.Replay
