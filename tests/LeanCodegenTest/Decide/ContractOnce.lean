/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegenTest.Codegen.OnceRead

/-!
# Tests for the contract route at once reads and constructor allocations

`Std.Time.Timestamp.instOfNat` (Std.Time.DateTime.Timestamp), `Std.Time.WallTime.instOfNat`
(Std.Time.DateTime.WallTime) and `Std.Time.instOfNatDuration` (Std.Time.Duration) compile to the
body `let x_2 := Int.ofNat x_1; let x_3 := c; inc x_3; let x_4 := ctor_0[Std.Time.Duration.mk]
x_2 x_3; ret x_4`: a call of `Int.ofNat` (the lowered `lean_nat_to_int`), the once read of the
closed term `c` of `Int.ofNat 0` (`lean_obj_once`), a persistent increment of it and the
allocation of a constructor with two fields. `certify_codegen` takes only functions compiled in
its own module, so the inputs here are the same shapes made in this module:

* `Pair.ofNat` reads the closed term `Pair.isZero._closed_0` of another declaration, as
  `Timestamp.instOfNat` reads `Std.Time.instReprTimestamp.repr._redArg._closed_14`;
* `Pair.ofNatFive` reads its own closed term `Pair.ofNatFive._closed_0`;
* `instOfNatPair` is an `OfNat` instance with that body, as the three rows are;
* `Pair.ofNats` allocates the constructor of two calls of `Int.ofNat`, with no once read.

`ContractLine.check` takes the persistent increment and the constructor allocation, and the
contract route certifies the first three at their once reads (`Tactic.Codegen.ContractOnce`):
`f.codegen.body_ready` states `CalleeBodyReadyWith` at the table `f.codegen.cells` of the closed
terms read, over `Closing.Input.contractCellFunctions`, and `f.codegen.refines : ∀ value, (∀ entry
∈ f.codegen.cells, GeneratedValueType (value entry.1) entry.2.1) →
EndToEnd.ContractOnceCallRefines ...`
(`Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked`):
claim level 1 under the contract scope and the premise that the once cells read are warm
(`OnceStatics.Warm` of the caller world). It certifies `Pair.ofNats` with
`EndToEnd.ContractCallRefines`. It does not take `Pair.twice`, whose body increments the
constructor it allocates (a nonpersistent `inc`, which `ContractLine.check` rejects): certify
rejects it before the kernel evaluation (G).

The premises `MpzTied` and `OnceStatics.Warm` of `ContractOnceCallRefines` hold together:
`MpzTied` holds at the ghost `MpzGhost.withWord allocation state.heap` at the entry world
`allocation`, at every state and memory (`MpzGhost.withWord_mpzTied`), so at the warm instance
`Codegen.OnceRead.onceHeap_warm`.
-/

namespace LeanCodegenTest.Decide.ContractOnce

/-- Two integers, as `Std.Time.Duration` is (its proof field is erased). -/
structure Pair where
  first : Int
  second : Int

/-- Whether the second integer is `0`: its body reads the closed term `Pair.isZero._closed_0` of
`Int.ofNat 0`. -/
def Pair.isZero (p : Pair) : Bool := p.second == 0

/-- The pair of `n` and `0`, as `Std.Time.Timestamp.instOfNat` is: its body calls `Int.ofNat`,
reads the closed term `Pair.isZero._closed_0`, increments it and allocates the pair. -/
def Pair.ofNat (n : Nat) : Pair := ⟨Int.ofNat n, 0⟩

/-- The pair of `n` and `5`: its body reads its own closed term `Pair.ofNatFive._closed_0`. -/
def Pair.ofNatFive (n : Nat) : Pair := ⟨Int.ofNat n, 5⟩

/-- The numerals of `Pair`, as `Std.Time.WallTime.instOfNat` is for `WallTime`. -/
instance instOfNatPair {n : Nat} : OfNat Pair n := ⟨⟨Int.ofNat n, 0⟩⟩

/-- The pair of `n` and `m`: a constructor allocation with no once read. -/
def Pair.ofNats (n m : Nat) : Pair := ⟨Int.ofNat n, Int.ofNat m⟩

/-- The pair `Pair.ofNat n` twice: its body increments the pair it allocates. -/
def Pair.twice (n : Nat) : Pair × Pair := let p : Pair := ⟨Int.ofNat n, 0⟩; (p, p)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Pair.ofNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Pair.ofNatFive

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen instOfNatPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Pair.ofNats

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegenTest.Decide.ContractOnce.Pair.twice (witness hole, without node checks): let _x.4 := Int.ofNat n.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen Pair.twice

/-- The table of `Pair.ofNat` holds the closed term of the other declaration. -/
example : Pair.ofNat.codegen.cells.map (·.1) =
    [`LeanCodegenTest.Decide.ContractOnce.Pair.isZero._closed_0] := rfl

/-- The table of `Pair.ofNatFive` holds its own closed term. -/
example : Pair.ofNatFive.codegen.cells.map (·.1) =
    [`LeanCodegenTest.Decide.ContractOnce.Pair.ofNatFive._closed_0] := rfl

/-- The claim of `Pair.ofNat`: at every value of the closed terms read typed by their IR types,
its Clight function refines its body under the contracts from a caller world whose once cells
read are warm. -/
example : ∀ value : Lean.Name → LeanCodegen.Runtime.Value,
    (∀ entry ∈ Pair.ofNat.codegen.cells,
      LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1)
        entry.2.1) →
    LeanCodegen.EndToEnd.ContractOnceCallRefines Pair.ofNat.codegen.program
      ⟨Pair.ofNat.codegen.cells.map fun entry => (entry.1, entry.2.2), value⟩
      Pair.ofNat.codegen.function Pair.ofNat.codegen.declaration Pair.ofNat.codegen.code :=
  Pair.ofNat.codegen.refines

/-- The claim of the instance `instOfNatPair`, as that of `Pair.ofNat`. -/
example : ∀ value : Lean.Name → LeanCodegen.Runtime.Value,
    (∀ entry ∈ instOfNatPair.codegen.cells,
      LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1)
        entry.2.1) →
    LeanCodegen.EndToEnd.ContractOnceCallRefines instOfNatPair.codegen.program
      ⟨instOfNatPair.codegen.cells.map fun entry => (entry.1, entry.2.2), value⟩
      instOfNatPair.codegen.function instOfNatPair.codegen.declaration
      instOfNatPair.codegen.code :=
  instOfNatPair.codegen.refines

/-- The claim of `Pair.ofNats`, with no once cell. -/
example : LeanCodegen.EndToEnd.ContractCallRefines Pair.ofNats.codegen.program
    Pair.ofNats.codegen.function Pair.ofNats.codegen.declaration Pair.ofNats.codegen.code :=
  Pair.ofNats.codegen.refines

open LeanCodegen.CompCert.V318.Concrete.Runtime in
/-- The premises `MpzTied`, at the entry world `allocation` and the ghost
`MpzGhost.withWord allocation state.heap`, and `OnceStatics.Warm` of `ContractOnceCallRefines`
hold together whenever the world, the state and the memory are those of a warm instance. -/
example {input : LeanCodegen.CompCert.V318.Clight.ProgramInput} {statics : OnceStatics}
    {reserved allocation memory} (state : LeanCodegen.Runtime.State)
    (warm : statics.Warm input reserved allocation memory) :
    MpzTied (MpzGhost.withWord allocation state.heap) allocation allocation state memory ∧
      statics.Warm input reserved allocation memory :=
  ⟨MpzGhost.withWord_mpzTied allocation state memory, warm⟩

open LeanCodegen.CompCert.V318.Concrete.Runtime in
/-- The two premises hold together at the warmed memory of `Codegen.OnceRead.onceHeapInput`, at
every state (`Codegen.OnceRead.onceHeap_warm`). -/
example (state : LeanCodegen.Runtime.State) :
    ∃ warmed, Codegen.OnceRead.heapWarmedMemory = some warmed ∧
      MpzTied (MpzGhost.withWord (BlockAllocation.identity warmed) state.heap)
        (BlockAllocation.identity warmed) (BlockAllocation.identity warmed) state warmed ∧
      (OnceStatics.mk [(`c, Codegen.OnceRead.slotIdent, Codegen.OnceRead.cellIdent)]
          fun _ => .heap Codegen.OnceRead.objectAddress).Warm Codegen.OnceRead.onceHeapInput
        Codegen.OnceRead.onceReserved (BlockAllocation.identity warmed) warmed := by
  obtain ⟨_, _, warmed, _, _, _, memoryEq, warm⟩ := Codegen.OnceRead.onceHeap_warm
  exact ⟨warmed, memoryEq, MpzGhost.withWord_mpzTied _ state warmed, warm⟩

end LeanCodegenTest.Decide.ContractOnce
