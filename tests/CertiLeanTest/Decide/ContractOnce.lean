/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.OnceRead
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for the contract route at once reads and constructor allocations

`Std.Time.Timestamp.instOfNat` (Std.Time.DateTime.Timestamp), `Std.Time.WallTime.instOfNat`
(Std.Time.DateTime.WallTime) and `Std.Time.instOfNatDuration` (Std.Time.Duration) compile to the
body `let x_2 := Int.ofNat x_1; let x_3 := c; inc x_3; let x_4 := ctor_0[Std.Time.Duration.mk]
x_2 x_3; ret x_4`: a call of `Int.ofNat` (the lowered `lean_nat_to_int`), the once read of the
closed term `c` of `Int.ofNat 0` (`lean_obj_once`), a persistent increment of it and the
allocation of a constructor with two fields. `certilean` takes only functions compiled in
its own module, so the inputs here are the same shapes made in this module:

* `Pair.ofNat` reads the closed term `Pair.isZero._closed_0` of another declaration, as
  `Timestamp.instOfNat` reads `Std.Time.instReprTimestamp.repr._redArg._closed_14`;
* `Pair.ofNatFive` reads its own closed term `Pair.ofNatFive._closed_0`;
* `instOfNatPair` is an `OfNat` instance with that body, as the three rows are;
* `Pair.ofNats` allocates the constructor of two calls of `Int.ofNat`, with no once read.

`ContractLine.check` takes the persistent increment and the constructor allocation, and the
contract route certifies the first three at their once reads (`Tactic.Certify.ContractOnce`):
`f.certified.body_ready` states `CalleeBodyReadyWith` at the table `f.certified.cells` of the closed
terms read, over `Closing.Input.contractCellFunctions`, and `f.certified.refines : ∀ value, (∀ entry
∈ f.certified.cells, GeneratedValueType (value entry.1) entry.2.1) →
EndToEnd.ContractOnceCallRefines ...`
(`Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`):
compiler IR → C refinement under the contract scope and the premise that the once cells read are warm
(`OnceStatics.Warm` of the caller world). It certifies `Pair.ofNats` with
`EndToEnd.ContractCallRefines`. It does not take `Pair.twice`, whose body increments the
constructor it allocates (a nonpersistent `inc`, which `ContractLine.check` rejects): the
earlier routes reject it before the kernel evaluation (G, pinned by `certilean_before_passes`), and
the counted route, one of the last passes, certifies it.

The premises `MpzTied` and `OnceStatics.Warm` of `ContractOnceCallRefines` hold together:
`MpzTied` holds at the ghost `MpzGhost.withWord allocation state.heap` at the entry world
`allocation`, at every state and memory (`MpzGhost.withWord_mpzTied`), so at the warm instance
`Certify.OnceRead.onceHeap_warm`.
-/

namespace CertiLeanTest.Decide.ContractOnce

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
certilean Pair.ofNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pair.ofNatFive

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instOfNatPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pair.ofNats

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Decide.ContractOnce.Pair.twice (witness hole): let _x.4 := Int.ofNat n.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Decide.ContractOnce.Pair.twice.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Pair.twice.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Pair.twice.certified.input.programCertificate Pair.twice.certified.program (CertiLean.EndToEnd.dispatcher Pair.twice.certified.program) CertiLean.EndToEnd.dispatcherIds [Pair.twice.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Pair.twice.certified.declaration])) Pair.twice.certified.input.functions (Pair.twice.certified.ready.callee Pair.twice.certified.program (CertiLean.EndToEnd.dispatcher Pair.twice.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Pair.twice

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Pair.twice
example := (Pair.twice.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ .none false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry))

/-- The table of `Pair.ofNat` holds the closed term of the other declaration. -/
example : Pair.ofNat.certified.cells.map (·.1) =
    [`CertiLeanTest.Decide.ContractOnce.Pair.isZero._closed_0] := rfl

/-- The table of `Pair.ofNatFive` holds its own closed term. -/
example : Pair.ofNatFive.certified.cells.map (·.1) =
    [`CertiLeanTest.Decide.ContractOnce.Pair.ofNatFive._closed_0] := rfl

/-- The claim of `Pair.ofNat`: at every value of the closed terms read typed by their IR types,
its Clight function refines its body under the contracts from a caller world whose once cells
read are warm. -/
example : ∀ value : Lean.Name → CertiLean.Runtime.Value,
    (∀ entry ∈ Pair.ofNat.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1)
        entry.2.1) →
    CertiLean.EndToEnd.ContractOnceCallRefines Pair.ofNat.certified.program
      ⟨Pair.ofNat.certified.cells.map fun entry => (entry.1, entry.2.2), value⟩
      Pair.ofNat.certified.function Pair.ofNat.certified.declaration Pair.ofNat.certified.code :=
  Pair.ofNat.certified.refines

/-- The claim of the instance `instOfNatPair`, as that of `Pair.ofNat`. -/
example : ∀ value : Lean.Name → CertiLean.Runtime.Value,
    (∀ entry ∈ instOfNatPair.certified.cells,
      CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1)
        entry.2.1) →
    CertiLean.EndToEnd.ContractOnceCallRefines instOfNatPair.certified.program
      ⟨instOfNatPair.certified.cells.map fun entry => (entry.1, entry.2.2), value⟩
      instOfNatPair.certified.function instOfNatPair.certified.declaration
      instOfNatPair.certified.code :=
  instOfNatPair.certified.refines

/-- The claim of `Pair.ofNats`, with no once cell. -/
example : CertiLean.EndToEnd.ContractCallRefines Pair.ofNats.certified.program
    Pair.ofNats.certified.function Pair.ofNats.certified.declaration Pair.ofNats.certified.code :=
  Pair.ofNats.certified.refines

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The premises `MpzTied`, at the entry world `allocation` and the ghost
`MpzGhost.withWord allocation state.heap`, and `OnceStatics.Warm` of `ContractOnceCallRefines`
hold together whenever the world, the state and the memory are those of a warm instance. -/
example {input : CertiLean.CompCert.V318.Clight.ProgramInput} {statics : OnceStatics}
    {reserved allocation memory} (state : CertiLean.Runtime.State)
    (warm : statics.Warm input reserved allocation memory) :
    MpzTied (MpzGhost.withWord allocation state.heap) allocation allocation state memory ∧
      statics.Warm input reserved allocation memory :=
  ⟨MpzGhost.withWord_mpzTied allocation state memory, warm⟩

open CertiLean.CompCert.V318.Concrete.Runtime in
/-- The two premises hold together at the warmed memory of `Certify.OnceRead.onceHeapInput`, at
every state (`Certify.OnceRead.onceHeap_warm`). -/
example (state : CertiLean.Runtime.State) :
    ∃ warmed, Certify.OnceRead.heapWarmedMemory = some warmed ∧
      MpzTied (MpzGhost.withWord (BlockAllocation.identity warmed) state.heap)
        (BlockAllocation.identity warmed) (BlockAllocation.identity warmed) state warmed ∧
      (OnceStatics.mk [(`c, Certify.OnceRead.slotIdent, Certify.OnceRead.cellIdent)]
          fun _ => .heap Certify.OnceRead.objectAddress).Warm Certify.OnceRead.onceHeapInput
        Certify.OnceRead.onceReserved (BlockAllocation.identity warmed) warmed := by
  obtain ⟨_, _, warmed, _, _, _, memoryEq, warm⟩ := Certify.OnceRead.onceHeap_warm
  exact ⟨warmed, memoryEq, MpzGhost.withWord_mpzTied _ state warmed, warm⟩

end CertiLeanTest.Decide.ContractOnce
