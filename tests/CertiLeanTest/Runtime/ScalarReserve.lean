/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Closing.Route.CellTable

/-!
# Empty scalar arrays

Check both generated claims, the float runtime entry and the exact boundary
of each capacity domain. A rejected capacity must leave no replay result.
-/

open CertiLean CertiLean.Source.Model CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Tactic.Header.Inline

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean ByteArray.emptyWithCapacity

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean FloatArray.emptyWithCapacity

/-- Both wrappers use the same relation for their respective element widths. -/
example (k : ScalarKind) : Refines k.Reserve (Scalars k) (ScalarArray.reserve k) := by
  cases k
  · exact ByteArray.emptyWithCapacity.certified.refines
  · exact FloatArray.emptyWithCapacity.certified.refines

section

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline CertiLean.EmitC

/-- The calls of an allocator that always finds the word `left` at byte 4 of the new block. -/
def Leaves (left : UInt32) (base : Interface) (external : Clight.ExternalFunction) (args : List Value)
    (m : Memory.State) (t : base.Trace) (v : Value) (out : Memory.State) : Prop :=
  external = allocObjectEntry.external ∧ t = base.emptyTrace ∧
    ∃ size : Nat, args = [.long (UInt64.ofNat size)] ∧ v = .pointer m.nextBlock Offset.zero ∧
      objectMemory m size (allocatedWord 0 left) = some out

/-- **An allocator that always finds the word `left` meets the contract**, for every `left`. -/
theorem leaves_includes (left : UInt32) (base : Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [allocObjectEntry] (externalUnion base (Leaves left base)) ghost := by
  refine ⟨fun member part is args m _ _ rule _ => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  obtain rfl : part = .all := is
  obtain ⟨size, rfl, large, fits, -⟩ := rule
  obtain ⟨out, made, -⟩ := objectMemory_exists m large (allocatedWord 0 left)
  exact ⟨_, out, ⟨size, rfl, large, fits, rfl, left, made⟩, trivial,
    .inr ⟨rfl, rfl, size, rfl, rfl, made⟩⟩

/-- **Both wrappers return the same object whatever word the allocator finds**: the header is that of an
allocation that finds 0. -/
theorem reserve_leaves (left : UInt32) {kind : ScalarKind} {program : CheckedProgram} {base : Interface}
    (ghost : MpzGhost) (within : (ScalarArray.reserve kind).In program)
    (layer : IsScalarRuntimeLayer.Includes (externalUnion base (Leaves left base)))
    {c : Nat} (small : c < kind.capacityLimit) (m : Memory.State) :
    Returned program (externalUnion base (Leaves left base)) (ScalarArray.reserve kind).function
      [.long (taggedWord c)] m
      (New (24 + kind.width * c)
        (headerWord (sizeFieldCarrier 0) ObjectBody.Made.scalars.tag (UInt32.ofNat kind.width))
        (.long 0) (.long (UInt64.ofNat c)) m) :=
  ScalarArray.reserve_returns within layer (leaves_includes left base ghost) small m

/-- Where the memory had `0xffffffff`, the allocator clears `m_cs_sz` only, and the wrapper writes the tag
and the width of the elements over the other bytes. -/
example : allocatedWord 0 0xffffffff = 0xffff0000 ∧
    headerWord (allocatedWord 0 0xffffffff) ObjectBody.Made.scalars.tag 8 = 0xf8080000 := by
  decide +kernel

#assert_axioms leaves_includes reserve_leaves

end

/-- The validator resolves the external call by the actual Lean declaration. -/
example : contract_rows% [FloatArray.emptyWithCapacity] = [floatArrayEmptyEntry] := rfl

/-- The two accepted capacities stop just below the tag and byte extent limits. -/
example (s : Runtime.State) :
    CellReplay.table ``ByteArray.emptyWithCapacity [.tagged 9223372036854775807] s =
      some (s.allocate (ScalarKind.byte.empty 9223372036854775807)) ∧
    CellReplay.table ``FloatArray.emptyWithCapacity [.tagged 2305843009213693948] s =
      some (s.allocate (ScalarKind.float.empty 2305843009213693948)) := ⟨rfl, rfl⟩

/-- A non-scalar capacity and an overflowing allocation cannot take these returning branches. -/
example (s : Runtime.State) :
    CellReplay.table ``ByteArray.emptyWithCapacity [.tagged 9223372036854775808] s = none ∧
    CellReplay.table ``FloatArray.emptyWithCapacity [.tagged 2305843009213693949] s = none :=
  ⟨rfl, rfl⟩
