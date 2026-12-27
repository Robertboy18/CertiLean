/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Scalar.Reads
public import CertiLean.Tactic.Certify.PayloadTie

/-!
# Scalar array reads in Clight

For either element layout and either index convention the represented array
supplies every load. Each read preserves the memory and the caller's invariant.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (ScalarKind ScalarIndex)
open CertiLean.Tactic.Certify.ByteArrayCall

/-- Only arrays of the selected width impose a condition on memory. -/
def Held (k : ScalarKind) (payload : CertiLean.Runtime.Payload) (memory : Memory.State)
    (value : Value) : Prop :=
  ∀ size capacity bytes, payload = .scalarArray k.width size capacity bytes →
    k.rep.holds memory (k.elements bytes) value

/-- The size and payload are recovered by loads on a single block. -/
theorem held_agrees (k : ScalarKind) : HeldAgrees (Held k) := by
  intro payload memory later block held agreement size capacity bytes same
  exact ScalarKind.holds_agrees (held size capacity bytes same) agreement

/-- A fresh constructor is never a scalar array. All other frame laws follow
from agreement on the loaded block. -/
theorem keeps (k : ScalarKind) (ids : ProjectionHeaderClight.Identifiers) :
    TieKeeps ids (PayloadTie (Held k)) :=
  PayloadTie.keeps (held_agrees k) (fun _ _ _ _ _ _ _ eq => by
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at eq) ids

/-- The value relation fixes the representation of every supplied index. -/
theorem arguments (idx : ScalarIndex) {allocation : BlockAllocation} :
    ∀ {indices : List Nat} {targets : List Value},
      allocation.ArgumentsRelation (indices.map idx.source) targets →
        targets = indices.map idx.encode
  | [], _, related => by cases related; rfl
  | _ :: _, _, related => by
    simp only [List.map_cons] at related
    cases related with
    | cons head rest =>
      obtain rfl := arguments idx rest
      obtain ⟨representation, -⟩ := head
      cases idx <;> cases representation <;> rfl

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
  {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
  {o : CertiLean.Runtime.HeapObject} {n c : Nat} {bytes : List UInt8}

/-- A defined result on the source elements runs at every related world.
Well-formedness ties the byte length to the number of elements. -/
theorem run (k : ScalarKind) (idx : ScalarIndex)
    {symbol : String} {resultType : Clight.CType} {arity : Nat}
    {read : List k.Element → List Nat → Option Value}
    {indices : List Nat} {value : Value} {result : CertiLean.Runtime.Value}
    (tied : ∀ {allocation s m}, good allocation s m → PayloadTie (Held k) allocation s m)
    (includes :
      ContractLayer.IncludesOf [Contract.ScalarArray.entry k idx symbol resultType arity read]
        runtime ghost)
    (found : state.heap a = some o) (payload : o.payload = .scalarArray k.width n c bytes)
    (small : ∀ i ∈ indices, i < idx.limit)
    (reads : (k.elements bytes).length = n → read (k.elements bytes) indices = some value)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.ScalarArray.entry k idx symbol resultType arity read).external parameterTypes
      resultTyped (.heap a :: indices.map idx.source) state state result := by
  intro reserved allocation memory targets relation tie _ args _
  cases args with
  | cons pointer rest =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain rfl := arguments idx rest
    have valid := relation.sourceWellFormed.validObjects a o found
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    exact ⟨_, value, memory, allocation, includes.exact (List.mem_singleton_self _)
      ⟨_, _, indices, rfl, tied tie a o found n c bytes payload, small,
        reads (ScalarKind.length valid.2.2.2.2.2), rfl⟩,
      BlockAllocation.Extends.refl allocation, Memory.State.PreservesReservedBlocks.refl _ _,
      relation, tie, related allocation, typed⟩

/-- Reading `m_size` returns the count in either form for both element formats. -/
theorem size (k : ScalarKind) (form : ScalarIndex) (symbol : String)
    (tied : ∀ {allocation s m}, good allocation s m → PayloadTie (Held k) allocation s m)
    (includes : ContractLayer.IncludesOf [Contract.ScalarArray.sizeEntry k form symbol] runtime ghost)
    (found : state.heap a = some o) (payload : o.payload = .scalarArray k.width n c bytes)
    (small : n < form.limit) (typed : resultTyped (form.source n)) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.ScalarArray.sizeEntry k form symbol).external parameterTypes resultTyped [.heap a]
      state state (form.source n) :=
  run k form (indices := []) (value := form.encode n) tied includes found payload
    (fun _ h => absurd h List.not_mem_nil)
    (fun h => by simp only [Contract.ScalarArray.size, h, ite_eq_left small])
    (fun _ => by
      cases form with
      | boxed => exact ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩
      | word => exact ⟨.usize _, trivial⟩)
    typed

/-- A runtime with the contract of `lean_sarray_size` has it at the arrays of each format. -/
theorem includes_size (k : ScalarKind)
    (includes : ContractLayer.IncludesOf [Contract.scalarArraySizeEntry] runtime ghost) :
    ContractLayer.IncludesOf [Contract.ScalarArray.sizeEntry k .word "lean_sarray_size"] runtime
      ghost :=
  .of_calls fun member _ _ _ _ rule => by
    obtain rfl := List.mem_singleton.mp member
    exact includes.exact (entry := Contract.scalarArraySizeEntry) (.head _) ⟨k, rule⟩

/-- An in-bounds index returns the selected scalar with all bits preserved. -/
theorem get (k : ScalarKind) (idx : ScalarIndex) (symbol : String) (resultType : Clight.CType)
    {i : Nat} {x : k.Element}
    (tied : ∀ {allocation s m}, good allocation s m → PayloadTie (Held k) allocation s m)
    (includes : ContractLayer.IncludesOf
      [Contract.ScalarArray.entry k idx symbol resultType 1 (Contract.ScalarArray.get k)]
      runtime ghost)
    (found : state.heap a = some o) (payload : o.payload = .scalarArray k.width n c bytes)
    (small : i < idx.limit) (got : (k.elements bytes)[i]? = some x)
    (typed : resultTyped (.scalar (k.scalar x))) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.ScalarArray.entry k idx symbol resultType 1 (Contract.ScalarArray.get k)).external
      parameterTypes resultTyped [.heap a, idx.source i] state state (.scalar (k.scalar x)) :=
  run k idx (indices := [i]) (value := k.value x) tied includes found payload
    (fun _ h => List.mem_singleton.mp h ▸ small)
    (fun _ => by simp only [Contract.ScalarArray.get, got, Option.map_some])
    (fun _ => by
      cases k with
      | byte => exact ⟨.uint8 _, trivial⟩
      | float => exact ⟨.floatBits _, trivial⟩)
    typed

end CertiLean.Tactic.Certify.ScalarArrayCall
