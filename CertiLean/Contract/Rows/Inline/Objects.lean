/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ObjectBodies

public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Contract.Rows.Inline.Contracted
public import CertiLean.Contract.Rows.Inline.Counts
public import CertiLean.Contract.Rows.Inline.ObjectReads
public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.EndToEnd.Certify.ArrayCounted

/-!
# The claims of the functions that read arrays

The library certifies calls of the externs of `Array`, `String` and `Thunk` over a contract for each
C function (`Tactic.Certify.ArrayCall.callee_callRunAt`). `refines_array` turns a proof that the
body of such a function does what its contract says into the claim of the body, so that the contract
is no longer trusted for it, and `refines_array_of` does so for an extern whose steps are steps of a
row of the table. The source steps are those of `Source.Model.ArrayOp.table`, with their domains: a
size or an index that is a scalar object, and an index below the size.

* `Objects`: the tie of these calls, the arrays, strings, forced thunks and counts of the state.
* The rows of `Array.size`, `Array.usize`, `Array.getInternalBorrowed`, `Array.ugetBorrowed`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify
open ObjectBody (Shape defined boxed unboxed)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The tie of a call on objects: every array, string and forced thunk of the state is one of the
memory, and the count of every object is the one of its block. -/
def Objects : Tie :=
  fun _ _ => ArrayCall.GatedCountedTie True True True

/-- The tie of a call on objects survives every activity of the C side that keeps the blocks. -/
theorem objects_keep : KeepsPreserveTarget (ArrayCall.GatedCountedTie True True True) := by
  rw [← ArrayCall.GatedArrayCountedTie.withCounts_eq]
  exact KeepsPreserveTarget.withCounts
    (ArrayCall.GatedArrayCountedTie.keepsPreserveTarget True True) 0

/-- The first byte of a word that the memory reads may be compared. -/
theorem validPointer_of_load {memory : Memory.State} {chunk : Clight.MemoryChunk} {block : Block}
    {offset : Int} {v : Value} (load : memory.load chunk block offset = some v)
    (some_byte : 0 < Memory.chunkSize chunk) : memory.validPointer block offset = true := by
  unfold Memory.State.load at load
  split at load
  · next access =>
    simp only [Memory.State.validAccess, Bool.and_eq_true] at access
    have inside : offset < offset + Int.ofNat (Memory.chunkSize chunk) :=
      Int.lt_add_of_pos_right offset (Int.natCast_pos.mpr some_byte)
    have readable := (memory.rangePermission_eq_true_iff _ _ _ _ _ (Int.le_of_lt inside)).mp
      access.1 offset (Int.le_refl _) inside
    unfold Memory.State.validPointer
    unfold Memory.State.hasPermission at readable ⊢
    cases found : memory.permissionAt .current block offset with
    | none => simp [found] at readable
    | some actual => cases actual <;> simp_all [Memory.Permission.implies, Memory.Permission.rank]
  · cases load

/-- The block of every object of a tied state is live. -/
theorem live_of_found {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {strings thunks : Prop} {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : ArrayCall.GatedCountedTie True strings thunks allocation state memory)
    (found : state.heap a = some o) : Live memory (allocation.embedding a) := by
  refine ⟨relation.heapBlockValid found, ?_⟩
  obtain ⟨⟨_, count, -⟩, -⟩ := tied.2 trivial a o found
  exact validPointer_of_load count (by decide)

/-- The contracts of the table are about distinct C functions. -/
theorem arrayEntries_distinct :
    (ArrayCall.arrayEntries.map Contract.Entry.external).Nodup := by
  decide +kernel

/-- The object at the first address of a call that passes one object to read. -/
theorem found_first {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {rest : List CertiLean.Runtime.Value}
    (lookup : state.heap a = some o) :
    ∀ i ∈ [0], ∀ b, (CertiLean.Runtime.Value.heap a :: rest)[i]? = some (.heap b) →
      ∃ o, state.heap b = some o := by
  intro i inside b at_i
  cases List.mem_singleton.mp inside
  cases at_i
  exact ⟨o, lookup⟩

/-- **The claim of an extern whose C function does what the contract of a row of the array table
says.** Each step of the extern is a step of the row on arguments that the C call passes in the same
way (`sound`). The body has the parameters of the C function of the row (`callee`, `types`), and the
step of the row finds an object at each address that the C call passes at one of the positions
`objects` (`found`). -/
theorem refines_array_of (op : ArrayOp) {step : Step} {code : Code} {entry : Contract.Entry}
    (member : entry ∈ ArrayCall.arrayEntries) {resultType : Clight.CType}
    (callee : ArrayCall.callee op = .external entry.external
      (code.function.parameters.map Prod.snd) resultType Clight.defaultCallingConvention)
    (types : ArrayCall.calleeParameters op = code.function.parameters.map Prod.snd)
    (sound : ∀ {arguments state finalState result}, step arguments state finalState result →
      ∃ others, presentBy op.dropped others = presentBy code.dropped arguments ∧
        ArrayOp.table.Step op others state finalState result) (objects : List Nat)
    (found : ∀ {arguments state finalState result},
      ArrayOp.table.Step op arguments state finalState result → ∀ i ∈ objects, ∀ a,
        (presentBy op.dropped arguments)[i]? = some (.heap a) → ∃ o, state.heap a = some o)
    (meets : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}, code.In program →
        DataRuntimeIncludes runtime program ids →
          ContractLayer.IncludesOf code.contracts runtime ghost →
            Meets Live objects program runtime ghost code.function entry)
    (foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol)
    (covered : Covers step Objects code) :
    Refines step Objects code :=
  refines_of_meets arrayEntries_distinct member objects_keep
    (fun includes _ _ _ _ taken => by
      obtain ⟨_, same, taken⟩ := sound taken
      rw [← callee, ← types, ← same]
      exact ArrayCall.callee_callRunAt includes op (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) taken trivial)
    objects
    (fun taken _ _ _ _ relation tied i inside a at_i => by
      obtain ⟨_, same, taken⟩ := sound taken
      rw [← same] at at_i
      obtain ⟨o, lookup⟩ := found taken i inside a at_i
      exact live_of_found relation tied lookup)
    meets foreign covered

/-- **The claim of an extern of the array table whose C function does what its contract says.** -/
theorem refines_array (op : ArrayOp) {code : Code} {entry : Contract.Entry}
    (member : entry ∈ ArrayCall.arrayEntries) {resultType : Clight.CType}
    (callee : ArrayCall.callee op = .external entry.external
      (code.function.parameters.map Prod.snd) resultType Clight.defaultCallingConvention)
    (types : ArrayCall.calleeParameters op = code.function.parameters.map Prod.snd)
    (dropped : code.dropped = op.dropped) (objects : List Nat)
    (found : ∀ {arguments state finalState result},
      ArrayOp.table.Step op arguments state finalState result → ∀ i ∈ objects, ∀ a,
        (presentBy op.dropped arguments)[i]? = some (.heap a) → ∃ o, state.heap a = some o)
    (meets : ∀ {program : CheckedProgram} {runtime : Runtime.Interface}
      {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}, code.In program →
        DataRuntimeIncludes runtime program ids →
          ContractLayer.IncludesOf code.contracts runtime ghost →
            Meets Live objects program runtime ghost code.function entry)
    (foreign : ∀ contract ∈ code.contracts, contract.spec.name ≠ code.symbol)
    (covered : Covers (ArrayOp.table.Step op) Objects code) :
    Refines (ArrayOp.table.Step op) Objects code :=
  refines_array_of op member callee types (fun taken => ⟨_, by rw [dropped], taken⟩) objects found
    meets foreign covered

/-! ## The sample -/

open CertiLean.Runtime (stringRuntimeBytes) in
open Sample in
/-- The tie of the arrays, strings and thunks holds. -/
theorem Sample.tied : Objects Sample.ghost Sample.allocation Sample.allocation Sample.state Sample.memory := by
  refine ⟨⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩, fun _ => counts⟩
  · refine fun a o size capacity elements found => all (P := fun a o => ∀ size capacity elements,
      o.payload = .array size capacity elements →
      ∃ values : List Value, ArrayCall.ArrayBlock memory (allocation.embedding a)
        o.header.references size capacity values ∧
          ∀ i (he : i < elements.length) (hv : i < values.length),
            allocation.ValueRelation elements[i] values[i]) ?_ nofun nofun nofun nofun a o found
      size capacity elements
    rintro _ _ _ ⟨⟩
    refine ⟨[.long 1], ⟨⟨⟨0, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide,
      by decide⟩, rfl, ?_, fun _ => ⟨by decide +kernel, ?_⟩, fun _ => by decide +kernel⟩, ?_⟩
    · intro i below
      match i, below with
      | 0, _ => exact show memory.load .int64 (block 0) 24 = some (.long 1) by decide +kernel
    · intro i below
      match i, below with
      | 0, _ =>
        exact show memory.validAccess .int64 (block 0) 24 .writable = true by decide +kernel
    · intro i below _
      match i, below with
      | 0, _ => exact ⟨.tagged 0 (by decide), trivial⟩
  · refine fun a o size capacity length bytes found => all (P := fun a o =>
      ∀ size capacity length bytes, o.payload = .string size capacity length bytes →
        ∃ text : String, stringRuntimeBytes text = bytes ∧ ObjectReading.strings.holds memory text
          (.pointer (allocation.embedding a) Offset.zero)) nofun nofun nofun ?_ nofun a o found
      size capacity length bytes
    rintro _ _ _ _ ⟨⟩
    exact ⟨"a", by decide +kernel, ObjectReading.ofRep ⟨_, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨2, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩⟩
  · refine fun a o value closure found => all (P := fun a o => ∀ value closure,
      o.payload = .thunk (some value) closure → ∃ word,
        memory.load .int64 (allocation.embedding a) 8 = some word ∧
          allocation.ValueRelation value word) nofun nofun nofun nofun ?_ a o found value closure
    rintro _ _ ⟨⟩
    exact ⟨.long 1, by decide +kernel, .tagged 0 (by decide), trivial⟩

/-! ## Arrays -/

namespace Array

/-- `lean_to_array`. -/
def cast : Clight.Ident × Clight.GlobDef := defined Shape.array.castName Shape.array.cast

/-- `lean_array_size`. -/
def sizeWord : Clight.Ident × Clight.GlobDef :=
  defined "lean_array_size" (Shape.array.word "m_size")

/-- `lean_array_get_core`. -/
def core : Clight.Ident × Clight.GlobDef := defined "lean_array_get_core" ObjectBody.arrayGetCore

/-- The field `m_size`. -/
def sizeField : Field where
  struct := cName Shape.array.struct
  name := cName "m_size"
  offset := 8

/-- The field `m_data`. -/
def dataField : Field where
  struct := cName Shape.array.struct
  name := cName "m_data"
  offset := 24

/-- `lean_array_get_size`. -/
def size : Code where
  symbol := "lean_array_get_size"
  function := boxed "a" "lean_array_size" (Shape.array.word "m_size")
  callees := [sizeWord, cast, box]
  fields := [sizeField]
  dropped := ArrayOp.size.dropped

/-- `lean_array_size`. -/
def usize : Code where
  symbol := "lean_array_size"
  function := Shape.array.word "m_size"
  callees := [cast]
  fields := [sizeField]
  dropped := ArrayOp.usize.dropped

/-- `lean_array_fget_borrowed`. -/
def getBorrowed : Code where
  symbol := "lean_array_fget_borrowed"
  function := unboxed "lean_array_get_core" ObjectBody.arrayGetCore
  callees := [core, cast, unbox]
  fields := [dataField]
  dropped := ArrayOp.getBorrowed.dropped

/-- `lean_array_uget_borrowed`. -/
def ugetBorrowed : Code where
  symbol := "lean_array_uget_borrowed"
  function := ObjectBody.arrayUgetBorrowed
  callees := [core, cast]
  fields := [dataField]
  dropped := ArrayOp.ugetBorrowed.dropped

/-- The size of an array is below `2 ^ 64`. -/
theorem size_small {memory : Memory.State} {block : Block} {n capacity : Nat}
    (fields : Source.Claim.ArrayFields memory block n capacity) : n < 2 ^ 64 := by
  obtain ⟨-, -, -, le, fits⟩ := fields
  unfold Source.Claim.arrayDataOffset at fits
  have words : UInt64.size = 2 ^ 64 := rfl
  omega

/-- An index in bounds is a small number. -/
theorem index_small {memory : Memory.State} {block : Block} {n capacity i : Nat}
    (fields : Source.Claim.ArrayFields memory block n capacity) (below : i < n) :
    i < Source.Model.bound := by
  obtain ⟨-, -, -, le, fits⟩ := fields
  unfold Source.Claim.arrayDataOffset at fits
  have words : UInt64.size = 2 ^ 64 := rfl
  have half : Source.Model.bound = 2 ^ 63 := rfl
  omega

/-- **`lean_array_get_size` implements `Array.size`.** -/
@[inline_row _root_.Array.size]
theorem size_refines : Refines (ArrayOp.table.Step .size) Objects size :=
  refines_array .size (entry := Contract.arraySizeEntry) (by simp [ArrayCall.arrayEntries]) rfl rfl
    rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨block, n, capacity,
        rfl, fields, small, rfl, rfl⟩
      have word : (UInt64.ofNat n).toNat = n := by
        obtain ⟨-, -, -, le, fits⟩ := fields
        unfold Source.Claim.arrayDataOffset at fits
        exact UInt64.toNat_ofNat_of_lt' (by omega)
      have reads := ObjectBody.boxed_reads (runtime := runtime) (parameter := "a") within.nodup
        (within.callee (.head _)) (within.callee (.tail _ (.tail _ (.head _))))
        (by decide +kernel) (by decide +kernel) rfl
        (Shape.array.word_reads within.nodup (within.callee (.tail _ (.head _)))
          (within.offsets _ (.head _)) (by decide +kernel) (valid 0 (.head _) block _ rfl).1
          fields.2.1)
      rw [word] at reads
      exact reads.meets)
    (by simp [size])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0], _, _, ⟨_, 0, _, _, _, _, rfl, rfl, rfl, by decide, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_array_size` implements `Array.usize`.** -/
@[inline_row _root_.Array.usize]
theorem usize_refines : Refines (ArrayOp.table.Step .usize) Objects usize :=
  refines_array .usize (entry := Contract.arrayUsizeEntry) (by simp [ArrayCall.arrayEntries]) rfl
    rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ _ valid - - ⟨block, n, capacity,
        rfl, fields, rfl, rfl⟩
      exact (Shape.array.word_reads within.nodup (within.callee (.head _))
        (within.offsets _ (.head _)) (by decide +kernel) (valid 0 (.head _) block _ rfl).1
        fields.2.1).meets)
    (by simp [usize])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0], _, _, ⟨_, 0, _, _, _, _, rfl, rfl, rfl, by decide, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_array_uget_borrowed` implements `Array.ugetBorrowed`.** -/
@[inline_row _root_.Array.ugetBorrowed]
theorem ugetBorrowed_refines : Refines (ArrayOp.table.Step .ugetBorrowed) Objects ugetBorrowed :=
  refines_array .ugetBorrowed (entry := Contract.arrayUgetBorrowedEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ v valid - nonempty ⟨block, n,
        capacity, i, rfl, fields, below, rfl, load⟩
      have fits : 24 + 8 * i.toNat < 2 ^ 64 := by
        obtain ⟨-, -, -, le, fits⟩ := fields
        unfold Source.Claim.arrayDataOffset at fits
        have : UInt64.size = 2 ^ 64 := rfl
        omega
      exact (ObjectBody.arrayUgetBorrowed_reads within.nodup (within.callee (.head _))
        (ObjectBody.object_casts load nonempty)
        (ObjectBody.arrayGetCore_reads within.nodup (within.callee (.tail _ (.head _)))
          (within.offsets _ (.head _)) (valid 0 (.head _) block _ rfl).1 fits load nonempty)).meets)
    (by simp [ugetBorrowed])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .scalar (.usize 0), .tagged 0], _, .tagged 0,
        ⟨_, 0, _, _, _, _, 0, _, rfl, rfl, rfl, by decide, rfl, trivial, rfl⟩, by passes⟩)

/-- **`lean_array_fget_borrowed` implements `Array.getInternalBorrowed`.** -/
@[inline_row _root_.Array.getInternalBorrowed]
theorem getBorrowed_refines : Refines (ArrayOp.table.Step .getBorrowed) Objects getBorrowed :=
  refines_array .getBorrowed (entry := Contract.arrayGetBorrowedEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory _ v valid - nonempty ⟨block, n,
        capacity, i, rfl, fields, below, rfl, load⟩
      obtain ⟨-, -, -, le, fits⟩ := fields
      unfold Source.Claim.arrayDataOffset at fits load
      have bound : UInt64.size = 2 ^ 64 := rfl
      have small : i < Source.Model.bound := by
        show i < 2 ^ 63
        omega
      have word : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by omega)
      exact (ObjectBody.unboxed_updates within.nodup (within.callee (.head _))
        (within.callee (.tail _ (.tail _ (.head _)))) (by decide +kernel) rfl small
        (ObjectBody.object_casts load nonempty)
        (ObjectBody.arrayGetCore_reads within.nodup (within.callee (.tail _ (.head _)))
          (within.offsets _ (.head _)) (valid 0 (.head _) block _ rfl).1 (by rw [word]; omega)
          (by rw [word]; exact load) nonempty)).meets)
    (by simp [getBorrowed])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0], _, .tagged 0,
        ⟨_, 0, _, _, _, _, 0, _, rfl, rfl, rfl, by decide, rfl, trivial, rfl⟩, by passes⟩)

end Array

end CertiLean.Tactic.Header.Inline
