/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Exact.String
public import CertiLean.Runtime.RefCount.ScalarRelease
public import CertiLean.Tactic.Certify.String.Drops

/-! # Measuring a string and consuming its owned reference -/

@[expose] public section

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

namespace CertiLean.Tactic.Certify.StringCall

/-- Releasing the last scalar reference preserves both string data and
allocator headers for subsequent reads and drops, and frames caller blocks. -/
theorem StringTie.releaseLast {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {s : CertiLean.Runtime.State} {memory : Memory.State}
    {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {k : CertiLean.Runtime.SpecialTag}
    {headroom : Nat}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation s memory)
    (counts : CountsReady headroom allocation s memory)
    (strings : StringTie allocation s memory)
    (headers : PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation s memory)
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded 1)
    (scalar : o.payload.ScalarOf k) (alone : s.heapRefs a = 0) :
    ∃ later, DecRefRuntimeLayer.Release memory (allocation.embedding a) later ∧
      GeneratedFunctionStateRelation ids composites locals allocation (s.eraseObject a) later ∧
      CountsReady headroom allocation (s.eraseObject a) later ∧
      StringTie allocation (s.eraseObject a) later ∧
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation (s.eraseObject a) later ∧
      ∀ block, LocalBlock locals block → memory.AgreesAt later block := by
  have final : o.header.references.Final := by rw [single]; exact .singleThreaded
  obtain ⟨later, cold, rel, counts', keeps, frame, _⟩ :=
    relation.exists_coldRelease counts found final
      (CertiLean.Runtime.ReleaseReady.scalarLast found single scalar alone).kinds
      (.scalarLast found single scalar) nofun nofun (fun _ => headers)
  have laws := StringTie.withScalarHeaders ids
  obtain ⟨strings', headers'⟩ := keeps _ laws.decrement laws.release ⟨strings, headers⟩
  obtain ⟨rc, read, encoded⟩ := (counts a o found).1
  have drop : DecRefRuntimeLayer.Release memory (allocation.embedding a) later := by
    rcases final.encodes_eq encoded with rfl | rfl <;> exact .cold read (by decide) (by decide) cold
  exact ⟨later, drop, rel, counts', strings', headers', frame⟩

/-- A positive single-threaded count selects either deletion or one count
write. Only deletion requires a side condition on incoming references. -/
theorem StringTie.dropScalar {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {s : CertiLean.Runtime.State} {memory : Memory.State}
    {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {k : CertiLean.Runtime.SpecialTag}
    {headroom n : Nat}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation s memory)
    (counts : CountsReady headroom allocation s memory)
    (strings : StringTie allocation s memory)
    (headers : PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation s memory)
    (found : s.heap a = some o) (refs : o.header.references = .singleThreaded (n + 1))
    (scalar : o.payload.ScalarOf k) (alone : n = 0 → s.heapRefs a = 0) :
    ∃ next later, CertiLean.Runtime.SynchronousRelease [.heap a] s [] next ∧
      DecRefRuntimeLayer.Release memory (allocation.embedding a) later ∧
      GeneratedFunctionStateRelation ids composites locals allocation next later ∧
      CountsReady headroom allocation next later ∧
      StringTie allocation next later ∧
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation next later ∧
      ∀ block, LocalBlock locals block → memory.AgreesAt later block := by
  cases n with
  | zero =>
    obtain ⟨later, post⟩ := strings.releaseLast relation counts headers found refs scalar (alone rfl)
    exact ⟨_, later, .scalarLast found refs scalar, post⟩
  | succ n =>
    have dec : o.header.references.decrementNonfinal = some (.singleThreaded (n + 1)) := by
      rw [refs]; rfl
    have step : CertiLean.Runtime.DecrementNonfinal (.heap a) false false none s
        (s.replaceObject a (o.withReferences (.singleThreaded (n + 1)))) := .heap found dec
    obtain ⟨⟨rc, read, enc⟩, _, writable⟩ := counts a o found
    rw [refs] at enc
    have above : 1 < rc := by
      rw [Int32.lt_iff_toInt_lt]
      have one : (1 : Int32).toInt = 1 := by decide
      obtain ⟨_, value⟩ := enc
      omega
    have write := writable (by simp [refs])
    obtain ⟨later, store⟩ : ∃ m, memory.store .int32 (allocation.embedding a) 0
        (.int (rc - 1).toUInt32) = some m := by simp [Memory.State.store, write]
    have effect : DecrementMemory memory (allocation.embedding a) later :=
      ⟨rc, _, read, CertiLean.Runtime.RcModel.decRef_of_one_lt above, store⟩
    obtain ⟨rel, frame⟩ := relation.decrement step effect
    have ready := counts.decrement relation.runtime step effect
    obtain ⟨tie, hdr⟩ :=
      (StringTie.withScalarHeaders ids).decrement relation.runtime step effect ⟨strings, headers⟩
    exact ⟨_, later, .tail (.nonfinal found dec) (.refl _ _), .decrement_of_lt read above store,
      rel, ready, tie, hdr, frame.agreesAt⟩

/-- Run a string measure and then consume its owned argument. The measure
contract supplies the boxed result. Either decrement entry point can then
release the input, preserving the invariants needed by the next call. -/
theorem StringTie.measureAndRelease {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {s : CertiLean.Runtime.State} {memory : Memory.State}
    {a : SourceAddress} {id : Lean.FVarId} {owned borrowed : List Lean.FVarId}
    {closures bigs : Bool} {headroom : Nat} {runtime : Interface} {ghost : MpzGhost}
    {measure : String → Nat} {name : String} {external : Clight.ExternalFunction}
    {result : CertiLean.Runtime.Value}
    (includes : ContractLayer.IncludesOf [Contract.stringMeasureEntry name measure] runtime ghost)
    (counted : RefCountRuntimeLayer.Includes runtime)
    (dec : external = RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec" ∨
      external = RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref")
    (relation : GeneratedFunctionStateRelation ids composites locals allocation s memory)
    (counts : CountsReady headroom allocation s memory)
    (strings : StringTie allocation s memory)
    (headers : PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation s memory)
    (ready : CertiLean.Runtime.OwnedLocalsReady (id :: owned) borrowed s closures bigs true)
    (read : s.read id = some (.heap a))
    (step : MeasureStep measure [.heap a] s s result) :
    ∃ value next later, result = .tagged value ∧
      runtime.externalCall (Contract.stringMeasureEntry name measure).external
        [.pointer (allocation.embedding a) Offset.zero] memory runtime.emptyTrace
        (.long (taggedWord value)) memory ∧
      runtime.externalCall external [.pointer (allocation.embedding a) Offset.zero]
        memory runtime.emptyTrace .undefined later ∧
      CertiLean.Runtime.SynchronousRelease [.heap a] s [] next ∧
      CertiLean.Runtime.OwnedLocalsReady owned [] next closures bigs true ∧
      GeneratedFunctionStateRelation ids composites locals allocation next later ∧
      CountsReady headroom allocation next later ∧
      StringTie allocation next later ∧
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation next later ∧
      ∀ block, LocalBlock locals block → memory.AgreesAt later block := by
  obtain ⟨o, found, budget⟩ := ready.rootBudgetOrStuck (.head _) read
  obtain ⟨b, obj, size, capacity, length, bytes, eq, lookup, payload, _, reads⟩ := step
  have same : a = b := by simpa using eq
  subst b
  rw [found] at lookup
  cases Option.some.inj lookup
  obtain ⟨text, encoded, holds⟩ := strings a o size capacity length bytes found payload
  have valid := relation.runtime.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
  obtain ⟨small, rfl⟩ := reads text encoded valid.2.2.2.2.2
  rcases budget with stuck | ⟨n, refs, bound⟩
  · obtain ⟨rc, count, encodes⟩ := (counts a o found).1
    rw [stuck] at encodes
    have source : CertiLean.Runtime.SynchronousRelease [.heap a] s [] s :=
      .tail (.stuck found stuck) (.refl _ _)
    exact ⟨measure text, s, memory, rfl, includes.exact (List.mem_singleton_self _)
        ⟨_, text, rfl, ObjectReading.object holds, small, rfl, rfl⟩,
      counted.call (.heapDec dec (.of_decRef count
        (CertiLean.Runtime.RcModel.decRef_of_isDropStopped encodes) (.inl ⟨rfl, rfl⟩))),
      source, ready.release read source, relation, counts, strings, headers, fun _ _ => .refl _ _⟩
  have alone : n = 0 → s.heapRefs a = 0 := by omega
  have scalar : o.payload.ScalarOf .string := .inl ⟨rfl, _, _, _, _, payload⟩
  obtain ⟨next, later, source, release, rest⟩ :=
    strings.dropScalar relation counts headers found refs scalar alone
  exact ⟨measure text, next, later, rfl, includes.exact (List.mem_singleton_self _)
    ⟨_, text, rfl, ObjectReading.object holds, small, rfl, rfl⟩,
    counted.call (.heapDec dec release), source,
    ready.release read source, rest⟩

end CertiLean.Tactic.Certify.StringCall
