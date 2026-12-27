/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Contract.Rows.Inline.ScalarUpdates
public import CertiLean.Tactic.Certify.Built.Graph

/-!
# The inline functions of `lean.h` on constructed caller graphs

A claim `Refines step tie code` asks `tie` of the memory of its caller. The construction of a
caller graph (`HeapGraph.Extended`) gives the memory, so it can prove the tie: `OnGraphs tie rest`
says that every constructed memory satisfies `tie`, up to `rest`, what `tie` asks of the ghost.
`Refines.graph` turns the claim of a row with such a tie into the claim on every caller graph
(`GraphRefines`), which has no condition on the memory.

Each tie of the rows with a condition on the memory has an instance:

* `Objects`: the arrays, the strings, the forced thunks and the counts;
* `Counted`: the counts, where `rest` is the tie of the big numbers, about the ghost;
* `Headers`: the header words of arrays, scalar arrays and strings;
* `Scalars kind`: the scalar arrays of the kind;
* `ScalarArray.Writes kind`: the scalar arrays of the kind, which can be written;
* `Bytes`: the byte arrays, the counts and the headers.

Every array, scalar array and string of a graph is as its allocation leaves it (`HeapObject.Plain`):
the linear mark, the bit `0x80` of its byte `m_other`, is clear. So these claims say nothing of a
call on an array, a scalar array or a string that `markLinear` has marked, and for `propagateMark`
they cover only the calls that change nothing.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLean.Runtime

/-- An array, a scalar array or a string as its allocation leaves it, whatever its number of
references: it has a count, and its byte `m_other` is 0, or in a scalar array the width of an element.
The width in a valid scalar array is below 128, so the bit `0x80`, the linear mark, is clear. -/
def HeapObject.Plain (object : HeapObject) : Prop :=
  match object.payload with
  | .array .. | .string .. => object.header.references ≠ .uncounted ∧ object.header.other = 0
  | .scalarArray width .. => object.header.references ≠ .uncounted ∧ object.header.other = width
  | _ => True

/-- A new count of a counted object leaves it plain. -/
theorem HeapObject.Plain.withReferences {object : HeapObject} (plain : object.Plain)
    {references : RefCount} (counted : references ≠ .uncounted) :
    (object.withReferences references).Plain := by
  obtain ⟨header, payload⟩ := object
  cases payload <;> first | exact trivial | exact ⟨counted, plain.2⟩

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open CertiLean.Runtime (Heap HeapObject)

variable {codes : Name → Value} {start s : CertiLean.Runtime.State}

/-- A fact about the objects of a heap that the new object has too. -/
theorem forall_insert {holds : HeapObject → Prop} {heap : Heap}
    {address : CertiLean.Runtime.Address} {new : HeapObject}
    (prior : ∀ a o, heap a = some o → holds o) (this : holds new) :
    ∀ a o, heap.insert address new a = some o → holds o := by
  intro a o found
  rcases Heap.insert_cases found with ⟨rfl, rfl⟩ | old
  · exact this
  · exact prior a o old

/-- Every object of a graph over the empty state has a count. In particular
there are no read-only static arrays or compacted string objects. -/
theorem HeapGraph.counted (graph : HeapGraph codes .empty s) :
    ∀ a obj, s.heap a = some obj → obj.header.references ≠ .uncounted := by
  induction graph with
  | empty => exact fun _ _ => nofun
  | cell _ _ _ single _ _ ih => exact forall_insert ih (by rw [single]; nofun)
  | _ => exact forall_insert (by assumption) (by nofun)

/-- Every array, scalar array and string of a graph is plain, when those of its first state are. -/
theorem HeapGraph.plain (graph : HeapGraph codes start s)
    (first : ∀ a o, start.heap a = some o → o.Plain) : ∀ a o, s.heap a = some o → o.Plain := by
  induction graph with
  | empty => exact first
  | array _ _ _ _ ih | string _ _ _ ih | scalarArray _ _ _ _ _ ih =>
    exact forall_insert ih ⟨nofun, rfl⟩
  | cell _ o _ _ payload _ ih =>
    refine forall_insert ih ?_
    obtain ⟨_, _ | _⟩ := o <;> first | exact trivial | cases payload
  | share _ found _ _ _ ih => exact forall_insert ih ((ih _ _ found).withReferences nofun)
  | _ => exact forall_insert (by assumption) trivial

/-- The opaque objects of an extended graph are no arrays and no strings. -/
theorem HeapGraph.Extended.plain (graph : HeapGraph.Extended codes start s)
    (first : ∀ a o, start.heap a = some o → o.Plain) : ∀ a o, s.heap a = some o → o.Plain := by
  induction graph with
  | empty => exact first
  | ordinary _ more ih => exact more.plain ih
  | _ => exact forall_insert (by assumption) trivial

/-- **The memory of a caller graph.** From every memory, the construction places the objects of a
graph over the empty heap in new blocks, the scalar arrays with the storage of their allocations. -/
theorem HeapGraph.Extended.fromEmpty (graph : HeapGraph.Extended codes .empty s)
    (initial : Memory.State) :
    ∃ allocation memory, HeapHeld .all codes True (fun _ => False) allocation s memory ∧
      PayloadPart ScalarBlocks true allocation s memory := by
  let first : BlockAllocation := .entry initial.nextBlock
  have held : HeapHeld .all codes True (fun _ => False) first .empty initial :=
    ⟨rfl, rfl, ⟨fun _ _ => nofun, fun _ _ => nofun⟩,
      fun _ _ => nofun, fun _ => nofun, fun _ _ => nofun⟩
  obtain ⟨allocation, memory, _, _, _, after, carried⟩ := graph.realize held
  exact ⟨allocation, memory, after, carried scalarBlocks_fact fun _ _ => nofun⟩

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Header.Inline

open CertiLean.Tactic.Certify
open CertiLean.Source.Model (ScalarKind)

/-- **The construction of a caller graph proves the tie `tie`**: the memory that it builds satisfies
it at every ghost with `rest`, and some ghost of the route has `rest`. -/
class OnGraphs (tie : Tie) (rest : outParam Tie) : Prop where
  /-- The constructed memory satisfies the tie. -/
  tied : ∀ {codes : Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
    {m : Memory.State} {ghost : MpzGhost} {entry : BlockAllocation},
    HeapGraph.Extended codes .empty s → HeapHeld .all codes True (fun _ => False) w s m →
      PayloadPart ScalarBlocks true w s m → rest ghost entry w s m → tie ghost entry w s m
  /-- Some ghost of the route has what is left. -/
  ghost : ∀ {codes : Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
    {m : Memory.State}, HeapHeld .all codes True (fun _ => False) w s m →
      ∃ (ghost : MpzGhost) (entry : BlockAllocation), ghost.Route entry ∧ rest ghost entry w s m

/-- **The inline call on every caller graph of objects.** The construction supplies the target heap
before the choice of the program, the runtime with its contracts and the step. `rest` is what is
left of the tie of the row, about the ghost of the contracts (`Untied` or `MpzTied`), and some ghost
has it. -/
def GraphRefines (step : Step) (code : Code) (rest : Tie) : Prop :=
  ∀ codes state, HeapGraph.Extended codes .empty state →
      ∃ allocation memory, HeapHeld .all codes True (fun _ => False) allocation state memory ∧
      (∃ ghost entry, MpzGhost.Route ghost entry ∧ rest ghost entry allocation state memory) ∧
      ∀ program, code.In program →
        ∀ ids runtime ghost entry, MpzGhost.Route ghost entry →
        rest ghost entry allocation state memory →
        DataRuntimeIncludes runtime program ids →
        ContractLayer.IncludesOf code.contracts runtime ghost →
        ∀ arguments final result, step arguments state final result →
        ∀ targets, allocation.ArgumentsRelation (presentBy code.dropped arguments) targets →
          ArgumentsCasted program runtime memory (code.function.parameters.map Prod.snd) targets →
          ∀ caller locals temps continuation temporary,
            ClightCallReturns program runtime ids (fun _ => False) (fun _ => False)
              code.function targets caller locals temps continuation temporary memory allocation
              (fun _ => True) final result

/-- **The claim of a row holds on every caller graph**, when the constructed memories satisfy its
tie. -/
theorem Refines.graph {step : Step} {tie rest : Tie} {code : Code} [built : OnGraphs tie rest]
    (row : Refines step tie code) : GraphRefines step code rest := by
  intro codes state graph
  obtain ⟨allocation, memory, held, scalars⟩ := graph.fromEmpty Memory.empty
  refine ⟨allocation, memory, held, built.ghost held, ?_⟩
  intro program within ids runtime ghost entry route left data contracts args final result taken
    targets related casts caller locals temps k tmp
  obtain ⟨v, m, w, traces, steps, ext, frame, after, _, value, typed⟩ :=
    row.run within route data contracts taken _ _ _ _ caller locals temps k tmp
      (held.relation ids) (built.tied graph held scalars left) held.reservedValid related casts
  exact ⟨v, m, w, traces, steps, ext, frame, after, value, typed⟩

/-! ## The ties -/

section Ties

variable {codes : Name → Value} {s : CertiLean.Runtime.State} {w : BlockAllocation}
  {m : Memory.State} {need : RouteNeeds} {strings : Prop} {reserved : Block → Prop}
  {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}

/-- Nothing is left of a tie about the memory alone. -/
theorem exists_untied : ∃ (ghost : MpzGhost) (entry : BlockAllocation),
    ghost.Route entry ∧ Untied ghost entry w s m :=
  ⟨_, _, MpzGhost.withWord_route w s.heap, trivial⟩

/-- An object with one owner has the count 1 at its block. -/
theorem one_of_held (held : HeapHeld need codes strings reserved w s m) (found : s.heap a = some o)
    (one : o.header.references = .singleThreaded 1) :
    m.load .int32 (w.embedding a) 0 = some (.int 1) := by
  obtain ⟨⟨rc, count, encodes⟩, -⟩ := (held.objects a o found).counts
  rw [one] at encodes
  obtain rfl : rc = 1 := Int32.toInt_inj.mp encodes.2
  exact count

/-- Access to an aligned part of a range with the permission. -/
theorem validAccess_of_range {block : Block} {chunk : Clight.MemoryChunk} {offset : Int}
    (range : m.rangePermission .current block offset
      (offset + Int.ofNat (Memory.chunkSize chunk)) .writable = true)
    (aligned : Memory.aligned chunk offset = true) :
    m.validAccess chunk block offset .writable = true :=
  Bool.and_eq_true_iff.mpr ⟨range, aligned⟩

/-- The packed header of a constructed array agrees with the source. The
carrier is writable as long as the count is a number, including before a
non-final decrement. No bound on the number of owners is used here. -/
theorem array_header_of_held (held : HeapHeld .all codes True reserved w s m)
    (found : s.heap a = some o) (plain : o.Plain) {n capacity xs}
    (array : o.payload = .array n capacity xs) :
    ∃ word, m.load .int32 (w.embedding a) 4 = some (.int word) ∧
      ObjectBody.otherByte word = UInt32.ofNat o.header.other ∧
      ((∃ n, o.header.references.count? = some n) →
        m.rangePermission .current (w.embedding a) 4 8 .writable = true) := by
  have block := held.objects a o found
  obtain ⟨⟨references, tag, other⟩, _⟩ := o
  cases array
  obtain ⟨-, rfl⟩ := plain
  obtain ⟨_, ⟨⟨⟨_, word⟩, -, room, -, fits⟩, -⟩, -⟩ := (block.reads rfl).1 _ _ _ rfl
  refine ⟨_, word, extractBitfield_otherByte_setHeaderTagOther _ _ _ (by decide), fun counted => ?_⟩
  obtain ⟨-, ⟨size, stored, free⟩, room', load, stored'⟩ :=
    ((block.released rfl).2 counted).1
  obtain rfl : room' = UInt64.ofNat capacity := by simpa [room] using load.symm
  obtain rfl : size = 24 + 8 * UInt64.ofNat capacity := by simpa [stored] using stored'
  have wide : (24 + 8 * UInt64.ofNat capacity).toNat = 24 + 8 * capacity := by
    have below : 24 + 8 * capacity < 2 ^ 64 := fits
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega
  rw [wide] at free
  exact m.rangePermission_of_subrange _ _ _ _ _ _ _
    (Memory.State.rangePermission_of_freeable free .writable)
    (by simp only [Int.ofNat_eq_natCast]; omega) (by decide)
    (by simp only [Int.ofNat_eq_natCast]; omega) (by decide)

/-- **The header word of an array, a scalar array or a string of a constructed heap**: its byte
`m_other` is the one of the source object, and with one owner the word can be written. -/
theorem header_of_held (held : HeapHeld .all codes True reserved w s m)
    (scalars : PayloadPart ScalarBlocks true w s m) (found : s.heap a = some o) (plain : o.Plain)
    (linear : ∃ kind : Linear, kind.Holds o.payload) :
    ∃ word, m.load .int32 (w.embedding a) 4 = some (.int word) ∧
      ObjectBody.otherByte word = UInt32.ofNat o.header.other ∧
      (o.header.references = .singleThreaded 1 →
        m.rangePermission .current (w.embedding a) 4 8 .writable = true) := by
  have block := held.objects a o found
  have valid := held.wellFormed.validObjects a o found
  obtain ⟨⟨references, tag, other⟩, payload⟩ := o
  cases payload with
  | array size capacity elements =>
    obtain ⟨word, load, byte, access⟩ := array_header_of_held held found plain rfl
    exact ⟨word, load, byte, fun one =>
      access ⟨1, congrArg CertiLean.Runtime.RefCount.count? one⟩⟩
  | string size capacity length bytes =>
    obtain ⟨counted, rfl⟩ := plain
    have area := block.stringAreas rfl rfl counted _ _ _ _ rfl
    exact ⟨_, area.header,
      (by decide +kernel : ObjectBody.otherByte stringHeaderWord = UInt32.ofNat 0), fun _ =>
      m.rangePermission_of_subrange _ _ _ _ _ _ _ area.writable (by omega) (by decide) (by omega)
        (by decide)⟩
  | scalarArray width size capacity bytes =>
    have storage := scalars a _ found (fun _ => plain.1) _ _ _ _ rfl
    obtain ⟨_, word⟩ := storage.header
    have small : width < 128 := valid.2.2.2.1
    exact ⟨_, word, (extractBitfield_otherByte_setHeaderTagOther _ _ _ (by omega)).trans
        (congrArg UInt32.ofNat plain.2.symm), fun _ =>
      storage.writable (by decide) (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)⟩
  | _ => obtain ⟨kind, holds⟩ := linear; cases kind <;> exact holds.elim

/-- The headers of a constructed heap. -/
theorem headers_of_held (graph : HeapGraph.Extended codes .empty s)
    (held : HeapHeld .all codes True reserved w s m)
    (scalars : PayloadPart ScalarBlocks true w s m) : ObjectsTie Header w s m := by
  intro a o found linear
  obtain ⟨word, load, byte, writable⟩ :=
    header_of_held held scalars found (graph.plain (fun _ _ => nofun) a o found) linear
  exact ⟨⟨word, load, byte⟩, fun one =>
    ⟨one_of_held held found one, validAccess_of_range (writable one) (by decide)⟩⟩

/-- The scalar arrays of a kind have their elements at their blocks. -/
theorem scalars_of_held (kind : ScalarKind) (held : HeapHeld .all codes strings reserved w s m) :
    ByteArrayCall.PayloadTie (ScalarArrayCall.Held kind) w s m := fun a o found =>
  match kind with
  | .byte => (held.objects a o found).byteArrays rfl
  | .float => (held.objects a o found).floatArrays rfl

/-- The scalar arrays of a kind with one owner can be written. -/
theorem writable_of_held (kind : ScalarKind) (held : HeapHeld .all codes strings reserved w s m)
    (scalars : PayloadPart ScalarBlocks true w s m) :
    ObjectsTie (ScalarArray.Writable kind) w s m := by
  intro a o found n capacity bytes payload one
  have storage := scalars a o found (fun _ => by rw [one]; nofun) _ _ _ _ payload
  have valid := held.wellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
  have room := valid.2.2.2.2.1
  refine ⟨one_of_held held found one, fun i below => ?_⟩
  cases kind with
  | byte =>
    refine validAccess_of_range (storage.writable ?_ ?_ ?_) ?_
    all_goals simp only [Source.Claim.arrayDataOffset, ScalarKind.offset, ScalarKind.width,
      ScalarKind.chunk, Memory.chunkSize, Int.ofNat_eq_natCast]
    · omega
    · omega
    · omega
    · simp [Memory.aligned, Memory.chunkAlignment]
  | float =>
    refine validAccess_of_range (storage.writable ?_ ?_ ?_) ?_
    all_goals simp only [Source.Claim.arrayDataOffset, ScalarKind.offset, ScalarKind.width,
      ScalarKind.chunk, Memory.chunkSize, Int.ofNat_eq_natCast]
    · omega
    · omega
    · omega
    · simp [Memory.aligned, Memory.chunkAlignment]

instance Objects.onGraphs : OnGraphs Objects Untied where
  ghost := fun _ => exists_untied
  tied := fun {codes s w m ghost entry} graph h _ _ => by
    have plain := graph.plain fun _ _ => nofun
    have ready := h.tieHeld dispatcherIds
    refine ⟨?_, fun _ => ready.counts⟩
    rw [ArrayCall.GatedRouteTie.self_eq]
    refine ArrayCall.ReadTie.route ?_ ready.counts
    have reads := ready.tied.reads rfl
    refine ⟨?_, fun _ => ⟨?_, (reads.2 trivial).2⟩⟩
    · intro a obj size cap xs found payload
      obtain ⟨vs, ⟨fields, length, slots, _, count⟩, words⟩ :=
        reads.1 a obj size cap xs found payload
      have counted := plain a obj found
      rw [CertiLean.Runtime.HeapObject.Plain, payload] at counted
      have writes := (h.objects a obj found).writes rfl counted.1
      exact ⟨vs, ⟨fields, length, slots, fun _ => writes size cap xs payload, count⟩, words⟩
    · intro a obj size cap len bytes found payload
      obtain ⟨text, same, b, eq, fits, _, rest⟩ :=
        (reads.2 trivial).1 a obj size cap len bytes found payload
      cases eq
      have counted := plain a obj found
      rw [CertiLean.Runtime.HeapObject.Plain, payload] at counted
      have area := (h.objects a obj found).stringAreas rfl rfl counted.1 size cap len bytes payload
      exact ⟨text, same, _, rfl, fits, area.header, rest⟩

instance Counted.onGraphs : OnGraphs Counted MpzTied where
  ghost := fun held =>
    ⟨_, _, MpzGhost.mallocHeaded_route _ _, (held.tieHeld dispatcherIds).tied.mpz⟩
  tied := fun _ held _ numbers => ⟨(held.tieHeld dispatcherIds).counts, numbers⟩

instance Headers.onGraphs : OnGraphs Headers Untied where
  ghost := fun _ => exists_untied
  tied := fun graph held scalars _ => headers_of_held graph held scalars

instance Scalars.onGraphs (kind : ScalarKind) : OnGraphs (Scalars kind) Untied where
  ghost := fun _ => exists_untied
  tied := fun _ held _ _ => scalars_of_held kind held

instance Writes.onGraphs (kind : ScalarKind) : OnGraphs (ScalarArray.Writes kind) Untied where
  ghost := fun _ => exists_untied
  tied := fun _ held scalars _ => ⟨scalars_of_held kind held, writable_of_held kind held scalars⟩

instance Bytes.onGraphs : OnGraphs Bytes Untied where
  ghost := fun _ => exists_untied
  tied := fun graph held scalars _ => ⟨(held.tieHeld dispatcherIds).counts,
    scalars_of_held .byte held, headers_of_held graph held scalars⟩

end Ties

end CertiLean.Tactic.Header.Inline
