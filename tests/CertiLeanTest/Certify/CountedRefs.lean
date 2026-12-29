/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Axioms
import CertiLeanCertify.Claim

/-!
# Allocation of cells, and reads and writes of references

The first part has the domains of the steps: a reference with any number of aliases, of one thread or of
several, can be read, swapped, and taken and put again, and no step exists for a persistent one. The second
part has a ready state at which the contracts of the three writes have their calls. The last part
certifies functions that read and write references, and reads what the report says about them.
-/

namespace CertiLeanTest.Certify.CountedRefs

open CertiLean CertiLean.Runtime CertiLean.Source.Model

/-! ## Domains -/

/-- Every initial token consumes exactly one tagged word that fits the runtime.
The reverse implication covers the unit argument used by both state runners. -/
theorem token_domain (α v : Value) (s t : State) (r : Value) :
    RefOp.Step .token [α, v] s t r ↔
      ∃ n, v = .tagged n ∧ n < smallNatBound RuntimeLimits.lean64 ∧ t = s ∧ r = .tagged 0 := by
  constructor
  · rintro ⟨_, n, args, small, rfl, rfl⟩
    injection args with _ rest
    injection rest with same _
    exact ⟨n, same, small, rfl, rfl⟩
  · rintro ⟨n, rfl, small, rfl, rfl⟩
    exact RefOp.token_step α _ small

/-- A heap argument needs an actual release. The scalar rule cannot discharge it. -/
theorem no_heap_token (α : Value) (a : Address) (s t : State) (r : Value) :
    ¬ RefOp.Step .token [α, .heap a] s t r := by
  simp [token_domain]

/-- An oversized payload cannot masquerade as a tagged machine word. -/
theorem no_large_token (α : Value) {n : Nat} (large : smallNatBound RuntimeLimits.lean64 ≤ n)
    (s t : State) (r : Value) : ¬ RefOp.Step .token [α, .tagged n] s t r := by
  simp [token_domain, Nat.not_lt.mpr large]

/-- A read exists on every counted reference with a value, whatever its aliases are, also on one that other
threads have. -/
theorem get_exists (σ α w : Value) {s : State} (valid : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n : Nat} {v : Value} (found : s.heap a = some o)
    (counted : o.header.references.count? = some n) (payload : o.payload = .ref (some v))
    (present : ∀ b, v = .heap b → (s.heap b).isSome) :
    ∃ t, RefOp.Step .get [σ, α, .heap a, w] s t v := by
  have object := valid.validObjects a o found
  simp only [HeapObject.Valid, payload] at object
  obtain ⟨t, inc⟩ := ArrayOp.element_increment_exists object.2.2.2 present
  exact ⟨t, σ, α, w, a, o, n, rfl, found, counted, payload, inc⟩

/-- Neither a persistent reference nor one with a frozen count can use this read. -/
theorem no_uncounted_read (σ α w : Value) {s t : State} {a : Address} {o : HeapObject}
    (found : s.heap a = some o) (none : o.header.references.count? = none) (r : Value) :
    ¬ RefOp.Step .get [σ, α, .heap a, w] s t r := by
  rintro ⟨_, _, _, _, _, _, eq, lookup, counted, -⟩
  cases eq
  cases Option.some.inj (found.symm.trans lookup)
  exact nomatch none.symm.trans counted

/-- A swap exists on every single-threaded reference with a value, whatever its aliases are, for
every object. -/
theorem swap_exists (σ α w : Value) {s : State} (valid : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n : Nat} {v r : Value} (found : s.heap a = some o)
    (single : o.header.references = .singleThreaded n) (payload : o.payload = .ref (some r))
    (new : v.IsObject) : ∃ t, RefOp.Step .swap [σ, α, .heap a, v, w] s t r := by
  have object := valid.validObjects a o found
  simp only [HeapObject.Valid, payload] at object
  exact ⟨_, RefOp.swap_step σ α w found single payload object.2.2.2 new⟩

/-- It also exists on a reference that other threads have, for every value that can be shared: the new value
has a shared count after it. -/
theorem shared_swap_exists (σ α w : Value) {s u : State} (valid : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n : Nat} {v r : Value} (found : s.heap a = some o)
    (many : o.header.references = .multiThreaded n) (payload : o.payload = .ref (some r))
    (new : v.IsObject) (shares : Shares v s u) : RefOp.Step .swap [σ, α, .heap a, v, w] s
      (u.replaceObject a { o with payload := .ref (some v) }) r := by
  have object := valid.validObjects a o found
  simp only [HeapObject.Valid, payload] at object
  have takes : RefOp.Takes a v s u := ⟨o, found, .inr ⟨⟨n, many⟩, shares⟩⟩
  exact ⟨σ, α, w, a, v, u, rfl, new, object.2.2.2, takes, o, n, takes.found found, by rw [many]; rfl,
    payload, rfl⟩

/-- So does a take, and after it the put of every object. -/
theorem modify_exists (σ α w w' : Value) {s : State} (valid : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n : Nat} {v r : Value} (found : s.heap a = some o)
    (single : o.header.references = .singleThreaded n) (payload : o.payload = .ref (some r))
    (new : v.IsObject) : ∃ empty t, RefOp.Step .take [σ, α, .heap a, w] s empty r ∧
      RefOp.Step .put [σ, α, .heap a, v, w'] empty t (.tagged 0) := by
  have object := valid.validObjects a o found
  simp only [HeapObject.Valid, payload] at object
  obtain ⟨empty, take, t, put, -⟩ :=
    RefOp.take_put_step σ α w w' found single payload object.2.2.2 new
  exact ⟨empty, t, take, put⟩

/-- What a write of a reference says about the object at the address. -/
theorem write_found {op : RefOp} (writer : op ∈ [.swap, .take, .put]) {σ α : Value} {rest : List Value}
    {s t : State} {a : Address} {o : HeapObject} (found : s.heap a = some o) {r : Value}
    (step : op.Step (σ :: α :: .heap a :: rest) s t r) :
    (∃ n, o.header.references.count? = some n) ∧
      (op = .put → o.payload = .ref none) ∧ (op ≠ .put → o.payload = .ref (some r)) := by
  have of_writes {u : State} {old new : Option Value} (lookup : u.heap a = some o)
      (writes : RefOp.Writes a old new u t) :
      (∃ n, o.header.references.count? = some n) ∧ o.payload = .ref old := by
    obtain ⟨_, n, same, counted, payload, -⟩ := writes
    cases Option.some.inj (lookup.symm.trans same)
    exact ⟨⟨n, counted⟩, payload⟩
  cases op with
  | make | get | token => exact absurd writer (by simp)
  | swap =>
    obtain ⟨_, _, _, _, _, _, eq, -, -, takes, writes⟩ := step
    injection eq with _ eq; injection eq with _ eq; injection eq with eq _
    cases eq
    obtain ⟨counted, payload⟩ := of_writes (takes.found found) writes
    exact ⟨counted, nofun, fun _ => payload⟩
  | take =>
    obtain ⟨_, _, _, _, eq, -, writes⟩ := step
    injection eq with _ eq; injection eq with _ eq; injection eq with eq _
    cases eq
    obtain ⟨counted, payload⟩ := of_writes found writes
    exact ⟨counted, nofun, fun _ => payload⟩
  | put =>
    obtain ⟨_, _, _, _, _, _, eq, -, -, takes, writes⟩ := step
    injection eq with _ eq; injection eq with _ eq; injection eq with eq _
    cases eq
    obtain ⟨counted, payload⟩ := of_writes (takes.found found) writes
    exact ⟨counted, fun _ => payload, fun other => absurd rfl other⟩

/-- No write steps on a persistent reference or on one with a frozen count. -/
theorem no_uncounted_write {op : RefOp} (writer : op ∈ [.swap, .take, .put]) (σ α : Value)
    (rest : List Value) {s t : State} {a : Address} {o : HeapObject} (found : s.heap a = some o)
    (none : o.header.references.count? = none) (r : Value) :
    ¬ op.Step (σ :: α :: .heap a :: rest) s t r := by
  intro step
  obtain ⟨⟨_, counted⟩, -⟩ := write_found writer found step
  exact nomatch none.symm.trans counted

/-- No put steps on a reference that has a value, and no swap and no take on one that has none. -/
theorem no_wrong_write {op : RefOp} (writer : op ∈ [.swap, .take, .put]) (σ α : Value)
    (rest : List Value) {s t : State} {a : Address} {o : HeapObject} (found : s.heap a = some o)
    (wrong : if op = .put then ∃ v, o.payload = .ref (some v) else o.payload = .ref none)
    (r : Value) : ¬ op.Step (σ :: α :: .heap a :: rest) s t r := by
  intro step
  obtain ⟨-, empty, full⟩ := write_found writer found step
  split at wrong
  next put =>
    obtain ⟨_, payload⟩ := wrong
    cases payload.symm.trans (empty put)
  next other => cases wrong.symm.trans (full other)

/-- A fresh delayed thunk cannot take the read step of a forced thunk. -/
example (s t : State) (α c v : Value) :
    ¬ ArrayOp.Step .thunkGet [α, .heap s.next]
      (s.allocate (CellKind.delayed.object c)).1 t v := by
  rintro ⟨_, _, _, _, eq, lookup, payload, -⟩
  cases eq
  cases Option.some.inj ((s.allocate_lookup _).symm.trans lookup)
  cases payload

open CertiLean.CompCert.V318.Concrete.Runtime.Contract.RefCell in
/-- A forced thunk has a value at the same offset as a reference, but a different tag. -/
theorem no_thunk_ref_read {m after out v r} (made : Made .forced v m after) :
    ¬ Get [.pointer m.nextBlock CompCert.V318.Concrete.Offset.zero] after r out := by
  rintro ⟨_, eq, held, _⟩
  cases eq
  have clash := Option.some.inj (made.held.tagRead.symm.trans held.tag)
  exact absurd clash (by decide)

/-! ## An instance -/

section Instance

open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete (Block Offset)

/-- A C value. -/
abbrev Word := CertiLean.CompCert.V318.Concrete.Value

/-- A C memory. -/
abbrev Mem := CertiLean.CompCert.V318.Concrete.Memory.State

/-- The switches of a body with releases and writes of references, and every other one but that of the
floats. -/
abbrev need : RouteNeeds := ⟨true, true, true, true, true, true, true, true, false, true, true, true⟩

/-- **At every ready state each step of the table has the call of its contract**, and the state after
it is ready. -/
theorem runs {ids : EmitC.ProjectionHeaderClight.Identifiers}
    {code : Lean.Name → Word} {strings : Prop} {ghost : MpzGhost}
    {entry allocation : BlockAllocation} {state later : State} {memory : Mem}
    (framed : ghost.Framed)
    (ready : TieReady ids (RouteTie need code strings ghost.headed entry) allocation state memory)
    {op : RefOp} (on : RefCall.has { need with } op = true) {arguments : List Value} {result : Value}
    (step : op.Step arguments state later result) {words : List Word}
    (related : allocation.ArgumentsRelation (presentBy op.dropped arguments) words) :
    ∃ word laterAllocation laterMemory,
      (Contract.RefCell.entry op).rule ghost.headed words memory word laterMemory ∧
      allocation.Extends laterAllocation ∧
      TieReady ids (RouteTie need code strings ghost.headed entry) laterAllocation later
        laterMemory ∧ laterAllocation.ValueRelation result word := by
  obtain ⟨word, laterAllocation, laterMemory, call, steps, value⟩ :=
    RefCall.refines (ids := ids) (RouteTie.keepsAllocationWith framed.headed true)
      (by
        intro ids
        exact (RouteTie.step (projectionIds := ids) framed.headed).increment (ids := ids))
      (RouteTie.keepsReplacement framed.headed true)
      (RefCall.supports framed on) step ready.1 ready.2 (fun _ => False.elim) related
  exact ⟨word, laterAllocation, laterMemory, call, steps.extension, ⟨steps.relation, steps.tied⟩,
    value⟩

/-- The C word of a boxed number. -/
theorem tagged_word {allocation : BlockAllocation} {n : Nat} {word : Word}
    (related : allocation.ValueRelation (.tagged n) word) : word = .long (taggedWord n) := by
  obtain ⟨representation, -⟩ := related
  cases representation
  rfl

/-- The reference of the instance, with two owners and the value `v`. -/
abbrev shared (v : Option Value) : HeapObject := ⟨⟨.singleThreaded 2, 253, 0⟩, .ref v⟩

/-- The state with this reference as its only object. -/
abbrev holding (v : Option Value) : State := (State.empty.allocate (shared v)).1

/-- The object at the address of a replacement is the new one. -/
theorem replaced (state : State) (address : Address) (object : HeapObject) :
    (state.replaceObject address object).heap address = some object :=
  Heap.insert_self ..

/-- **The three writes have an instance.** A ready state has a reference with two owners to the
number 5. The runtime takes the number, puts 7 in its place and swaps that for 9. Every call is one of
its contract, and after the last one the state is ready and the reference holds 9. -/
theorem exists_writes (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    ∃ (code : Lean.Name → Word) (ghost : MpzGhost)
      (entry allocation laterAllocation : BlockAllocation) (block : Block)
      (state empty full last : State) (memory taken put final : Mem),
      ghost.Framed ∧
      TieReady ids (RouteTie need code True ghost.headed entry) allocation state memory ∧
      state.heap 0 = some (shared (some (.tagged 5))) ∧
      RefOp.Step .take [.tagged 0, .tagged 0, .heap 0, .tagged 0] state empty (.tagged 5) ∧
      Contract.RefCell.Take [.pointer block Offset.zero] memory (.long (taggedWord 5)) taken ∧
      RefOp.Step .put [.tagged 0, .tagged 0, .heap 0, .tagged 7, .tagged 0] empty full (.tagged 0) ∧
      Contract.RefCell.Put [.pointer block Offset.zero, .long (taggedWord 7)] taken
        (.long (taggedWord 0)) put ∧
      RefOp.Step .swap [.tagged 0, .tagged 0, .heap 0, .tagged 9, .tagged 0] full last (.tagged 7) ∧
      Contract.RefCell.Swap [.pointer block Offset.zero, .long (taggedWord 9)] put
        (.long (taggedWord 7)) final ∧
      TieReady ids (RouteTie need code True ghost.headed entry) laterAllocation last final ∧
      last.heap 0 = some (shared (some (.tagged 9))) := by
  let start : Mem := CertiLean.CompCert.V318.Concrete.Memory.empty
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry start.nextBlock) Heap.empty
  have valid : (shared (some (.tagged 5))).Valid RuntimeLimits.lean64 :=
    ⟨show 0 < 2 by decide, rfl, rfl, trivial⟩
  have number (n : Nat) (small : n < smallNatBound RuntimeLimits.lean64) (world : BlockAllocation) :
      world.ValueRelation (.tagged n) (.long (taggedWord n)) :=
    { representation := .tagged n small, allocated := trivial }
  obtain ⟨world, memory, -, -, ready⟩ :=
    (RouteTie.ready_empty (digits := .witness) (projectionIds := ids) (need := need)
      (code := fun _ => .pointer .one Offset.zero) (strings := True) start).exists_object
      (RouteTie.keepsAllocationWith framed.headed true) valid (fun _ _ _ => nofun)
      (rc := 2) ⟨by decide, by decide⟩ (words := [taggedWord 5]) (bytes := [])
      fun _ _ _ held freeable => .cell valid rfl
        ⟨held.specialHeader (kind := .ref) (carrier := 0) (other := 0) freeable trivial,
          _, number 5 (by decide) _, held.contents.usizeRead 0 _ rfl⟩
        fun _ _ => held.writable 0 (by decide)
  have pointer : world.ValueRelation (.heap 0) (.pointer (world.embedding 0) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨by rw [← ready.1.sourceNext_eq]; exact Nat.one_pos, rfl⟩
  have take : RefOp.Step .take [.tagged 0, .tagged 0, .heap 0, .tagged 0]
      (holding (some (.tagged 5))) ((holding (some (.tagged 5))).replaceObject 0 (shared none))
      (.tagged 5) :=
    ⟨_, _, _, 0, rfl, trivial, shared (some (.tagged 5)), 2, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, first, taken, taking, extends₁, ready₁, five⟩ :=
    runs framed ready (op := .take) rfl take (.cons pointer .nil)
  cases tagged_word five
  have put : RefOp.Step .put [.tagged 0, .tagged 0, .heap 0, .tagged 7, .tagged 0]
      ((holding (some (.tagged 5))).replaceObject 0 (shared none))
      (((holding (some (.tagged 5))).replaceObject 0 (shared none)).replaceObject 0
        (shared (some (.tagged 7)))) (.tagged 0) :=
    ⟨_, _, _, 0, .tagged 7, _, rfl, trivial, rfl, RefOp.takes_self (replaced ..) rfl _, shared none, 2,
      replaced .., rfl, rfl, rfl⟩
  obtain ⟨_, second, stored, putting, extends₂, ready₂, unit⟩ :=
    runs framed ready₁ (op := .put) rfl put
      (.cons (pointer.transport extends₁) (.cons (number 7 (by decide) _) .nil))
  cases tagged_word unit
  have swap : RefOp.Step .swap [.tagged 0, .tagged 0, .heap 0, .tagged 9, .tagged 0]
      (((holding (some (.tagged 5))).replaceObject 0 (shared none)).replaceObject 0
        (shared (some (.tagged 7))))
      ((((holding (some (.tagged 5))).replaceObject 0 (shared none)).replaceObject 0
        (shared (some (.tagged 7)))).replaceObject 0 (shared (some (.tagged 9)))) (.tagged 7) :=
    ⟨_, _, _, 0, .tagged 9, _, rfl, trivial, trivial, RefOp.takes_self (replaced ..) rfl _,
      shared (some (.tagged 7)), 2, replaced .., rfl, rfl, rfl⟩
  obtain ⟨_, third, final, swapping, -, ready₃, seven⟩ :=
    runs framed ready₂ (op := .swap) rfl swap
      (.cons ((pointer.transport extends₁).transport extends₂) (.cons (number 9 (by decide) _) .nil))
  cases tagged_word seven
  exact ⟨_, _, _, world, third, world.embedding 0, _, _, _, _, memory, taken, stored, final, framed,
    ready, rfl, take, taking, put, putting, swap, swapping, ready₃, replaced ..⟩

end Instance

/-! ## Programs -/

/-- Stores a list that is not empty. `ST.Ref.set` is a swap that drops the old value. -/
def store (r : IO.Ref (List Nat)) (x : List Nat) : BaseIO Unit :=
  match x with
  | [] => pure ()
  | _ :: _ => r.set x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean store

/-- Puts a number before the list of a reference. `ST.Ref.modify` is a take and a put. -/
def push (r : IO.Ref (List Nat)) (n : Nat) : BaseIO Unit := r.modify (n :: ·)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean push

/-- Takes the first number of the list of a reference. -/
def pop (r : IO.Ref (List Nat)) : BaseIO (Option Nat) :=
  r.modifyGet fun
    | [] => (none, [])
    | y :: ys => (some y, ys)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pop

/-- Reads a reference and writes nothing. -/
def peek (r : IO.Ref (List Nat)) : BaseIO Bool := do
  match ← r.get with
  | [] => return true
  | _ :: _ => return false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean peek

/-- Has a release, and no call at which other threads act. -/
def rest : List Nat → List Nat
  | [] => []
  | _ :: xs => xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean rest
#assert_axioms rest.certified.refines rest.certified.total

/-- The premise of a call at which other threads can write a reference, at a memory that is not one of the
program. -/
def writePremise : String :=
  "RefsWritable caller (every reference that is not persistent is writable at its block)"

-- The report names the premise for the writers and also for the reader, since other threads can write a reference
-- beside its read. It names none for a function without such a call, and none at the memories of the program.
run_meta do
  let env ← Lean.getEnv
  let premises (claim : Lean.Name) :=
    ((CertiLeanCertify.claimReport env claim).1).getD #["no claim"]
  for name in [``store, ``push, ``pop, ``peek] do
    unless (premises (name ++ `certified.refines)).contains writePremise do
      throwError "{name}: {premises (name ++ `certified.refines)}"
    unless (premises (name ++ `certified.refines_reached)).isEmpty do
      throwError "{name}, reached: {premises (name ++ `certified.refines_reached)}"
  if (premises ``rest.certified.refines).contains writePremise then
    throwError "rest: {premises ``rest.certified.refines}"

#assert_axioms CellKind.valid RefOp.Step.unique RefOp.Step.reads RefOp.make_step
  RefOp.swap_step RefOp.take_put_step RefOp.token_step RefOp.Writes.unique
  CompCert.V318.Concrete.Runtime.Contract.RefCell.token_tagged
  token_domain no_heap_token no_large_token
  RefOp.generatedValueType CompCert.V318.Concrete.Runtime.Contract.RefCell.make_exists
  Tactic.Certify.RefCall.supports Tactic.Certify.RefCall.exists_write
  Tactic.Certify.RefCall.exists_takes Tactic.Certify.RefCall.refines
  get_exists no_uncounted_read no_thunk_ref_read swap_exists shared_swap_exists modify_exists
  no_uncounted_write no_wrong_write runs exists_writes

end CertiLeanTest.Certify.CountedRefs
