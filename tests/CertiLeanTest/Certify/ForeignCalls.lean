/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.Others
import CertiLean.Tactic.Certify.Fresh.ForeignRuns
import CertiLean.Tactic.Axioms

/-! # Single rows of the table of foreign calls

The rows of the environment, the clock, the metadata of a file and the real path say more than their
declared result types. These tests pin what they allow and what they refuse, in the source step and in
the contract of the C function.

A call has only the answers of a relation `gives.has`. The fourth part has the largest relation at which a runtime
meets the contracts, one call of every row, and the calls that no runtime can make: at a relation of what
the C code returns, the contract has none of them. The order in which a function allocates its answer is the
subject of `ForeignOrder`.

The last part shows why the functions that read the address of an object are not in the table.
-/

namespace CertiLeanTest.Certify.ForeignCalls

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model
open CertiLean.Source.Model.ForeignCall (validKey metadataTag OnPath)
open CertiLean.Runtime

def getenv : ForeignCall := (foreign_calls% [IO.getEnv])[0]
def now : ForeignCall := (foreign_calls% [Std.Time.Timestamp.now])[0]
def stat : ForeignCall := (foreign_calls% [System.FilePath.metadata])[0]
def realpath : ForeignCall := (foreign_calls% [IO.FS.realPath])[0]

example : getenv ∈ foreignCalls ∧ now ∈ foreignCalls ∧ stat ∈ foreignCalls ∧ realpath ∈ foreignCalls :=
  ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩

/-- The table takes the C name, the parameters and the result from the declaration. -/
example : getenv = ⟨``IO.getEnv, "lean_io_getenv", [.borrowed .text, .erased],
    .either (.nullary 0) (.node 1 [.text] [])⟩ := rfl

/-- The real path takes its argument, and its answer may share it. -/
example : realpath.params = [.owned .text, .erased] ∧ realpath.strings = [0] ∧
    realpath.released [.text "/"] [1] = [1] := ⟨rfl, rfl, rfl⟩

/-- `send` of a socket takes over the array. What it reads there says whether it releases the array (`0`) or gives it to
the event loop (`1`). -/
example : let send := (foreign_calls% [Std.Internal.UV.TCP.Socket.send])[0]
    send.params = [.handle true, .sent (.array none .bytes), .erased] ∧ send.concurrent = true ∧
      (∀ x, send.released [x, .node 0 [.array 0 []] []] [1, 2] = [2]) ∧
      (∀ x, send.given [x, .node 0 [.array 0 []] []] [1, 2] = []) ∧
      (∀ x y, send.released [x, .node 1 [y] []] [1, 2] = []) ∧ ∀ x y, send.given [x, .node 1 [y] []] [1, 2] = [2] :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## The environment -/

example (key : String) (x : Answer) : getenv.Narrow [.text key] x ↔ x = .environment none ∨
    (validKey key = true ∧ ∃ value, x = .environment (some value)) := by
  rw [ForeignCall.Narrow, ite_eq_left (show getenv.name = ``IO.getEnv from rfl)]
  constructor
  · intro narrow
    exact narrow key rfl
  · rintro narrow _ same
    cases same
    exact narrow

example : validKey "" = false ∧ validKey "a=b" = false ∧ validKey "a\x00b" = false ∧
    validKey "a" = true := by
  simp only [validKey, String.contains_char_eq]
  decide

/-- A missing key returns none directly at every memory: this is a call of the contract. -/
theorem absent {gives : ForeignAnswers} {ghost : MpzGhost}
    {m : CertiLean.CompCert.V318.Concrete.Memory.State} (room : Contract.Roomy ghost m)
    {key : CertiLean.CompCert.V318.Concrete.Value} {text : String}
    (held : CertiLean.Source.Claim.stringObjectRep.holds m text key)
    (given : gives.has getenv [.text text] (.tagged 0)) :
    (Contract.foreignEntry gives getenv).rule ghost [key] m (.long (taggedWord 0)) m := by
  refine ⟨[.text text], .tagged 0, given, m,
    ⟨⟨key, [], .text text, [], rfl, rfl, ⟨.inl ⟨text, rfl⟩, held⟩, rfl, rfl⟩, .inl rfl, ?_,
      (by decide : 0 < smallNatBound CertiLean.RuntimeLimits.lean64), ⟨m, m, rfl, rfl, .done⟩, room⟩,
    .refl .tagged⟩
  rw [ForeignCall.Narrow, ite_eq_left (show getenv.name = ``IO.getEnv from rfl)]
  exact fun _ _ => .inl rfl

/-- And every call of the contract with this answer returns the word of none, and changes no block that
existed before. -/
theorem absent_only {gives : ForeignAnswers} {ghost : MpzGhost}
    {m out : CertiLean.CompCert.V318.Concrete.Memory.State}
    {key v : CertiLean.CompCert.V318.Concrete.Value}
    (answers : ∀ inputs x, gives.has getenv inputs x → x = .tagged 0)
    (call : (Contract.foreignEntry gives getenv).rule ghost [key] m v out) :
    v = .long (taggedWord 0) ∧ m.PreservesExistingBlocks out := by
  obtain ⟨_, _, given, _, called, kept, _, _, made⟩ := call
  obtain rfl := answers _ _ given
  obtain ⟨_, _, rfl, drop, walk⟩ := called.counts
  rw [ForeignCall.released_eq_nil (c := getenv) rfl] at drop
  rw [ForeignCall.given_eq_nil (c := getenv) rfl] at walk
  obtain rfl := drop
  cases walk
  cases made
  exact ⟨rfl, kept⟩

/-- **When the runtime can give no value and the empty value, no value is an answer at every key, and
the empty value exactly at a valid one.** The choice is local to a call. -/
theorem choices {gives : ForeignAnswers} {s : State} {v world : Value} {text : String}
    (key : StringAt s text v) (none : gives.has getenv [.text text] (.tagged 0))
    (some : gives.has getenv [.text text] (.environment (some ""))) :
    getenv.Step gives [v, world] s s (.tagged 0) ∧
    (getenv.Step gives [v, world] s ((Answer.environment (.some "")).run [v] s).1
      (.heap (s.next + 1)) ↔ validKey text = true) := by
  have reads : ForeignCall.Reads s getenv.params [v, world] [v] [.text text] :=
    ⟨v, [world], rfl, [], .text text, [], rfl, rfl, ⟨.inl ⟨text, rfl⟩, key⟩, world, [], rfl, rfl, rfl, rfl⟩
  have start : getenv.name = ``IO.getEnv := rfl
  refine ⟨⟨[v], [.text text], .tagged 0, s, s, s, reads, .inl rfl, ⟨none, ?_⟩,
    (by decide : 0 < smallNatBound CertiLean.RuntimeLimits.lean64), .nil _, rfl, .done, rfl⟩, ?_,
    fun valid => ?_⟩
  · rw [ForeignCall.Narrow, ite_eq_left start]
    exact fun _ _ => .inl rfl
  · rintro ⟨args, inputs, x, u, t, _, read, _, ⟨_, narrow⟩, _, _, _, _, result⟩
    obtain ⟨_, _, one, _, x', _, rfl, rfl, ⟨has, held⟩, _, _, _, rfl, rfl, rfl⟩ := read
    cases one
    rcases has with ⟨other, rfl⟩ | ⟨_, member, _⟩
    · rw [ForeignCall.Narrow, ite_eq_left start] at narrow
      rcases narrow other rfl with rfl | ⟨valid, _⟩
      · cases result
      · exact (key.unique held).symm ▸ valid
    · cases member
  · refine ⟨[v], [.text text], .environment (.some ""), s, s, s, reads,
      .inr ⟨_, _, rfl, ⟨_, _, rfl, .inl ⟨"", rfl⟩, rfl⟩, rfl⟩, ⟨some, ?_⟩, ?_, .nil _, rfl, .done, rfl⟩
    · rw [ForeignCall.Narrow, ite_eq_left start]
      rintro _ same
      cases same
      exact .inr ⟨valid, "", rfl⟩
    · simp only [Answer.environment, Answer.Fits, Answer.AllFit]
      decide

/-- An invalid key has no value. -/
example : ¬ getenv.Narrow [.text "a=b"] (.environment (some "")) := by
  rw [ForeignCall.Narrow, ite_eq_left (show getenv.name = ``IO.getEnv from rfl)]
  intro narrow
  rcases narrow _ rfl with same | ⟨valid, _⟩
  · cases same
  · rw [show validKey "a=b" = false by simp only [validKey, String.contains_char_eq]; decide] at valid
    cases valid

/-! ## The clock -/

/-- The clock contract has a call that returns the epoch, also with no initial heap. -/
theorem epochCall {gives : ForeignAnswers} (given : gives.has now [] (.clock 0 0)) {ghost : MpzGhost}
    (framed : ghost.Framed) {m : CertiLean.CompCert.V318.Concrete.Memory.State}
    (room : Contract.Roomy ghost m) : ∃ v out, Contract.Returned ghost [] (.clock 0 0) m v out ∧
      (Contract.foreignEntry gives now).rule ghost [] m v out := by
  have called : Contract.Called ghost now [] (.clock 0 0) [] m m := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ⟨m, m, rfl, rfl, .done⟩, room⟩
    · exact .inl ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨0, rfl⟩, _, _, rfl, ⟨0, rfl⟩, rfl⟩, rfl⟩,
        rfl⟩, rfl⟩
    · rw [ForeignCall.Narrow, ite_eq_right (by decide),
        ite_eq_left (show now.name = ``Std.Time.Timestamp.now from rfl)]
      exact ⟨0, rfl⟩
    · simp only [Answer.clock, Answer.Fits, Answer.AllFit]
      decide
  obtain ⟨v, out, -, returned⟩ := called.exists_builds (fun _ => 0) framed
  exact ⟨v, out, returned, _, _, given, m, called, returned⟩

/-- A clock answer at the epoch fits the representation. -/
theorem epoch {gives : ForeignAnswers} (given : gives.has now [] (.clock 0 0)) (s : State) (world : Value) :
    now.Step gives [world] s ((Answer.clock 0 0).run [] s).1 (.heap (s.next + 1)) := by
  refine ⟨[], [], .clock 0 0, s, s, s, ⟨world, [], rfl, rfl, rfl, rfl⟩, ?_, ⟨given, ?_⟩, ?_, .nil _, rfl,
    .done, rfl⟩
  · exact .inl ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨0, rfl⟩, _, _, rfl, ⟨0, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩
  · rw [ForeignCall.Narrow, ite_eq_right (by decide), ite_eq_left (show now.name = ``Std.Time.Timestamp.now from rfl)]
    exact ⟨0, rfl⟩
  · simp only [Answer.clock, Answer.Fits, Answer.AllFit]
    decide

/-! ## Files -/

/-- The file size and link count precede the kind byte. -/
example : Answer.metadata ⟨0, 2⟩ ⟨1, 3⟩ 258 4 1 =
    .node 0 [.node 0 [.node 0 [.integer 0] [2,0,0,0], .node 0 [.integer 1] [3,0,0,0]]
      [2,1,0,0,0,0,0,0,4,0,0,0,0,0,0,0,1]] [] := rfl

/-- The errors with a file name keep the path, the others do not. -/
example : (Answer.error 11 2 "").kept = [0] ∧ (Answer.error 12 22 "").kept = [0] ∧
    (Answer.error 5 5 "").kept = [] := ⟨rfl, rfl, rfl⟩

/-- A path with a NUL byte has one answer, whatever the system would say. -/
theorem onPath_nul (other : Answer → Prop) (x : Answer) : OnPath "a\x00b" other x ↔
    x = .error 12 22 "string contains NUL bytes" := by
  rw [OnPath, ite_eq_left (by rw [String.contains_char_eq]; decide)]

/-- A condition on the path of a call that reads one path. -/
private theorem forall_path {text : String} {p : String → Prop} :
    (∀ path, [Answer.text text] = [Answer.text path] → p path) ↔ p text :=
  ⟨fun all => all _ rfl, fun held _ same => by cases same; exact held⟩

/-- **So it is for the real path of a file**: the row allows this error and nothing else. -/
example (x : Answer) : realpath.Narrow [.text "a\x00b"] x ↔
    x = .error 12 22 "string contains NUL bytes" := by
  rw [ForeignCall.Narrow, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (show realpath.name = ``IO.FS.realPath from rfl), forall_path, onPath_nul]

/-- **And for the metadata of a file.** -/
example (x : Answer) : stat.Narrow [.text "a\x00b"] x ↔
    x = .error 12 22 "string contains NUL bytes" := by
  rw [ForeignCall.Narrow, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (show stat.name = ``System.FilePath.metadata from rfl), forall_path, onPath_nul]

example : metadataTag 2 = 11 ∧ metadataTag 5 = 5 ∧ metadataTag 22 = 12 ∧ metadataTag 14 = 1 := by decide

/-- **The C rule of the last release has a run at every new file and lock** that the contract allows:
`lean_del_core` can free the block of a new external object of a plain class. -/
theorem release_exists {m : CertiLean.CompCert.V318.Concrete.Memory.State}
    {b : CertiLean.CompCert.V318.Concrete.Block} {cls : Nat} (plain : PlainClass cls)
    (made : Contract.ExternalBlock m b cls false) :
    ∃ out, RefCountRuntimeLayer.ScalarRelease m b out := by
  obtain ⟨out, _, freed, -⟩ := (made.header plain).mallocFree
  exact ⟨out, .intro (.inr (.inr rfl)) (made.header plain).tagRead (made.header plain).sized freed⟩

/-- Every memory with room has a later one with such an object. -/
example {ghost : MpzGhost} (framed : ghost.Framed)
    {m : CertiLean.CompCert.V318.Concrete.Memory.State} (room : Contract.Roomy ghost m) {cls : Nat}
    (plain : PlainClass cls) : ∃ made b out, m.PreservesExistingBlocks made ∧
      Contract.ExternalBlock made b cls false ∧ RefCountRuntimeLayer.ScalarRelease made b out := by
  obtain ⟨_, made, -, ⟨kept, _, _, shown⟩, -⟩ := Contract.exists_builds (args := []) (fun _ => 0) framed
    (.external cls false) room (.inr plain) (fun _ inside => nomatch inside)
  cases shown with
  | external held =>
    obtain ⟨out, freed⟩ := release_exists plain held
    exact ⟨made, _, out, kept, held, freed⟩

/-! ## The answers of a relation

The contract at the relation with every answer asks a runtime for calls that it cannot make: a lock call
at a file, or a number of heartbeats that is no machine word. So a claim holds for every relation, and the
real runtime meets the contract at each relation whose answers it can give. -/

/-- **Every runtime meets the contracts of all rows at the relation `ownAnswers`**, also one that has no call. -/
example (runtime : Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf (foreignCalls.map (Contract.foreignEntry (Contract.ownAnswers runtime ghost)))
      runtime ghost :=
  Contract.includesOf_ownAnswers runtime ghost foreignCalls

/-- **An answer for which the model has no call is in this relation**, also one that the function never
returns. So the relation is no list of what a function returns. -/
theorem own_of_no_call {runtime : Interface} {ghost : MpzGhost} {c : ForeignCall} {inputs : List Answer}
    {x : Answer} (none : ∀ args m w, ¬ Contract.Called ghost c inputs x args m w) :
    (Contract.ownAnswers runtime ghost).has c inputs x :=
  fun args m w called => absurd called (none args m w)

/-- **Every row has a call at a relation with one answer of the row**, from the empty heap of any
memory: the premises of the refinement of the call hold together. -/
example (op : ForeignOp) (code : Lean.Name → CertiLean.CompCert.V318.Concrete.Value)
    (initial : CertiLean.CompCert.V318.Concrete.Memory.State) :
    ∃ (later : BlockAllocation) (t u : State) (out last : CertiLean.CompCert.V318.Concrete.Memory.State)
      (values : List Value) (r : Value) (words : List CertiLean.CompCert.V318.Concrete.Value)
      (v : CertiLean.CompCert.V318.Concrete.Value),
      later.ArgumentsRelation (presentBy op.1.dropped values) words ∧
        op.1.Step ForeignCall.sampleAnswers values t u r ∧
        (Contract.foreignEntry ForeignCall.sampleAnswers op.1).rule
          (MpzGhost.withMalloc later t.heap).headed words out v last := by
  obtain ⟨later, t, u, out, last, values, r, words, v, -, -, -, related, step, rule⟩ :=
    ForeignCalls.exists_run op (gives := ForeignCall.sampleAnswers) ⟨rfl, rfl⟩
      (ForeignCalls.exists_run_initial op code initial (digits := .witness))
  exact ⟨later, t, u, out, last, values, r, words, v, related, step, rule⟩

def lock : ForeignCall := (foreign_calls% [Std.BaseMutex.lock])[0]
def heartbeats : ForeignCall := (foreign_calls% [IO.getNumHeartbeats])[0]
def random : ForeignCall := (foreign_calls% [IO.getRandomBytes])[0]
def thread : ForeignCall := (foreign_calls% [IO.getTID])[0]

/-- **An answer of another type than the declared result asks for no call.** The number of a thread is a `UInt64`, so
the model has no call with a string as its answer, from any memory and at any ghost. The string is in the relation
of every runtime. -/
example (runtime : Interface) (ghost : MpzGhost) (inputs : List Answer) (s : String) :
    (Contract.ownAnswers runtime ghost).has thread inputs (.text s) :=
  own_of_no_call fun _ _ _ called => by
    obtain ⟨_, _, same⟩ := called.typed
    exact nomatch same

/-- At a ghost that reads no number no memory has room for a new one. So the model has no call there, and one
byte is an answer to a call for none, whatever the runtime is. -/
example (runtime : Interface) (capacity : Nat) (byte : UInt8) :
    (Contract.ownAnswers runtime ⟨fun _ _ => none⟩).has random [.scalar (.usize 0)]
      (.node 0 [.bytes capacity [byte]] []) :=
  own_of_no_call fun _ _ w called => by
    obtain ⟨_, _, _, _, number, -⟩ := called.room w (Nat.le_refl _) 0
    exact nomatch number

/-- At the ghost of the closed claims every memory has room, so the model has such a call from every memory. -/
theorem random_called (byte : UInt8) (m : CertiLean.CompCert.V318.Concrete.Memory.State) :
    Contract.Called MpzGhost.ofExtent random [.scalar (.usize 0)] (.node 0 [.bytes 1 [byte]] [])
      [.long 0] m m :=
  ⟨⟨_, [], _, [], rfl, rfl, ⟨0, by decide, rfl, rfl⟩, rfl, rfl⟩,
    .inl ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl⟩, rfl⟩, rfl⟩, trivial,
    ⟨Nat.zero_le _, (by decide : 1 < CertiLean.RuntimeLimits.lean64.maxCtorFields), by decide, rfl,
      ⟨Nat.le_refl 1, by decide⟩, trivial⟩,
    ⟨m, m, rfl, rfl, .done⟩, fun later _ i => Contract.allocates_exists later i⟩

/-- **Where the model has a call, an answer that the function never returns is left out.** Take a memory in which a
call for no random bytes can have one byte as its answer (`called`), and a function whose answers to such a call
have no bytes (`empty`), as the C function has (io.cpp:888). Then one byte is no answer of `ownAnswers`. Both
premises are needed. -/
theorem random_not_own {runtime : Interface} {ghost : MpzGhost} {capacity : Nat} {byte : UInt8}
    {args : List CertiLean.CompCert.V318.Concrete.Value}
    {m w : CertiLean.CompCert.V318.Concrete.Memory.State}
    (called : Contract.Called ghost random [.scalar (.usize 0)] (.node 0 [.bytes capacity [byte]] []) args m w)
    (empty : ∀ v out n data, Contract.runsOf runtime random args m v out →
      Contract.Returned ghost args (.node 0 [.bytes n data] []) w v out → data = []) :
    ¬ (Contract.ownAnswers runtime ghost).has random [.scalar (.usize 0)]
      (.node 0 [.bytes capacity [byte]] []) :=
  Contract.not_ownAnswers_iff.mpr ⟨args, m, w, called, fun v out run returned =>
    nomatch empty v out capacity [byte] run returned⟩

/-- Both premises hold together, here for a runtime without any call. -/
example (byte : UInt8) (m : CertiLean.CompCert.V318.Concrete.Memory.State) :
    ¬ (Contract.ownAnswers .empty MpzGhost.ofExtent).has random [.scalar (.usize 0)]
      (.node 0 [.bytes 1 [byte]] []) :=
  random_not_own (random_called byte m) fun _ _ _ _ run => run.elim

/-- The relation with every answer and all interleavings. -/
def every : ForeignAnswers := ⟨fun _ _ _ => True, fun _ _ => True⟩

/-- At `every` the contract of the lock asks for a call at every external object, a file for example. -/
theorem lock_every {ghost : MpzGhost} {m : CertiLean.CompCert.V318.Concrete.Memory.State}
    (room : Contract.Roomy ghost m)
    {b : CertiLean.CompCert.V318.Concrete.Block} {cls : Nat}
    (tag : HeaderTagRelation m b SpecialTag.external.encode) (held : ExternalAt m b cls) :
    (Contract.foreignEntry every lock).rule ghost
      [.pointer b CertiLean.CompCert.V318.Concrete.Offset.zero] m (.long (taggedWord 0)) m :=
  ⟨[.external cls false], .tagged 0, trivial, m,
    ⟨⟨_, [], _, [], rfl, rfl, ⟨b, cls, rfl, tag, held, rfl⟩, rfl, rfl⟩, rfl, trivial,
      (by decide : 0 < smallNatBound CertiLean.RuntimeLimits.lean64), ⟨m, m, rfl, rfl, .done⟩, room⟩,
    .refl .tagged⟩

/-- **At a relation with answers for locks alone the contract has no call at another object.** -/
theorem lock_only {gives : ForeignAnswers} {mutex : Nat}
    (answers : ∀ inputs x, gives.has lock inputs x → inputs = [.external mutex false])
    {ghost : MpzGhost} {m out : CertiLean.CompCert.V318.Concrete.Memory.State}
    {b : CertiLean.CompCert.V318.Concrete.Block} {v : CertiLean.CompCert.V318.Concrete.Value}
    {cls : Nat} (held : ExternalAt m b cls)
    (call : (Contract.foreignEntry gives lock).rule ghost
      [.pointer b CertiLean.CompCert.V318.Concrete.Offset.zero] m v out) : cls = mutex := by
  obtain ⟨inputs, x, given, _, ⟨⟨_, _, _, _, same, rfl, ⟨_, cls', eq, -, at_, rfl⟩, -⟩, _⟩, -⟩ := call
  have inputs := answers _ _ given
  cases same
  cases eq
  cases inputs
  exact held.unique at_

/-- **At a relation whose numbers of heartbeats are machine words the contract has no larger one.** -/
theorem heartbeats_only {gives : ForeignAnswers}
    (answers : ∀ inputs x, gives.has heartbeats inputs x → ∃ n < 2 ^ 64, x = .natural n)
    {ghost : MpzGhost} {m out : CertiLean.CompCert.V318.Concrete.Memory.State}
    {v : CertiLean.CompCert.V318.Concrete.Value}
    (call : (Contract.foreignEntry gives heartbeats).rule ghost [] m v out) :
    ∃ n < 2 ^ 64, Contract.Returned ghost [] (.natural n) m v out := by
  obtain ⟨_, _, given, _, called, returned⟩ := call
  obtain ⟨n, below, rfl⟩ := answers _ _ given
  obtain ⟨_, _, rfl, rfl, walk⟩ := called.counts
  cases walk
  exact ⟨n, below, returned⟩

/-- **The relation sees how many bytes a call asks for.** At a relation that has for this number only byte
arrays of this length and errors, a call for none returns none. -/
theorem random_none {gives : ForeignAnswers}
    (answers : ∀ n x, gives.has random [.scalar (.usize n)] x →
      (∃ capacity data, x = .node 0 [.bytes capacity data] [] ∧ data.length = n.toNat) ∨
        ∃ e, x = .node 1 [e] [])
    {ghost : MpzGhost} {m out : CertiLean.CompCert.V318.Concrete.Memory.State}
    {v : CertiLean.CompCert.V318.Concrete.Value}
    (call : (Contract.foreignEntry gives random).rule ghost [.long 0] m v out) :
    ∃ x before, Contract.Returned ghost [.long 0] x before v out ∧
      ((∃ capacity, x = .node 0 [.bytes capacity []] []) ∨ ∃ e, x = .node 1 [e] []) := by
  obtain ⟨inputs, x, given, before, ⟨⟨_, _, _, _, same, rfl, ⟨n, _, value, rfl⟩, -, rfl⟩, _⟩, made⟩ := call
  cases same
  injection value with zero
  rcases answers _ _ given with ⟨capacity, data, rfl, size⟩ | ⟨e, rfl⟩
  · have none : data = [] :=
      List.length_eq_zero_iff.mp (size.trans (congrArg UInt64.toNat zero).symm)
    exact ⟨_, before, made, .inl ⟨capacity, by rw [none]⟩⟩
  · exact ⟨_, before, made, .inr ⟨e, rfl⟩⟩

/-! ## Calls of the tables at the name of a row -/

/-- **At the relation without answers a row adds no call to the primitives**, although its name is one of the
tables. `IO.initializing` is a row, so `Primitives.call_of_withTables` does not cover it. -/
example {p : Primitives} {values : List Value} {state later : State} {result : Value}
    (call : (p.withTables .none).call ``IO.initializing values state later result) :
    p.call ``IO.initializing values state later result := by
  have arrays : ``IO.initializing ∉ ArrayOp.all.map ArrayOp.name := by decide +kernel
  have nats : ``IO.initializing ∉ NatCallOp.all.map NatCallOp.name := by decide +kernel
  have fixed : ``IO.initializing ∉ RuntimeTable.kinds.flatMap fun kind => kind.all.map kind.table.name := by
    decide +kernel
  exact Primitives.call_of_withTables_of_unanswered
    (fun op same => arrays (List.mem_map.mpr ⟨op, op.mem_all, same⟩))
    (fun op same => nats (List.mem_map.mpr ⟨op, op.mem_all, same⟩)) (fun op => by cases op <;> decide)
    (fun kind op same => fixed (List.mem_flatMap.mpr
      ⟨kind, kind.mem_kinds, List.mem_map.mpr ⟨op, kind.mem_all op, same⟩⟩))
    (fun _ _ _ _ given => given) call

/-! ## Addresses

`ptrEq` and the functions built on it read the addresses of two objects as numbers of type `size_t` and
compare the numbers. CompCert keeps a pointer that is cast to `size_t` as a pointer, and compares two
values of this type only when both are numbers. -/

/-- **No comparison at type `size_t` has a result at a pointer**, on either side. -/
theorem compare_address {Memory : Type}
    (context : CertiLean.CompCert.V318.Concrete.Scalar.Context Memory)
    (comparison : CertiLean.CompCert.V318.Concrete.Scalar.Comparison)
    (block : CertiLean.CompCert.V318.Concrete.Block) (offset : CertiLean.CompCert.V318.Concrete.Offset)
    (other : CertiLean.CompCert.V318.Concrete.Value) (memory : Memory) :
    CertiLean.CompCert.V318.Concrete.Scalar.compare context comparison
        (.pointer block offset) CertiLean.EmitC.ScalarClight.uint64Type
        other CertiLean.EmitC.ScalarClight.uint64Type memory = none ∧
      CertiLean.CompCert.V318.Concrete.Scalar.compare context comparison
        other CertiLean.EmitC.ScalarClight.uint64Type
        (.pointer block offset) CertiLean.EmitC.ScalarClight.uint64Type memory = none := by
  cases comparison <;> cases other <;> exact ⟨rfl, rfl⟩

/-- The expression that `lean_usize_dec_eq` returns. -/
abbrev sizesEqual (a1 a2 : CertiLean.CompCert.V318.Clight.Ident) : CertiLean.CompCert.V318.Clight.Expr :=
  .binary .equal (.variable a1 CertiLean.EmitC.ScalarClight.uint64Type)
    (.variable a2 CertiLean.EmitC.ScalarClight.uint64Type) CertiLean.EmitC.UIntHeaderClight.intType

example (a1 a2 : CertiLean.CompCert.V318.Clight.Ident) :
    (CertiLean.EmitC.UIntHeaderClight.decEq .usize a1 a2).body = .return (some (sizesEqual a1 a2)) := rfl

/-- **`lean_usize_dec_eq` returns nothing at an address.** When a parameter holds a pointer, the expression
that it returns has no value. The C code of `ptrEq` compares two addresses with this function, so a claim
that it returns a result at a heap object is false. -/
theorem address_uncompared {program : CertiLean.CompCert.V318.Concrete.CheckedProgram}
    {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {locals : CertiLean.CompCert.V318.ClightSemantics.LocalEnvironment
      (CertiLean.CompCert.V318.Concrete.clightModel program runtime)}
    {temps : CertiLean.CompCert.V318.ClightSemantics.TempEnvironment
      (CertiLean.CompCert.V318.Concrete.clightModel program runtime)}
    {memory : CertiLean.CompCert.V318.Concrete.Memory.State}
    {a a1 a2 : CertiLean.CompCert.V318.Clight.Ident}
    {block : CertiLean.CompCert.V318.Concrete.Block} {offset : CertiLean.CompCert.V318.Concrete.Offset}
    {result : CertiLean.CompCert.V318.Concrete.Value} (parameter : a = a1 ∨ a = a2)
    (held : CertiLean.CompCert.V318.ClightSemantics.EvalExpr
      (CertiLean.CompCert.V318.Concrete.clightModel program runtime) locals temps memory
      (.variable a CertiLean.EmitC.ScalarClight.uint64Type) (.pointer block offset)) :
    ¬ CertiLean.CompCert.V318.ClightSemantics.EvalExpr
      (CertiLean.CompCert.V318.Concrete.clightModel program runtime) locals temps memory
      (sizesEqual a1 a2) result := by
  have functional :=
    (CertiLean.CompCert.V318.Concrete.Laws.stepFunctional program runtime).toEvalFunctional
  intro run
  obtain ⟨_, _, left, right, compared⟩ := run.binary_components
  rcases parameter with rfl | rfl
  · cases CertiLean.CompCert.V318.ClightSemantics.EvalExpr.unique functional left held
    exact nomatch (compare_address _ .equal block offset _ memory).1.symm.trans compared
  · cases CertiLean.CompCert.V318.ClightSemantics.EvalExpr.unique functional right held
    exact nomatch (compare_address _ .equal block offset _ memory).2.symm.trans compared

/-- **`lean_ptr_addr` returns a pointer**, which is the C value of no number of the source. So
`ptrAddrUnsafe`, and `ShareCommon.Object.ptrHash` and `withPtrAddrUnsafe`, which pass its result on, have
no claim in which a `USize` or a `UInt64` is a number. -/
theorem address_kept {Memory : Type}
    (context : CertiLean.CompCert.V318.Concrete.Scalar.Context Memory) (memory : Memory)
    (block : CertiLean.CompCert.V318.Concrete.Block) (offset : CertiLean.CompCert.V318.Concrete.Offset)
    (object : CertiLean.CompCert.V318.Clight.CType) (attributes : CertiLean.CompCert.V318.Clight.Attr) :
    CertiLean.CompCert.V318.Concrete.Scalar.cast context (.pointer block offset)
        (.pointer object attributes) CertiLean.EmitC.ScalarClight.uint64Type memory =
      some (.pointer block offset) ∧
    ∀ x : CertiLean.Runtime.Scalar, CertiLean.EndToEnd.scalarValue x ≠ .pointer block offset :=
  ⟨rfl, fun x same => by cases x <;> cases same⟩

#assert_axioms absent absent_only choices epoch epochCall lock_every lock_only heartbeats_only random_none
#assert_axioms release_exists compare_address address_uncompared address_kept
#assert_axioms prefix CertiLean.Source.Model.ForeignCall
#assert_axioms prefix CertiLean.Source.Model.ForeignOp
#assert_axioms prefix CertiLean.Source.Model.Answer
#assert_axioms prefix CertiLean.Source.Model.Shape
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.ForeignCalls

end CertiLeanTest.Certify.ForeignCalls
