/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Others
import CertiLean.Source.Claim.ForeignOp
import CertiLean.Tactic.Axioms

/-!
# A function that has no call of the calling thread alone

`lean_uv_tcp_connect` (Lean 4.37.0, src/runtime/uv/tcp.cpp:101-133) starts work of the event loop and returns a
promise. On success the request of the loop keeps one reference to the promise, and the caller gets a second one. When
libuv refuses the request, `delete req` drops the reference of the loop, and the function returns an error without the
promise. So what the loop does depends on the answer. And no successful call is one of the calling thread alone, where
the new promise has one reference.

Fifteen rows of the table of foreign calls have the result of `connect`, a promise of the event loop or an error. The
theorems hold for each of them. Thirteen of the C functions always keep a reference like `connect`. `next` of a timer or
of a signal does so too, unless `stop` came before: then only the caller has the new promise (timer.cpp:166-168,
signal.cpp:209-210), and the calling thread can be alone.

* `connects_step`: each step of the calling thread is one of an interleaving with what the loop does (`Connects`). So a
  claim about these interleavings is about runs that there are.
* `connected_meets`: the C function (`connected`) meets the contract for these interleavings.
* `connected_alone`: a call of it that the contract for the calling thread alone allows returns an error. So the claim
  must not ask for the other ones, and it does not: `gives.others` has the interleavings without a change only where the
  calling thread can be alone.
-/

namespace CertiLeanTest.Certify.LoopCalls

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract CertiLean.EmitC
open CertiLean.Source.Model
  (Answer Beside CallStep Change ForeignAnswers ForeignCall Interleaving Shape foreignCalls)

variable {runtime : Concrete.Runtime.Interface} {ghost : MpzGhost} {gives : ForeignAnswers} {c : ForeignCall}

/-- The row of `connect`: it borrows a socket and an address, and it returns a promise of the event loop or an error. -/
def connect : ForeignCall := (foreign_calls% [Std.Internal.UV.TCP.Socket.connect])[0]

example : connect ∈ foreignCalls := List.mem_of_getElem? (i := 130) rfl

example : connect = ⟨``Std.Internal.UV.TCP.Socket.connect, "lean_uv_tcp_connect",
    [.handle true, .borrowed (foreign_shape% Std.Net.SocketAddress), .erased],
    .either (.node 0 [.promise true] []) (.node 1 [Shape.ioError] [])⟩ := rfl

/-- The rows with this result. -/
example : (foreign_calls% [Std.Internal.UV.System.random, Std.Internal.UV.DNS.getAddrInfo,
    Std.Internal.UV.DNS.getNameInfo, Std.Internal.UV.Timer.next, Std.Internal.UV.Signal.next,
    Std.Internal.UV.TCP.Socket.connect, Std.Internal.UV.TCP.Socket.send, Std.Internal.UV.TCP.Socket.recv?,
    Std.Internal.UV.TCP.Socket.waitReadable, Std.Internal.UV.TCP.Socket.accept,
    Std.Internal.UV.TCP.Socket.waitAcceptable, Std.Internal.UV.TCP.Socket.shutdown, Std.Internal.UV.UDP.Socket.send,
    Std.Internal.UV.UDP.Socket.recv, Std.Internal.UV.UDP.Socket.waitReadable]).map (·.result) =
      List.replicate 15 connect.result := rfl

/-- **What the event loop does around a call**: nothing before it. After a call that returns a promise there is one more
reference to the promise, and after an error nothing changes. The C source has more changes, which the test leaves out:
most of these functions also change the count of a handle (`connect` keeps a reference to the socket, 113), and the loop
can finish its work before the call returns. A claim about all runs has these interleavings too. -/
def Connects (x : Interleaving) : Prop :=
  x.before = [] ∧ ∃ r o, x.result = .heap r ∧ x.left.heap r = some o ∧
    ((∃ a, o = Answer.record 0 [.heap a] [] ∧ x.after = [.count a (-2)]) ∨
      ∃ v, o = Answer.record 1 [v] [] ∧ x.after = [])

/-- The answers of such a row: a promise, or an error. -/
theorem connect_answer {strings : List Nat} {x : Answer} (typed : connect.result.Has strings x) :
    x = .node 0 [.promise true] [] ∨ ∃ e, x = .node 1 [e] [] := by
  rcases typed with ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩ | ⟨_, _, rfl, ⟨e, _, rfl, -, rfl⟩, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨e, rfl⟩

/-- **Each step of the calling thread is one of such an interleaving.** -/
theorem connects_step {args : List SourceValue} {s t : CertiLean.Runtime.State} {r : SourceValue}
    (result : c.result = connect.result) (step : c.Step gives args s t r) :
    ∃ last, Beside Connects (c.Step gives) args s last r := by
  obtain ⟨_, _, x, _, _, g, -, typed, -, -, -, -, -, made⟩ := id step
  rw [result] at typed
  rcases connect_answer typed with rfl | ⟨e, rfl⟩
  · -- The task has the address `g.next`, the promise the next one, and the result the one after it.
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    have found := (CertiLean.Runtime.State.allocate_preserves_lookup
      ((g.allocate (Answer.taskObject false .promised)).1.allocate (Answer.promiseObject true g.next)).1
      (Answer.record 0 [.heap (g.next + 1)] []) (g.next + 1) (Nat.ne_of_lt (Nat.lt_succ_self _))).trans
        (CertiLean.Runtime.State.allocate_lookup _ _)
    have counted : Change.Run Change.Step [.count (g.next + 1) (-2)] _ _ :=
      .cons (.count found trivial (by decide) fun h : CertiLean.Runtime.RefCount.multiThreaded 1 = .stuck =>
        nomatch h) .nil
    exact ⟨_, ⟨args, [], _, s, s, _, _, _⟩, ⟨rfl, _, _, rfl, CertiLean.Runtime.State.allocate_lookup _ _,
      .inl ⟨_, rfl, rfl⟩⟩, ⟨.nil, step, counted⟩, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    exact ⟨_, ⟨args, [], [], s, s, _, _, _⟩, ⟨rfl, _, _, rfl,
      CertiLean.Runtime.State.allocate_lookup _ _, .inr ⟨_, rfl, rfl⟩⟩, ⟨.nil, step, .nil⟩, rfl, rfl, rfl, rfl⟩

/-- **The C function**, from the calls of `runtime` in which the new promise has one reference. The request of the loop
adds one (uv/tcp.cpp:112-114). When the result is an error it is gone again (128). -/
def connected (runtime : Concrete.Runtime.Interface) : Concrete.Runtime.Interface :=
  { runtime with
    externalCall := fun external args m trace v out => ∃ r last, runtime.externalCall external args m trace v last ∧
      v = .pointer r Offset.zero ∧
        ((HeaderTagRelation last r 0 ∧ ∃ t, last.load .int64 r 8 = some (.pointer t Offset.zero) ∧
            last.store .int32 t 0 (.int (-2 : Int32).toUInt32) = some out) ∨
          HeaderTagRelation last r 1 ∧ out = last) }

/-- The C function has the changes of the loop around the calls of `runtime`. -/
theorem connected_interleaves {symbol : String} {dropped : List Bool} {x : Interleaving} (given : Connects x) :
    Interleaves runtime (connected runtime) ghost symbol dropped x := by
  obtain ⟨before, r, _, result, found, after⟩ := given
  intro _ _ _ names _ _ _ v last out _ enters call represents leaves
  obtain ⟨w, relation, -, related, agree⟩ := represents
  rw [before] at enters
  obtain rfl := enters.eq_of_nil
  rw [result] at related
  cases related with | cons related _ =>
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  refine ⟨_, last, call, rfl, ?_⟩
  rcases after with ⟨a, rfl, after⟩ | ⟨_, rfl, after⟩
  · have block := relation.constructors _ _ _ _ _ found rfl
    obtain ⟨_, field, read⟩ := block.objectField (index := 0) rfl
    obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp field
    rw [after] at leaves
    cases leaves with | cons move rest =>
    obtain rfl := rest.eq_of_nil
    cases move with | count _ _ _ _ _ store =>
    exact .inl ⟨⟨block.layout.validBlock, block.layout.tagFits, block.layout.tagRead⟩, _, read, agree a below ▸ store⟩
  · have block := relation.constructors _ _ _ _ _ found rfl
    rw [after] at leaves
    exact .inr ⟨⟨block.layout.validBlock, block.layout.tagFits, block.layout.tagRead⟩, leaves.eq_of_nil.symm⟩

/-- **The C function meets the contract for the interleavings with the loop**, when `runtime` has the calls of `e`. -/
theorem connected_meets {e : Entry} {dropped : List Bool} {own : CallStep}
    (includes : ContractLayer.IncludesOf [e] runtime ghost) :
    ContractLayer.IncludesOf [e.beside dropped own Connects] (connected runtime) ghost :=
  includesOf_beside (includesOf_beside_alone includes) fun _ => connected_interleaves

/-- **A call of the C function that the contract for the calling thread alone allows returns an error**: a new promise
has one reference there, and the loop has a second one. -/
theorem connected_alone {external : Clight.ExternalFunction} {args : List Value} {m out : Memory.State} {trace : _}
    {v : Value} {dropped : List Bool} {own : CallStep} (result : c.result = connect.result)
    (call : (connected runtime).externalCall external args m trace v out)
    (allowed : ((foreignEntry gives c).beside dropped own Interleaving.Alone).rule ghost args m v out) :
    ∃ r, v = .pointer r Offset.zero ∧ HeaderTagRelation out r 1 := by
  obtain ⟨r, last, -, rfl, ⟨-, t, field, store⟩ | ⟨tag, rfl⟩⟩ := call
  · obtain ⟨_, _, -, _, called, -, _, new, made⟩ := Entry.rule_of_beside (fun _ => id) allowed
    have typed := called.typed
    rw [result] at typed
    rcases connect_answer typed with rfl | ⟨e, rfl⟩
    · -- The contract has the count -1 at the block of the promise, and the loop has stored -2 there.
      cases made with | node children block =>
      cases children with | cons promise none =>
      cases none
      cases promise with | promise _ start =>
      have read := block.fields 0 _ rfl
      have same : out.load .int64 r 8 = last.load .int64 r 8 := by
        by_cases eq : t = r
        · subst eq
          exact Memory.State.load_store_other_same_block store (.inl (by decide))
        · exact ((Memory.State.store_agreesAt_of_ne (fun h => eq h.symm) store).load _ _).symm
      cases Option.some.inj ((same.trans field).symm.trans read)
      exact absurd (DecRef.CountAt.unique (DecRef.CountAt.of_store store) start.count.count) (by decide)
    · cases made with | node children block =>
      cases children with | cons _ none =>
      cases none
      exact ⟨r, rfl, .ofHeaderWord (new.new _ (List.mem_append_right _ (.head _))).2 (by decide)
        block.header.headerWordRead (show Memory.extractBitfield .i32 .unsigned 24 8
          (packedConstructorHeader 1 1 (constructorBlockBytes 1 0 0)) = UInt32.ofNat 1 by decide)⟩
  · exact ⟨r, rfl, tag⟩

#assert_axioms connects_step connected_meets connected_alone

end CertiLeanTest.Certify.LoopCalls
