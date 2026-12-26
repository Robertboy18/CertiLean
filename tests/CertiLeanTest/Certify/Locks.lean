/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# The lock protocol of a certificate

A claim about a function that takes locks is about runs in which the thread takes no lock that it holds and gives back
only locks that it holds. The certificate has the theorem `locks` when every run of the function is one of these:

* `add` and `addShared` take a lock, work and give it back, `addTwice` calls `add` two times, and `guarded` applies the
  closure of its caller while it holds the lock;
* `addPositive` gives the lock back in both branches of a `cases`.

It has none, and the report names the condition, for a function that takes its lock twice (`twice`), one that does so in
some runs (`again`), one that keeps the lock (`keep`), one that gives back a lock that it did not take (`giveBack`), and
one that waits with it (`await`).

`KeepsLocks` is about every run. At primitives where each lock call returns it is false for `twice`, and also for
`again`, where another run with the same start, end and result keeps the protocol.
-/

namespace CertiLeanTest.Certify.Locks

open Lean CertiLean

/-- Adds to a counter that a lock guards. -/
def add (lock : Std.BaseMutex) (total : IO.Ref Nat) (n : Nat) : BaseIO Unit := do
  lock.lock
  total.modify (· + n)
  lock.unlock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean add

/-- Adds to a counter that a lock for one writer or many readers guards. -/
def addShared (lock : Std.BaseSharedMutex) (total : IO.Ref Nat) (n : Nat) : BaseIO Unit := do
  lock.write
  total.modify (· + n)
  lock.unlockWrite

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addShared

/-- Calls a function two times that takes the lock and gives it back. -/
def addTwice (lock : Std.BaseMutex) (total : IO.Ref Nat) (n : Nat) : BaseIO Unit := do
  add lock total n
  add lock total n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addTwice

/-- Gives the lock back in both branches. -/
def addPositive (lock : Std.BaseMutex) (total : IO.Ref Nat) (n : Nat) : BaseIO Nat := do
  lock.lock
  if n == 0 then
    lock.unlock
    return 0
  else
    total.modify (· + n)
    lock.unlock
    return n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addPositive

/-- Applies a closure of its caller while it holds the lock. -/
@[noinline] def guarded (lock : Std.BaseMutex) (work : Unit → BaseIO Nat) : BaseIO Nat := do
  lock.lock
  let n ← work ()
  lock.unlock
  return n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean guarded

/-- Takes its lock twice, which C++ gives no meaning. -/
def twice (lock : Std.BaseMutex) : BaseIO Unit := do
  lock.lock
  lock.lock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice

/-- Takes the lock once more in the runs that got it. -/
def again (lock : Std.BaseMutex) : BaseIO Unit := do
  if ← lock.tryLock then lock.lock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean again

/-- Keeps the lock for its caller. -/
def keep (lock : Std.BaseMutex) : BaseIO Unit := lock.lock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keep

/-- Gives back a lock that its caller took. -/
def giveBack (lock : Std.BaseMutex) : BaseIO Unit := lock.unlock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean giveBack

/-- Waits with a lock that its caller took. -/
def await (condition : Std.Condvar) (lock : Std.BaseMutex) : BaseIO Unit := condition.wait lock

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean await

/-- What the report says of the locks of `function`: whether the certificate has the theorem, by the domain of the
claim. -/
def kept (function : Name) (calls : Array Name) : MetaM (Option Bool) := do
  let domains ← CertiLeanCertify.claimDomains (function ++ `certified.refines) calls
  return [true, false].find? fun kept => domains.contains (CertiLeanCertify.lockDomain kept)

run_meta do
  let mutex := #[``Std.BaseMutex.lock, ``Std.BaseMutex.unlock]
  for (function, calls, expected) in
      [(``add, mutex, some true), (``addShared, #[``Std.BaseSharedMutex.write], some true),
        (``addTwice, mutex, some true), (``addPositive, mutex, some true), (``guarded, mutex, some true),
        (``twice, mutex, some false), (``again, #[``Std.BaseMutex.tryLock], some false), (``keep, mutex, some false),
        (``giveBack, mutex, some false),
        (``await, #[``Std.Condvar.wait], some false), (``add, #[``ST.Prim.Ref.get], none)] do
    let found ← kept function calls
    unless found == expected do throwError "{function}: {found}"

/-! ## The property is false for `twice` and for `again` -/

open CertiLean.Runtime CertiLean.CompCert.V318.Concrete.Runtime

/-- Primitives where every lock call returns, with any result, and changes nothing. -/
def idle : Primitives :=
  { Source.Model.prims with call := fun name _ state later _ => (lockAct? name).isSome = true ∧ later = state }

/-- A thread that holds no lock does not keep the protocol when it takes one twice, also when the first call only
attempts to take it. -/
theorem taken_twice {act : LockAct} (first : act = .take .alone ∨ act = .attempt .alone) {lock : Value}
    {rest : List Value} {result : Value} (got : result ≠ .scalar (.uint8 0)) {result' : Value} {held : Held} :
    ¬ LockProtocol [⟨act, lock :: rest, result⟩, ⟨.take .alone, lock :: rest, result'⟩] [] held := by
  rintro (_ | ⟨one, _ | ⟨two, -⟩⟩)
  obtain ⟨_, _, same, free, -⟩ := two
  cases same
  have holds := free.resolve_left nofun
  rcases first with rfl | rfl
  · obtain ⟨_, _, same, -, rfl⟩ := one
    cases same
    exact holds _ List.mem_cons_self rfl
  · obtain ⟨_, _, same, -, ⟨-, rfl⟩ | ⟨none, -⟩⟩ := one
    · cases same
      exact holds _ List.mem_cons_self rfl
    · exact got none

/-- At these primitives every call of a lock primitive returns, and the log has it. -/
theorem idle_call {globals : GlobalInfo} {P : List (Lean.Compiler.LCNF.Decl .impure)} {name : Name} {act : LockAct}
    (same : lockAct? name = some act) (arguments : List Value) (state : State) (log : List LockEvent)
    (result : Value) :
    loggedCalls (idle.withPartialApply globals) (fun _ _ _ _ _ => False) P name arguments (state, log)
      (state, log ++ [⟨act, arguments, result⟩]) result :=
  Source.closedCall_prim ⟨⟨by rw [same]; rfl, rfl⟩, by rw [lockEvents_some same]⟩

/-- `twice` returns at these primitives, and its run is against the protocol. -/
theorem twice_breaks : ¬ KeepsLocks idle (.ofDecls [twice.certified.declaration]) (fun _ _ _ _ _ => False)
    [twice.certified.declaration] ``twice := by
  intro keeps
  have named : twice.certified.declaration.name = ``twice := by decide +kernel
  have take : lockAct? ``Std.BaseMutex.lock = some (.take .alone) := rfl
  have run : ∃ later, loggedCalls (idle.withPartialApply (.ofDecls [twice.certified.declaration]))
      (fun _ _ _ _ _ => False) [twice.certified.declaration] ``twice [.tagged 1, .tagged 0] (.empty, [])
      (later, [⟨.take .alone, [.tagged 1, .tagged 0], .tagged 0⟩, ⟨.take .alone, [.tagged 1, .tagged 0], .tagged 0⟩])
      (.tagged 0) := by
    rw [← named]
    exact ⟨_, Source.closedCall_body
      (rt := loggedModel (idle.withPartialApply (.ofDecls [twice.certified.declaration])) fun _ _ _ _ _ => False)
      (s := (.empty, [])) (s₁ := (_, _)) (List.mem_singleton_self _) rfl rfl
      (.letStep (.fullApply (.cons (.fvar rfl) (.cons .erased .nil)) (idle_call take _ _ _ (.tagged 0)))
        (.letStep (.fullApply (.cons (.fvar rfl) (.cons .erased .nil)) (idle_call take _ _ _ (.tagged 0)))
          (.return rfl)))⟩
  exact taken_twice (.inl rfl) (by simp) (keeps run.choose_spec [] fun _ _ _ member => nomatch member)

/-- `again` returns at these primitives, and a run in which it gets the lock is against the protocol. -/
theorem again_breaks : ¬ KeepsLocks idle (.ofDecls [again.certified.declaration]) (fun _ _ _ _ _ => False)
    [again.certified.declaration] ``again := by
  intro keeps
  have named : again.certified.declaration.name = ``again := by decide +kernel
  have run : ∃ later, loggedCalls (idle.withPartialApply (.ofDecls [again.certified.declaration]))
      (fun _ _ _ _ _ => False) [again.certified.declaration] ``again [.tagged 1, .tagged 0] (.empty, [])
      (later, [⟨.attempt .alone, [.tagged 1, .tagged 0], .scalar (.uint8 1)⟩,
        ⟨.take .alone, [.tagged 1, .tagged 0], .tagged 0⟩]) (.tagged 0) := by
    rw [← named]
    exact ⟨_, Source.closedCall_body
      (rt := loggedModel (idle.withPartialApply (.ofDecls [again.certified.declaration])) fun _ _ _ _ _ => False)
      (s := (.empty, [])) (s₁ := (_, _)) (List.mem_singleton_self _) rfl rfl
      (.letStep (.fullApply (.cons (.fvar rfl) (.cons .erased .nil))
          (idle_call (act := .attempt .alone) rfl _ _ _ (.scalar (.uint8 1))))
        (.cases rfl rfl rfl
          (.letStep (.fullApply (.cons (.fvar rfl) (.cons .erased .nil))
              (idle_call (act := .take .alone) rfl _ _ _ (.tagged 0)))
            (.return rfl))))⟩
  exact taken_twice (.inr rfl) (by simp) (keeps run.choose_spec [] fun _ _ _ member => nomatch member)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms twice_breaks again_breaks

end CertiLeanTest.Certify.Locks
