/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.NatArith
public import CertiLean.Contract.Rows.Inline.IntArith
public import CertiLean.Source.Claim.ClosedCall
public import CertiLean.Source.Claim.Represent

/-!
# Calls with tagged and heap-allocated numbers

A single input relation covers calls of any arity, including aliasing arguments.
For every list of Lean values we construct a call, allocating one new block per
large number. A shared return rule handles the case in which a remainder
increments its numerator's count and returns the old object.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Numbers

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim CertiLean.Tactic.Header.NatRemainder

/-- The condition for a heap number to be usable in a retaining call.
A tagged word needs no count. -/
def Live (m : Memory.State) (x : Value) : Prop :=
  ∀ block offset, x = .pointer block offset →
    offset = .zero ∧ m.validBlock block ∧ Contract.CountReady m x

/-- A common reading for an entire call. Memory extensions respect old
objects, and the runtime can allocate a new big number at every frontier. -/
structure Reader (g : MpzGhost) : Prop where
  framed : g.Framed
  ready : ∀ m, Contract.Satisfiable g m

/-- The extent interpretation supplies both properties. -/
theorem extent : Reader MpzGhost.ofExtent :=
  ⟨MpzGhost.ofExtent_framed, Contract.ofExtent_satisfiable⟩

variable {A B C : Type} {g : MpzGhost} {p : CheckedProgram} {rt : Interface}
  {fn : Clight.Function} {m t : Memory.State} {x : Value}

/-- Large and small numbers both occupy a live value. -/
theorem live_build {n : Int} {small large : Prop} {payload : Nat}
    (h : (small ∧ x = .long (taggedWord payload) ∧ t = m) ∨
      (large ∧ Contract.Allocates g m n x t)) :
    m.PreservesExistingBlocks t ∧ Live t x := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, alloc, _, _, count, writable⟩
  · exact ⟨.refl _, by rintro _ _ ⟨⟩⟩
  · refine ⟨alloc.preservesExistingBlocks, ?_⟩
    rintro _ _ eq
    cases eq
    exact ⟨rfl, alloc.freshBlockValid, _, 1, rfl, count, fun _ => writable⟩

/-- A numerical representation reads its own payload and can extend any
satisfiable memory by one value. -/
structure Codec (A : Type) where
  read : MpzGhost → Memory.State → Value → Option A
  localRead : ∀ {g m t x}, (∀ b off, x = .pointer b off → g.mpzOf t b = g.mpzOf m b) →
    read g t x = read g m x
  build : ∀ {g m}, Contract.Satisfiable g m → ∀ a, ∃ t x,
    m.PreservesExistingBlocks t ∧ Live t x ∧ read g t x = some a

/-- Unsigned words below 2^63 and MPZ objects above the tag limit. -/
def nat : Codec Nat where
  read := MpzGhost.natOf
  localRead := by
    intro g m t x h
    cases x <;> try rfl
    case pointer b off => simp only [MpzGhost.natOf, h b off rfl]
  build := by
    intro g m ready n
    obtain ⟨x, t, build⟩ := Contract.NatArith.builds_exists ready.allocates n
    obtain ⟨kept, live⟩ := live_build (n := n) build
    exact ⟨t, x, kept, live, build.natOf⟩

/-- Signed scalar payloads and MPZ objects outside the signed 32-bit range. -/
def int : Codec Int where
  read := MpzGhost.intOf
  localRead := by
    intro g m t x h
    cases x <;> try rfl
    case pointer b off => simp only [MpzGhost.intOf, h b off rfl]
  build := by
    intro g m ready i
    obtain ⟨x, t, build⟩ := Contract.IntArith.builds_exists ready.allocates i
    obtain ⟨kept, live⟩ := live_build (n := i) build
    exact ⟨t, x, kept, live, build.intOf⟩

variable {e : Codec A} {a : A}

/-- A live input representing a specified number in the memory of a call. -/
structure Reads (e : Codec A) (g : MpzGhost) (m : Memory.State) (x : Value) (a : A) : Prop where
  value : e.read g m x = some a
  live : Live m x

/-- Extending memory preserves the value and the count needed by remainder. -/
theorem Reads.preserved (h : Reads e g m x a) (framed : g.Framed)
    (kept : m.PreservesExistingBlocks t) : Reads e g t x a := by
  refine ⟨(e.localRead (fun b off eq => framed.agrees
    (kept.agrees _ (h.live b off eq).2.1))).trans h.value, ?_⟩
  rintro b off rfl
  obtain ⟨rfl, valid, count⟩ := h.live b off rfl
  exact ⟨rfl, kept.validBlock valid, countReady_of_preserved valid kept count⟩

/-- Represent all arguments together. This also permits a caller to supply
the same block at more than one argument position. -/
def Args (e : Codec A) (g : MpzGhost) (m : Memory.State) (xs : List Value) (as : List A) : Prop :=
  List.Forall₂ (Reads e g m) xs as

/-- Existence needs no bound on the number of arguments or their magnitudes. -/
theorem covers (e : Codec A) (reader : Reader g) (as : List A) :
    ∀ m : Memory.State, ∃ t xs, m.PreservesExistingBlocks t ∧ Args e g t xs as := by
  induction as with
  | nil => exact fun m => ⟨m, [], .refl _, .nil⟩
  | cons a as ih =>
    intro m
    obtain ⟨u, x, first, live, value⟩ := e.build (reader.ready m) a
    obtain ⟨t, xs, last, tail⟩ := ih u
    have read : Reads e g u x a := ⟨value, live⟩
    exact ⟨t, x :: xs, first.trans last, .cons (read.preserved reader.framed last) tail⟩

/-- Every input number remains readable through a call's local allocations. -/
theorem Args.values {xs : List Value} {as : List A} (h : Args e g m xs as)
    (framed : g.Framed) (keep : m.PreservesExistingBlocks t) :
    xs.map (e.read g t) = as.map some := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, (a.preserved framed keep).value, ih]

/-- A binary call exposes two live arguments in source order. -/
theorem Args.pair {xs : List Value} {b : A} (h : Args e g m xs [a, b]) :
    ∃ x y, xs = [x, y] ∧ Reads e g m x a ∧ Reads e g m y b := by
  cases h with
  | cons first more =>
    cases more with
    | cons second last =>
      cases last
      exact ⟨_, _, rfl, first, second⟩

/-- Every caller whose list of arguments reads back to the specified values. -/
def inputs (p : CheckedProgram) (rt : Interface) (e : Codec A) (reader : Reader g)
    (args : B → List A) : Inputs B (ClightCall p rt) where
  Rep b c := Args e g c.memory c.arguments (args b)
  covers b := by
    obtain ⟨m, xs, _, hs⟩ := covers e reader (args b) Memory.empty
    exact ⟨{ arguments := xs, memory := m, continuation := .stop }, hs⟩

/-- Result numbers are read in the final memory. A large result can occupy a
new block or have been retained from the arguments. -/
def output (e : Codec A) (g : MpzGhost) : MemRep A where
  holds m n v := e.read g m v = some n
  functional _ _ _ _ h h' := Option.some.inj (h.symm.trans h')

/-- A terminating execution whose final value represents the specified answer. -/
def Returns (p : CheckedProgram) (rt : Interface) (fn : Clight.Function)
    (xs : List Value) (m : Memory.State) (out : MemRep C) (result : C) : Prop :=
  ∃ v final traces, out.holds final result v ∧
    ClightSemantics.Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.calling (.internal fn) xs .stop m) traces (.returning v .stop final)

/-- Turn the return to an arbitrary caller frame into a return to `stop`. -/
theorem Returns.of_call {xs : List Value} {out : MemRep C} {result : C} {v : Value}
    (rep : out.holds t result v)
    (steps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (locals : ClightSemantics.LocalEnvironment (clightModel p rt))
      (temps : ClightSemantics.TempEnvironment (clightModel p rt))
      (k : ClightSemantics.Continuation (clightModel p rt)),
      ∃ traces, ClightSemantics.Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) xs (.call (some target) caller locals temps k) m)
        traces (.executing caller .skip k locals (temps.set target v) t)) :
    Returns p rt fn xs m out result := by
  obtain ⟨_, back⟩ := steps fn .one (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop
  obtain ⟨traces, returned⟩ := back.returning_of_callReturn
  exact ⟨v, t, traces, rep, returned⟩

/-- On division by zero the C remainder may retain the numerator. This
single rule handles the natural, truncating and Euclidean remainders.
The increment changes the count but leaves the numerical payload intact. -/
theorem remainder {S K : Type} (family : Contract.Family S K) (reader : Reader g)
    {y : Value} {b result zero : A} (left : Reads e g m x a) (right : Reads e g m y b)
    (tag : e.read g m (.long (taggedWord 0)) = some zero)
    (byZero : b = zero → result = a)
    (fresh : Contract.Effect.remainder x y = .built →
      Returns p rt fn [x, y] m (output e g) result)
    (keep : ∀ ⦃block : Block⦄ ⦃n : A⦄ (memory : Memory.State), memory.validBlock block →
      (∀ later, memory.PreservesExistingBlocks later →
        family.Admits g later ∧ e.read g later (.pointer block .zero) = some n ∧
        Contract.CountReady later (.pointer block .zero)) →
      CallRetainsNat p rt g fn [.pointer block .zero, .long (taggedWord 0)]
        memory (.pointer block .zero)) :
    Returns p rt fn [x, y] m (output e g) result := by
  by_cases h : Contract.Effect.remainder x y = .built
  · exact fresh h
  unfold Contract.Effect.remainder at h
  split at h
  · rename_i block off word
    split at h
    · rename_i isZero
      subst word
      obtain ⟨rfl, valid, _⟩ := left.live block off rfl
      have eq := byZero (Option.some.inj (right.value.symm.trans tag))
      obtain ⟨body, call, final, kept, inc, agrees, _, steps⟩ := keep (n := a) m valid
        fun later h =>
          let old := left.preserved reader.framed h
          ⟨family.admits_of_satisfiable (reader.ready later),
            old.value, (old.live block .zero rfl).2.2⟩
      refine Returns.of_call (t := final) (v := .pointer block .zero) ?_ steps
      change e.read g final _ = some result
      rw [eq]
      refine (e.localRead ?_).trans (left.preserved reader.framed kept).value
      rintro _ _ h
      cases h
      exact (reader.framed.agrees (agrees block valid)).trans (inc.2.2 block)
    · exact absurd rfl h
  · exact absurd rfl h

/-- At a closed set of calls and functional runtime, the constructed result
is the outcome of every execution from any admitted caller. -/
theorem totalCalls {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel p rt)
      (Laws.Clight1FunctionEntry p rt) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel p rt) E)
    (member : S fn) (input : Inputs B (ClightCall p rt))
    (stop : ∀ b call, input.Rep b call → input.Rep b { call with continuation := .stop })
    (out : MemRep C) (f : B → C)
    (run : ∀ b call, input.Rep b call → Returns p rt fn call.arguments call.memory out (f b)) :
    TotalCorrect (clightMemorySystem p rt fn) (input.atCalls stop) (out.outputs p rt) f := by
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed functional
      member hx.2) ?_
  rintro b call ⟨rep, hk⟩
  obtain ⟨v, final, _, val, returned⟩ := run b call rep
  exact ⟨(v, final), clightMemorySystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned, val⟩

/-- Specialize the call rule to the numerical argument relation. Both
tagged words and big integers are represented independently of the caller frame. -/
theorem total {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel p rt)
      (Laws.Clight1FunctionEntry p rt) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel p rt) E)
    (member : S fn) (reader : Reader g) (e : Codec A) (args : B → List A)
    (out : MemRep C) (f : B → C)
    (run : ∀ b xs m, Args e g m xs (args b) → Returns p rt fn xs m out (f b)) :
    TotalCorrect (clightMemorySystem p rt fn)
      ((inputs p rt e reader args).atCalls fun _ _ h => h) (out.outputs p rt) f :=
  totalCalls closed functional member (inputs p rt e reader args) (fun _ _ h => h) out f
    (fun b call => run b call.arguments call.memory)

end CertiLean.Tactic.Header.Inline.Numbers
