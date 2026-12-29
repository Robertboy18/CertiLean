/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.EndToEnd.Claim.IntegerHeader
public import CertiLean.Contract.Rows.Inline.Step

/-!
# A numeric result from a direct call

The wrapper can project its parameters onto the operands of a header
operation. The result may itself be a wrapper whose payload determines it.
-/

@[expose] public section

namespace CertiLean.EmitC.Arithmetic

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline (Leaves)
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall

variable {A B : Type} {e : Codec A} {p : CheckedProgram}
  {fn : Clight.Function} {vs : List Value} {m body : Memory.State}
  {i : Closing.Input} {l : Layout} {fs : List Clight.Ident}

/-- All selected operands, including arbitrarily large signed or unsigned
values, have a simultaneous representation in the wrapper's frame. -/
noncomputable def arguments (p : CheckedProgram) (e : Codec A) (args : List A) (s : Slots args.length) :
    Inputs Unit (ClightCall p (chosenBase p MpzGhost.ofExtent)) :=
  s.inputs p _ (fun m vs => Args e MpzGhost.ofExtent m vs args) (by
    obtain ⟨m, vs, _, rep⟩ := covers e extent args Memory.empty
    exact ⟨m, vs, rep.length_eq.symm, rep⟩)

/-- Every admitted execution returns precisely the specified Lean value. -/
def Computes {X : Type} (i : Closing.Input) (input : Codec X) (args : List X)
    (s : Slots args.length) (e : Codec A)
    (view : B → A) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((arguments i.program input args s).atCalls (fun _ _ h => h))
    ((projected (output e MpzGhost.ofExtent) view inj).outputs i.program rt) (fun _ => result)

/-- The number returned by the called function survives the wrapper's
assignment and release of its frame. The call may retain an input. -/
def Outcome (p : CheckedProgram) (fn : Clight.Function) (vs : List Value)
    (m body : Memory.State) (e : Codec A) (a : A) : Prop :=
  DirectCall.Outcome p (.internal fn) vs m body (output e MpzGhost.ofExtent) a

/-- Compose the numerical call with the wrapper and lift the result through
the injective view. Positions absent from the call remain unconstrained. -/
theorem total {X : Type} {input : Codec X} {args : List X} {s : Slots args.length}
    (ok : Checked i l s (.internal fn) fs) (view : B → A) (inj : Function.Injective view)
    (result : B)
    (cast : ∀ {m v a}, input.read MpzGhost.ofExtent m v = some a →
      CastedValue (clightModel i.program (chosenBase i.program MpzGhost.ofExtent)) object v)
    (run : ∀ m vs body, Args input MpzGhost.ofExtent m vs args → m.PreservesExistingBlocks body →
      Outcome i.program fn vs m body e (view result)) :
    Computes i input args s e view inj result := by
  refine DirectCall.total ok.member ok.closed (arguments i.program input args s)
    (fun _ _ h => h) (projected (output e MpzGhost.ofExtent) view inj) result ?_
  rintro c ⟨vs, select, reads⟩
  have casts : ∀ v ∈ vs,
      CastedValue (clightModel i.program (chosenBase i.program MpzGhost.ofExtent)) object v := by
    clear select run ok s
    induction reads with
    | nil => simp
    | cons head _ ih =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact cast head.value
      · exact ih _ h
  exact ok.returns (projected (output e MpzGhost.ofExtent) view inj) result select casts (fun body => run _ _ body reads)

/-- The fresh natural number returned by the header remains readable. -/
theorem builtNat {n : Nat} (enter : m.PreservesExistingBlocks body)
    (run : NatArithBig.CallReturnsNat p (chosenBase p MpzGhost.ofExtent)
      MpzGhost.ofExtent fn vs body n) :
    Outcome p fn vs m body nat n := by
  obtain ⟨v, exit, kept, result, steps⟩ := run.returned
  exact ⟨exit, v, kept.outside _, NatArithBig.castedValue_of_natOf
    Program.GeneratedMainInlineHeader.identifiers result.1,
    fun _ h => (result.leaves extent.framed enter h).1, steps⟩

/-- Signed payloads also survive the end of the wrapper's frame. -/
theorem builtInt {n : Int} (enter : m.PreservesExistingBlocks body)
    (run : IntArithBig.CallReturnsInt p (chosenBase p MpzGhost.ofExtent)
      MpzGhost.ofExtent fn vs body n) :
    Outcome p fn vs m body int n := by
  obtain ⟨v, exit, kept, result, steps⟩ := run.returned
  exact ⟨exit, v, kept.outside _, Contract.NatComparison.cast_of_read (c := .intEq) result.1,
    fun _ h => (result.leaves extent.framed enter h).1, steps⟩

/-- A zero divisor can cause any remainder function to retain the numerator.
Its count can change, while its payload still denotes the same number. -/
theorem remainder {S K : Type} (family : Contract.Family S K)
    {x y : Value} {a b result zero : A} (enter : m.PreservesExistingBlocks body)
    (left : Reads e MpzGhost.ofExtent m x a) (right : Reads e MpzGhost.ofExtent m y b)
    (tag : e.read MpzGhost.ofExtent m (.long (taggedWord 0)) = some zero)
    (byZero : b = zero → result = a)
    (fresh : Contract.Effect.remainder x y = .built →
      Outcome p fn [x, y] m body e result)
    (keep : ∀ ⦃block : Block⦄ ⦃n : A⦄ (memory : Memory.State), memory.validBlock block →
      (∀ later, memory.PreservesExistingBlocks later →
        family.Admits MpzGhost.ofExtent later ∧
        e.read MpzGhost.ofExtent later (.pointer block .zero) = some n ∧
        Contract.CountReady later (.pointer block .zero)) →
      NatRemainder.CallRetainsNat p (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent fn
        [.pointer block .zero, .long (taggedWord 0)] memory (.pointer block .zero)) :
    Outcome p fn [x, y] m body e result := by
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
      obtain ⟨middle, counted, exit, kept, retained, agrees, frontier, steps⟩ :=
        keep (n := a) body (enter.validBlock valid) fun later h =>
          let old := left.preserved extent.framed (enter.trans h)
          ⟨family.admits_of_satisfiable (extent.ready later),
            old.value, (old.live block .zero rfl).2.2⟩
      refine ⟨exit, .pointer block .zero, ?_, fun _ => rfl, ?_, steps⟩
      · obtain ⟨_, same, inc⟩ := retained.2.1
        cases same
        have outside := (kept.outside m.validBlock).incrementMemory (.inr valid) inc
        exact ⟨by rw [frontier]; exact outside.frontierMonotone, fun b h unowned =>
          (outside.agrees b h unowned).trans (agrees b h)⟩
      · intro final leaves
        rw [eq]
        refine (e.localRead ?_).trans (left.preserved extent.framed (enter.trans kept)).value
        rintro _ _ h
        cases h
        exact (extent.framed.agrees (leaves.agrees block (.inl valid))).trans
          ((extent.framed.agrees (agrees block (enter.validBlock valid))).trans
            (retained.2.2 block))
    · exact absurd rfl h
  · exact absurd rfl h

/-- The header may receive its operands from parameters, literals or
constructor fields. It suffices that both numbers remain readable after
preparing the call. A zero divisor can cause the numerator to be retained. -/
theorem naturalOutcome {k : NatArithClight.Kind} {a b : Nat}
    (slice : NatArithRun.Slice p k) (safe : (NatArithRun.kindOp k).Guard a b)
    (args : Args nat MpzGhost.ofExtent m vs [a, b]) (enter : m.PreservesExistingBlocks body) :
    Outcome p (NatArithRun.lp64Function k) vs m body nat ((NatArithRun.kindOp k).apply a b) := by
  obtain ⟨x, y, rfl, left, right⟩ := args.pair
  have reads : ∀ later, body.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits MpzGhost.ofExtent later ∧
      MpzGhost.ofExtent.natOf later x = some a ∧ MpzGhost.ofExtent.natOf later y = some b :=
    fun later h => ⟨Contract.NatArith.family.admits_of_satisfiable (extent.ready later),
      (left.preserved extent.framed (enter.trans h)).value,
      (right.preserved extent.framed (enter.trans h)).value⟩
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p MpzGhost.ofExtent) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have layer := Code.registry p MpzGhost.ofExtent
  have arithmetic := NatArith.contracts p MpzGhost.ofExtent
  by_cases mod : k = .mod
  · subst k
    exact remainder Contract.NatArith.family enter left right
      (MpzGhost.natOf_taggedWord MpzGhost.ofExtent m (n := 0) (by decide))
      (fun zero => show a % b = a by rw [zero, Nat.mod_zero])
      (fun h => builtNat enter (slice.modReturns scalar layer arithmetic extent.framed body h reads))
      (slice.retainsApply scalar arithmetic)
  exact builtNat enter (slice.returnsApply scalar layer arithmetic extent.framed mod body safe reads)

/-- Natural arithmetic under the runtime guard. Right shifts allow every
exponent below the counter bound and also every zero shift result. -/
theorem guarded {s : Slots 2} (k : NatArithClight.Kind)
    (ok : Checked i l s (.internal (NatArithRun.lp64Function k)) fs)
    (slice : NatArithRun.Slice i.program k)
    (a b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply a b)
    (safe : (NatArithRun.kindOp k).Guard a b) :
    Computes i nat [a, b] s nat view inj result := by
  refine total ok view inj result
    (fun read => NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers
      read) ?_
  intro m vs body args enter
  rw [eqn]
  exact naturalOutcome slice safe args enter

/-- An operation marked unrestricted satisfies the runtime guard for
every pair of represented operands. This excludes guarded right shifts. -/
theorem guard_of_unrestricted {k : NatArithClight.Kind} (u : NatArith.unrestricted k = true)
    (x y : Nat) : (NatArithRun.kindOp k).Guard x y := by
  cases k <;> first | exact True.intro | contradiction

/-- Division and remainder include zero divisors. Only right shifts need
a bound, so the other operations are available unconditionally. -/
theorem natural {s : Slots 2} (k : NatArithClight.Kind)
    (ok : Checked i l s (.internal (NatArithRun.lp64Function k)) fs)
    (slice : NatArithRun.Slice i.program k) (unrestricted : NatArith.unrestricted k = true)
    (a b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply a b) :
    Computes i nat [a, b] s nat view inj result :=
  guarded k ok slice a b view inj result eqn (guard_of_unrestricted unrestricted a b)

/-- An evaluating division has exactly two operands. This recovers the
numerator also in the case where it is returned unchanged. -/
private theorem divisionPair (op : IntArithClight.Division) {args : List Int} {result : Int}
    (eqn : (IntArithRun.intOp (.division op)).eval args = some result) :
    ∃ a b, args = [a, b] ∧ op.contract.apply a b = result := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> cases op <;>
    first | exact ⟨_, _, rfl, Option.some.inj eqn⟩ | cases eqn

/-- An arithmetic header reads its operands in memory. They can come from
parameters, a stored constant, or the result of an earlier computation. -/
theorem signedOutcome (k : IntArithClight.Kind) {args : List Int} {answer : Int}
    (slice : IntArithRun.SliceCore p k)
    (eqn : (IntArithRun.intOp k).eval args = some answer)
    (reads : Args int MpzGhost.ofExtent m vs args) (enter : m.PreservesExistingBlocks body) :
    Outcome p (IntArithRun.lp64Function k) vs m body int answer := by
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p MpzGhost.ofExtent) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have layer := Code.registry p MpzGhost.ofExtent
  have arithmetic := IntArith.contracts p MpzGhost.ofExtent
  by_cases builds : k.builds = true
  · have targets : IntArithRun.Slice p k := ⟨slice, builds⟩
    exact builtInt enter (targets.returnsEval scalar layer arithmetic extent.framed body eqn
      fun later h => ⟨Contract.IntArith.family.admits_of_satisfiable (extent.ready later),
        reads.values extent.framed (enter.trans h)⟩)
  rcases k with _ | _ | op
  · exact absurd rfl builds
  · exact absurd rfl builds
  obtain ⟨a, b, rfl, resultEq⟩ := divisionPair op eqn
  obtain ⟨x, y, rfl, left, right⟩ := reads.pair
  have targets := slice.divisionTargets layer
  have names := IntArithRun.divisionNames_nodup op
  have retains : op.quotient = false := by cases op <;> first | rfl | contradiction
  rw [← resultEq]
  refine remainder Contract.IntArith.family enter left right (zero := 0) ?_ ?_ ?_
    (IntRemainder.intRemainder_retainsApply op retains names targets.isScalarTarget
      targets.bigTarget scalar arithmetic)
  · exact Contract.IntArith.intOf_tagged MpzGhost.ofExtent m (i := 0) (by decide)
  · rintro rfl
    cases op <;> first | contradiction | exact Int.tmod_zero _ | exact Int.emod_zero _
  · intro built
    have effect : op.contract.effect x y = .built := by cases op <;> first | rfl | exact built
    exact builtInt enter (targets.callReturn names scalar arithmetic extent.framed effect body
      fun later h => ⟨Contract.IntArith.family.admits_of_satisfiable (extent.ready later),
        (left.preserved extent.framed (enter.trans h)).value,
        (right.preserved extent.framed (enter.trans h)).value⟩)

/-- Signed negation and binary arithmetic, including both conventions for
division and their remainders, applied at the checked parameter positions. -/
theorem signed (k : IntArithClight.Kind) (args : List Int) {s : Slots args.length}
    (ok : Checked i l s (.internal (IntArithRun.lp64Function k)) fs)
    (slice : IntArithRun.SliceCore i.program k)
    (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : (IntArithRun.intOp k).eval args = some (view result)) :
    Computes i int args s int view inj result := by
  refine total ok view inj result
    (fun read => Contract.NatComparison.cast_of_read (c := .intEq) read) ?_
  exact fun _ _ _ reads enter => signedOutcome k slice eqn reads enter

end CertiLean.EmitC.Arithmetic
