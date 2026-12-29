/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Forwarder
public import CertiLean.Simulation.Concrete.Layers.ClosurePrefix
import CertiLean.Simulation.Concrete.Data.ColdRelease

/-!
# Applying a proper prefix to a decoded closure

The exclusive branch of `fix_args` transfers the saved words to a fresh
closure, frees the original and installs the new arguments. Decoding uses
both source representations after the old closure has been freed. This
condition matters when a representation reads through a pointer.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial
open CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open ClosureApplicationRuntimeLayer ClosureApplicationHeaderClight
local notation "ctx" => LP64ClightContext.context

universe u v w z

variable {p : CheckedProgram} {name : Clight.Ident} {df : Clight.Fundef}
  {arity : Nat} {m : Memory.State} {closure : Value} {saved args : List Value}

private theorem sameHalfword {x y : Nat} (small : x ≤ RuntimeHeaderClight.closureMaxArgs)
    (small' : y ≤ RuntimeHeaderClight.closureMaxArgs)
    (same : halfwordValue x = halfwordValue y) : x = y := by
  have eq := congrArg UInt32.toNat (Value.int.inj same)
  simp at eq
  unfold RuntimeHeaderClight.closureMaxArgs at small small'
  omega

/-- A direct prefix step is functional. In particular a different
decomposition of the supplied words cannot change the saved fields
or the size of the new closure. -/
theorem prefixCall_unique {base : Interface} {external : Clight.ExternalFunction}
    {tr tr' : base.Trace} {v v' : Value} {done done' : Memory.State}
    (first : PrefixCall base external args m tr v done)
    (second : PrefixCall base external args m tr' v' done') :
    tr = tr' ∧ v = v' ∧ done = done' := by
  obtain ⟨_, c, xs, _, rfl, _, fixed, rfl⟩ := first
  obtain ⟨_, _, _, _, same, _, fixed', rfl⟩ := second
  cases same
  obtain ⟨old, f, n, saved, _, _, _, rfl, a, _, _, alloc, copy, drop, finish, rfl⟩ := fixed
  obtain ⟨_, g, k, vs, _, _, _, same, b, _, _, alloc', copy', drop', finish', rfl⟩ := fixed'
  cases same
  have code := Option.some.inj (a.code.symm.trans b.code)
  have total := sameHalfword a.direct b.direct (Option.some.inj (a.total.symm.trans b.total))
  have length := sameHalfword (Nat.le_of_lt (Nat.lt_of_lt_of_le a.remaining a.direct))
    (Nat.le_of_lt (Nat.lt_of_lt_of_le b.remaining b.direct))
    (Option.some.inj (a.captured.symm.trans b.captured))
  have loaded := a.values
  rw [length] at loaded
  have savedEq := Option.some.inj (loaded.symm.trans b.values)
  cases savedEq
  cases total
  cases code
  cases Option.some.inj (alloc.symm.trans alloc')
  cases Option.some.inj (copy.symm.trans copy')
  cases Option.some.inj (drop.symm.trans drop')
  exact ⟨rfl, rfl, Option.some.inj (finish.symm.trans finish')⟩

/-- Extend the captures of an exclusive closure. The new closure has
the same code address and count one. All other existing blocks are
preserved, as witnessed by first releasing the old closure. -/
theorem Captured.fixArgs (read : Captured p name df arity saved m closure)
    (valid : ∀ v ∈ saved ++ args, Word v) (positive : 0 < args.length)
    (short : saved.length + args.length < arity)
    (direct : arity ≤ RuntimeHeaderClight.closureMaxArgs) :
    ∃ freed done, ApplyOneExclusiveRelease closure m freed ∧ freed.PreservesExistingBlocks done ∧
      FixArgs m closure args (.pointer m.nextBlock Offset.zero) done ∧
      Captured p name df arity (saved ++ args) done (.pointer m.nextBlock Offset.zero) := by
  obtain ⟨old, code, rfl, resolved, found, obj⟩ := read
  have limit : saved.length ≤ RuntimeHeaderClight.closureMaxArgs := by omega
  have free := Memory.State.mallocFree_eq_clearRange obj.sizeWordRead
    (by simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]; omega)
    (by
      unfold RuntimeHeaderClight.closureMaxArgs at limit
      simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]
      omega) obj.freeable
  obtain ⟨filled, init⟩ := ClosureInitialization.exists_of_length_le m (.pointer code Offset.zero)
    arity (saved ++ args).length (saved ++ args) (Nat.le_refl _)
  have obj' := init.closureObject fun v member => (valid v member).load
  obtain ⟨allocated, alloc, stores⟩ := init
  have fresh : m.nextBlock ≠ old := by
    rintro rfl
    exact Nat.lt_irrefl _ obj.valid
  have kept := closureSetMemory_preservesExistingBlocks stores
    (closureAllocationMemory_preservesExistingBlocks alloc) (Nat.lt_irrefl _)
  obtain ⟨done, finish, stable⟩ := kept.mallocFreeExisting obj.valid free
  obtain ⟨copied, copy, extra⟩ := closureSetMemory_append stores
  obtain ⟨released, drop, final⟩ := closureSetMemory_mallocFree fresh extra finish
  refine ⟨_, done, ⟨old, rfl, free⟩, stable, ?_, _, code, rfl, resolved, found,
    obj'.ofAgreesAt (Memory.State.mallocFree_agreesAt_of_ne fresh finish) ?_⟩
  · have header : ExclusivePrefix m old (.pointer code Offset.zero) arity saved :=
      ⟨by omega, direct, obj.countRead, obj.tagRead, obj.arityRead, obj.fixedCountRead,
        obj.functionRead, obj.argumentLoads⟩
    rw [List.length_append] at alloc
    exact ⟨old, _, _, _, _, _, _, rfl, header, positive, short, alloc, copy, drop,
      by simpa only [Nat.zero_add] using final, rfl⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_mallocFree finish]
    exact obj'.valid

variable {A : Sort u} {D : A → Sort v} {flags extra : List Bool}

/-- Concatenate two encodings in the order expected by the entry.
The fixed length of the first vector determines the split uniquely. -/
def Encoding.pair (env : Encoding A (flags.count false))
    (arg : ∀ a, Encoding (D a) (extra.count false)) :
    Encoding (PSigma D) ((flags ++ extra).count false) where
  reads m values z :=
    ∃ vs ws, values = vs ++ ws ∧ env.reads m vs z.fst ∧ (arg z.fst).reads m ws z.snd
  count := by
    rintro _ _ _ ⟨_, _, rfl, left, right⟩
    rw [List.count_append, List.length_append, env.count left, (arg _).count right]
  valid := by
    rintro _ _ _ ⟨_, _, rfl, left, right⟩ v member
    exact (List.mem_append.mp member).elim (env.valid left v) ((arg _).valid right v)
  stable := by
    rintro _ _ _ _ ⟨vs, ws, rfl, left, right⟩ kept
    exact ⟨vs, ws, rfl, env.stable left kept, (arg _).stable right kept⟩
  unique := by
    rintro _ _ ⟨a, d⟩ ⟨b, e⟩ ⟨_, _, rfl, left, right⟩ ⟨_, _, eq, left', right'⟩
    have length := (env.count left).symm.trans (env.count left')
    have first := List.append_inj_left eq length
    have second := List.append_inj_right eq length
    cases first
    cases second
    have eq : a = b := env.unique left left'
    cases eq
    have eq : d = e := (arg a).unique right right'
    cases eq
    rfl

/-- A representation obtained before a fresh closure was allocated
survives its release, even when it reads several older blocks. -/
theorem Encoding.afterFreshRelease {n : Nat} {env : Encoding A n} {a : A}
    {earlier freed : Memory.State} {old : Block}
    (encoded : env.reads earlier saved a) (kept : earlier.PreservesExistingBlocks m)
    (fresh : ¬ earlier.validBlock old)
    (release : ApplyOneExclusiveRelease (.pointer old Offset.zero) m freed) :
    env.reads freed saved a := by
  obtain ⟨_, eq, free⟩ := release
  cases eq
  apply env.stable encoded
  constructor
  · rw [Memory.State.nextBlock_mallocFree free]
    exact kept.frontierMonotone
  · intro block valid
    have different : block ≠ old := by
      rintro rfl
      contradiction
    exact (kept.agrees block valid).trans (Memory.State.mallocFree_agreesAt_of_ne different free)

private theorem appendExpanded (flags : List Bool) (vs : List Value)
    (count : flags.count false = vs.length) (valid : ∀ v ∈ vs, Word v) :
    (expand flags vs).length = flags.length ∧ (∀ v ∈ expand flags vs, Word v) ∧
      ∀ extra ws, expand (flags ++ extra) (vs ++ ws) =
        expand flags vs ++ expand extra ws := by
  induction flags generalizing vs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count.symm
    simp [expand]
  | cons flag flags ih =>
    cases flag with
    | true =>
      obtain ⟨length, words, append⟩ := ih vs (by simpa using count) valid
      simp only [expand, List.length_cons, length, List.cons_append, append, true_and]
      refine ⟨?_, fun _ _ => trivial⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · exact True.intro
      · exact words _ rest
    | false =>
      cases vs with
      | nil => simp at count
      | cons v vs =>
        obtain ⟨length, words, append⟩ := ih vs (by simpa using count)
          (fun x hx => valid x (List.mem_cons_of_mem v hx))
        simp only [List.cons_append, expand, List.length_cons, length, append, true_and]
        refine ⟨?_, fun _ _ => trivial⟩
        intro x member
        rcases List.mem_cons.mp member with rfl | rest
        · exact valid _ List.mem_cons_self
        · exact words _ rest

/-- A proper prefix yields another decoded closure, suitable for
`Decodes.invoke` or a further prefix. The two live argument vectors
must still decode after release of the consumed closure. Erased slots
occupy space in both vectors and count towards the direct arity. -/
theorem Decodes.fixArgs {env : Encoding A (flags.count false)}
    {arg : ∀ a, Encoding (D a) (extra.count false)} {R : ∀ a, D a → Sort w}
    {target : ∀ a d, R a d} {a : A} {d : D a} {f : ∀ d, R a d}
    {applied : FixedArity} (base : Interface)
    (read : Decodes (B := fun a => ∀ d, R a d) p name df arity flags env target a m closure f)
    (input : (arg a).reads m args d) (length : extra.length = applied.value)
    (short : flags.length + applied.value < arity)
    (direct : arity ≤ RuntimeHeaderClight.closureMaxArgs)
    (survive : ∀ vs freed, Captured p name df arity (expand flags vs) m closure →
      env.reads m vs a → ApplyOneExclusiveRelease closure m freed →
      env.reads freed vs a ∧ (arg a).reads freed args d) :
    ∃ done, PrefixCall base (applyExternal ctx applied) (closure :: expand extra args) m
        base.emptyTrace (.pointer m.nextBlock Offset.zero) done ∧
      Decodes (B := fun z : PSigma D => R z.fst z.snd) p name df arity (flags ++ extra)
        (env.pair arg) (fun z => target z.fst z.snd) ⟨a, d⟩ done
        (.pointer m.nextBlock Offset.zero) (f d) := by
  obtain ⟨vs, captured, encoded, rfl⟩ := read
  obtain ⟨stored, left, append⟩ := appendExpanded flags vs (env.count encoded) (env.valid encoded)
  obtain ⟨supplied, right, _⟩ :=
    appendExpanded extra args ((arg a).count input) ((arg a).valid input)
  have size := supplied.trans length
  obtain ⟨freed, done, released, kept, fixed, result⟩ :=
    captured.fixArgs (args := expand extra args)
      (fun v h => (List.mem_append.mp h).elim (left v) (right v))
      (size.symm ▸ applied.positive) (by rwa [stored, size]) direct
  obtain ⟨old, new⟩ := survive vs freed captured encoded released
  refine ⟨done, ⟨applied, _, _, rfl, rfl, size, fixed, rfl⟩, vs ++ args, ?_,
    ⟨vs, args, rfl, env.stable old kept, (arg a).stable new kept⟩, rfl⟩
  rwa [append]

/-- Apply a proper prefix to every return of the certified producer.
Every such step yields a closure decoding to exactly the source application. Its
next entry, including the resulting vector of arguments, is described
by `Decodes.saturate` and `Decodes.invoke`. -/
theorem Computes.fixArgs {C : Sort z} {R : ∀ a, D a → Sort w}
    {target : ∀ a d, R a d} {a : A} {view : C → ∀ d, R a d} {result : C}
    {i : Closing.Input} {entry : Lean.Name} {slots : Slots (flags.count false)}
    (correct : Computes (B := fun a => ∀ d, R a d)
      i entry name df arity flags slots target a view result)
    (env : Encoding A (flags.count false)) (represented : ∃ m vs, env.reads m vs a)
    (arg : ∀ a, Encoding (D a) (extra.count false)) (base : Interface) {applied : FixedArity}
    (length : extra.length = applied.value) (short : flags.length + applied.value < arity)
    (direct : arity ≤ RuntimeHeaderClight.closureMaxArgs) :
    let input := (env.inputs slots i.program a represented).atCalls (fun _ _ h => h)
    let sys := clightMemorySystem i.program (dispatcher i.program) i.function
    ∀ call, input.Rep () call → ∀ y, sys.Run call y →
      ∀ d args, (arg a).reads y.2 args d →
        (∀ vs freed, Captured i.program name df arity (expand flags vs) y.2 y.1 →
          env.reads y.2 vs a → ApplyOneExclusiveRelease y.1 y.2 freed →
          env.reads freed vs a ∧ (arg a).reads freed args d) →
        let apply := PrefixCall base (applyExternal ctx applied) (y.1 :: expand extra args) y.2
        (∃ done, apply base.emptyTrace (.pointer y.2.nextBlock Offset.zero) done) ∧
          ∀ tr v done, apply tr v done →
            ∀ b, Decodes (B := fun z : PSigma D => R z.fst z.snd) i.program name df arity
              (flags ++ extra) (env.pair arg) (fun z => target z.fst z.snd) ⟨a, d⟩ done v b ↔
              b = view result d := by
  intro input sys call rep y run d args words survive
  have read := ((correct.2.2.2 env represented).2 call rep y run result).mpr rfl
  obtain ⟨done, fixed, decoded⟩ := read.fixArgs (arg := arg) base words length short direct survive
  refine ⟨⟨done, fixed⟩, ?_⟩
  intro tr v other call b
  obtain ⟨rfl, rfl, rfl⟩ := prefixCall_unique fixed call
  exact ⟨fun alt => eq_of_heq (alt.unique decoded).2, fun eq => eq.symm ▸ decoded⟩

open ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)

/-- A lifted function forwards a saturated application to the application
primitive of its stored function. The primitive sees the stored words
(including any previous prefix) followed by the final arguments. The
caller supplies its contract across the local frame of the forwarding
entry. No contract for the forwarding entry itself is needed. -/
theorem Forwarder.Forwards.invoke {i : Closing.Input} {fn : Clight.Function}
    {n applied : FixedArity} {env : Encoding A (flags.count false)}
    {B : A → Sort v} {target : ∀ a, B a} {a : A} {x : B a}
    (forwards : Forwarder.Forwards i.program n fn) (base : Interface)
    (silent : ∀ tr : base.Trace, tr = base.emptyTrace)
    (post : B a → Memory.State → Value → Prop)
    (read : Decodes i.program name (.internal fn) (n.value + 1) flags env target a m closure x)
    (length : args.length = applied.value) (full : flags.length + applied.value = n.value + 1)
    (direct : n.value + 1 ≤ RuntimeHeaderClight.closureMaxArgs)
    (valid : ∀ v ∈ args, Word v)
    (primitive : ∀ vs start, env.reads m vs a → ApplyOneExclusiveRelease closure m start →
      ∀ body, start.PreservesExistingBlocks body → ∃ tr v exit,
        base.externalCall (applyExternal ctx n) (expand flags vs ++ args) body tr v exit ∧
        body.PreservesBlocksOutside start.validBlock exit ∧
        CastedValue (clightModel i.program base) object v ∧
        ∀ final, Leaves start body exit final → post (target a) final v) :
    ∃ v final, ClosureApplicationRuntimeLayer.Call i.program base (applyExternal ctx applied)
      (closure :: args) m base.emptyTrace v final ∧ post x final v := by
  refine read.invoke base post length full direct forwards.1 ?_
  intro vs start encoded release
  obtain ⟨stored, words, _⟩ := appendExpanded flags vs (env.count encoded) (env.valid encoded)
  have size : (expand flags vs ++ args).length = n.value + 1 := by
    rw [List.length_append, stored, length, full]
  have cast : ∀ v ∈ expand flags vs ++ args,
      CastedValue (clightModel i.program base) object v :=
    fun v member => Word.cast (i := i) ((List.mem_append.mp member).elim (words v) (valid v)) base
  have run := primitive vs start encoded release
  cases arguments : expand flags vs ++ args with
  | nil => simp [arguments] at size
  | cons f rest =>
    rw [arguments, List.length_cons] at size
    rw [arguments] at cast run
    obtain ⟨done, value, _, result, tr, steps⟩ :=
      forwards.2 base start f rest (post (target a)) (Nat.succ.inj size) cast run
    exact ⟨value, done, ⟨tr, fun _ _ => silent _, steps⟩, result⟩

end CertiLean.EmitC.Partial
