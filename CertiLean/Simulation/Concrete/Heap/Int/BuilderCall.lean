/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Int.Builder

/-!
# Calling a numeric constructor builder

The caller either starts retaining projections immediately or drops one
numeric temporary first. The result after this optional step is exactly
the source premise of `LocatedRecursiveWith.withCountsOfFit` applied to
`BodyModule.retainedFieldsOnDropsWithBase`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

/-- Before the member call the optional temporary has an owned token.
The suffix's projected locals may be unbound at this point. -/
def Before (temp : Option FVarId) (drops : List FVarId) (room : Nat) (s : Runtime.State) : Prop :=
  CountsFit room s ∧ s.DropsBig (temp.toList ++ drops) ∧
    match temp with
    | none => ∃ frame, LeafCovered frame s
    | some y => ∃ v frame, s.read y = some v ∧ LeafCovered (v :: frame) s

/-- Record enough of the member result to drop the temporary with
`Built.afterTemporary`. In the absence of a temporary the caller can
start the checked retention chain immediately. -/
def After (temp : Option FVarId) (x : FVarId) (drops : List FVarId)
    (room arity : Nat) (t : Runtime.State) : Prop :=
  match temp with
  | none => Retaining x arity 0 drops t ∧ CountsFit room t
  | some y => ∃ s v arg frame, t = s.write x v ∧
      Built (arg :: frame) room arity s v ∧ s.DropsBig (y :: drops) ∧
      (∀ z ∈ y :: drops, z.name ≠ x.name) ∧ s.read y = some arg

/-- The ordinary member call has a `CountedLetCall` certificate with
the same precondition as the surrounding numeric contract. A builder
takes no ownership from its parameters, so it need not assume that all
of the caller's arguments are numeric. -/
theorem member {P : List (Decl .impure)} {reads : List Name}
    {stored : Name → Option Runtime.Value} (storedReads : ∀ f, (stored f).isSome = true → f ∈ reads)
    {d : Decl .impure} (mem : d ∈ P) (unique : (P.map (·.name)).Nodup)
    (notExtern : d.name ∉ Source.primNames) (unread : d.name ∉ reads)
    {body : Code .impure} (bodyEq : d.value = .code body) {arity : Nat}
    (checked : check P reads arity [] body = true)
    (borrowed : countedDecIds body ++ countedCallIds P body = [])
    {p : Primitives} (keeps : p.KeepsBig)
    (closed : ∀ {args s t v}, p.call d.name args s t v →
      ((Source.Model.prims.withWarmCells stored).closeCalls P).call d.name args s t v)
    {declaration : LetDecl .impure} {arguments : Array (Arg .impure)}
    (shape : declaration.value = .fap d.name arguments)
    {temp : Option FVarId} {drops : List FVarId} {room : Nat}
    (fresh : ∀ z ∈ temp.toList ++ drops, z.name ≠ declaration.fvarId.name)
    (limit : 1 + (room + arity) < 2 ^ 31) :
    CountedLetCall p (countedBigArguments P) (some (Before temp drops (room + arity)))
      (some (After temp declaration.fvarId drops room arity)) declaration := by
  constructor
  · intro s t v before evaluation
    rw [shape] at evaluation
    obtain ⟨args, _, step⟩ := Source.evalLet_fap_inv evaluation
    obtain ⟨fits, big, owned⟩ := before
    have call := closed step
    have transfer := keeps.call step
    cases temp with
    | none =>
      obtain ⟨frame, leaf⟩ := owned
      have built := closedCall storedReads mem unique notExtern unread bodyEq checked call
        leaf fits limit
      exact built.write (transfer.dropsBig ⟨leaf.1.below, big⟩).2 fresh
    | some y =>
      obtain ⟨arg, frame, read, leaf⟩ := owned
      have built := closedCall storedReads mem unique notExtern unread bodyEq checked call
        leaf fits limit
      exact ⟨t, v, arg, frame, rfl, built, (transfer.dropsBig ⟨leaf.1.below, big⟩).2,
        fresh, ((transfer leaf.1.below).2.2 y).trans read⟩
  · intro name args valueEq _ _ _ _ other found same code isCode
    cases shape.symm.trans valueEq
    obtain rfl := Source.eq_of_mem_of_name_eq unique found mem same
    cases isCode.symm.trans bodyEq
    rw [borrowed]
    intro pair part mentioned
    simp at mentioned

/-- The pre-release numeric local is a big number whenever it reads a live
heap address. The checked MPZ drop can therefore run under the ordinary tie.
Its transport additionally establishes retention and the count budget. -/
theorem temporary {x y : FVarId} {drops : List FVarId} {room arity : Nat}
    {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    (keeps : DropsKeeps ids good)
    (ties : ∀ {allocation : BlockAllocation} {s : Runtime.State} {memory : Memory.State},
      good allocation s memory → ghost.headed.Ties allocation s.heap memory) :
    CountedDropReady ids good (some (After (some y) x drops room arity)) y false
      (some fun t => Retaining x arity 0 drops t ∧ CountsFit room t) := by
  have mpz : CountedDropReady ids good (some fun s => s.DropsBig [y]) y :=
    CountedDropReady.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
      fun big read found => (big List.mem_cons_self read).2 found,
      fun big _ dec => big.decrement dec⟩
  have big : ∀ {s}, After (some y) x drops room arity s → s.DropsBig [y] := by
    rintro _ ⟨s, v, arg, frame, rfl, _, prev, fresh, _⟩
    have all := prev.write (fvarId := x) (value := v)
      (fun _ mem eq => False.elim (fresh _ mem eq))
    intro z mem
    cases List.mem_singleton.mp mem
    exact all List.mem_cons_self
  refine ⟨keeps.decrement, keeps.release,
    fun rel held => mpz.2.2.1 rel (big held),
    fun held => mpz.2.2.2.1 (big held), ?_, nofun⟩
  rintro _ _ _ _ ⟨s, v, arg, frame, rfl, built, prev, fresh, read⟩ found dec
  rw [State.read_write_of_name_ne _ _ _ _ (fresh _ List.mem_cons_self), read] at found
  cases Option.some.inj found
  exact built.afterTemporary prev fresh read dec

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
