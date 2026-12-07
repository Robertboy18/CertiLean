/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Assign
import LeanCodegen.CompCert.V318.Semantics.Step

/-!
# Function entry and the freeing of the locals

For every checked program `p`, runtime `r` and global environment `ge` whose composite
environment agrees with that of `p`, and for agreeing memories:

* our allocation of the parameters and local variables (`AllocateVariables` at `allocator p r`)
  gives CompCert4Lean's `alloc_variables`, with the local environments and the memories agreeing
  after it (`alloc_variables`);
* our binding of the parameters gives `bind_parameters` (`bind_parameters`), through `assign` at
  offset zero;
* our undefined temporaries agree with `create_undef_temps` (`create_undef_temps`);
* hence our `FunctionEntry1` gives `function_entry1` of the translated function
  (`function_entry1`);
* our freeing of the locals, in the order of our local environment, gives `Mem.free_list` of
  `blocks_of_env`, in the order of CompCert4Lean's tree (`free_locals`). Two frees commute at
  every memory (`free_comm`), so a list of frees depends only on its multiset of ranges
  (`freeList_perm`), and a list of frees of ours that succeeds gives `Mem.free_list` on every
  permutation of the translated ranges (`free_list_perm`); no premise on the blocks of the locals
  is needed.
-/

namespace CertiLean.Assign

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.ClightSemantics
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z positive zOfInt)
open Translate (ident type typed)
open Values (val)

variable {p : CheckedProgram} {r : Runtime.Interface} {ge : Clight.genv}

/-- Binding an identifier to a block and type in agreeing local environments keeps them
agreeing, at every identifier, block and type. -/
theorem locals_set {locals : LocalEnvironment (clightModel p r)} {e : Clight.env}
    (hl : Expr.Locals locals e) (i : Clight.Ident) (b : Block) (t : Clight.CType) :
    Expr.Locals (locals.set i (b, t)) (PTree.set (ident i) (ident b, type t) e) := by
  intro j
  by_cases hj : j = i
  · subst hj
    have hs : (locals.set j (b, t)).lookup j = some (b, t) := ite_eq_left rfl
    exact (PTree.gss _ _ _).trans
      (congrArg (Option.map fun p : Block × Clight.CType => (ident p.1, type p.2)) hs).symm
  · have hs : (locals.set i (b, t)).lookup j = locals.lookup j := ite_eq_right hj
    exact (PTree.gso _ _ (fun h => hj (Values.ident_injective h))).trans
      ((hl j).trans (congrArg (Option.map _) hs).symm)

/-- **Allocation of the locals agrees.** For every program `p`, runtime `r` and `ge` whose
composite environment agrees with that of `p`: if our `AllocateVariables` at `allocator p r`
takes `locals` and `memory` to `locals'` and `memory'` over `vars`, then from every `e` agreeing
with `locals` and `m` agreeing with `memory`, `Clight.alloc_variables ge` over the translated
`vars` reaches some `e'` and `m'` agreeing with `locals'` and `memory'`. -/
theorem alloc_variables (hc : Composites.Agree p.composites ge.genv_cenv)
    {locals locals' : LocalEnvironment (clightModel p r)} {memory memory' : Memory.State}
    {vars : List (Clight.Ident × Clight.CType)}
    (ha : AllocateVariables (clightModel p r) (allocator p r) locals memory vars locals' memory')
    {e : Clight.env} {m : Mem.mem} (hl : Expr.Locals locals e)
    (h : CertiLean.Memory.Agrees memory m) :
    ∃ e' m', Clight.alloc_variables ge e m (vars.map typed) e' m' ∧ Expr.Locals locals' e' ∧
      CertiLean.Memory.Agrees memory' m' := by
  induction ha generalizing e m with
  | nil => exact ⟨e, m, .nil _ _, hl, h⟩
  | cons locals memory i t vars am fm b fl hal _ ih =>
    have hal' : memory.allocate 0 (sizeOf p.composites t) = (am, b) := hal
    obtain ⟨ha1, hb⟩ := CertiLean.Memory.alloc h 0 (sizeOf p.composites t)
    rw [hal'] at ha1 hb
    have hb' : (Mem.alloc m (zOfInt 0) (zOfInt (sizeOf p.composites t))).2 = ident b := hb
    obtain ⟨e', m', hr, hl', h'⟩ := ih (locals_set hl i b t) ha1
    refine ⟨e', m', .cons _ _ _ _ _ _ _ _ _ ?_ hr, hl', h'⟩
    rw [Composites.sizeof hc, ← hb'] <;> rfl

/-- **Binding the parameters agrees.** For every program `p`, runtime `r` and `ge` whose
composite environment agrees with that of `p`, and agreeing local environments: if our
`BindParameters` stores `args` into `params` from `memory` to `memory'`, then from every `m`
agreeing with `memory`, `Clight.bind_parameters ge e` of the translated parameters and values
reaches some `m'` agreeing with `memory'`. -/
theorem bind_parameters (hc : Composites.Agree p.composites ge.genv_cenv)
    {locals : LocalEnvironment (clightModel p r)} {e : Clight.env} (hl : Expr.Locals locals e)
    {memory memory' : (clightModel p r).Memory} {params : List (Clight.Ident × Clight.CType)}
    {args : List (clightModel p r).Value}
    (hb : BindParameters (clightModel p r) locals memory params args memory')
    {m : Mem.mem} (h : CertiLean.Memory.Agrees memory m) :
    ∃ m', Clight.bind_parameters ge e m (params.map typed) (args.map val) m' ∧
      CertiLean.Memory.Agrees memory' m' := by
  induction hb generalizing m with
  | nil => exact ⟨m, .nil _, h⟩
  | cons memory i t params v vs b am fm hlk has _ ih =>
    obtain ⟨m1, ha1, h1⟩ := assign hc h has
    obtain ⟨m2, hr, h2⟩ := ih h1
    have hf : PTree.get (ident i) e = some (ident b, type t) :=
      (hl i).trans (congrArg (Option.map _) hlk)
    exact ⟨m2, .cons _ _ _ _ _ _ _ _ _ hf ha1 hr, h2⟩

/-- **Undefined temporaries agree.** For every program, runtime and list of temporaries, our
`createUndefinedTemps` agrees with `Clight.create_undef_temps` of the translated list. -/
theorem create_undef_temps (ts : List (Clight.Ident × Clight.CType)) :
    Expr.Temps (createUndefinedTemps (clightModel p r) ts)
      (Clight.create_undef_temps (ts.map typed)) := by
  induction ts with
  | nil =>
    intro i v hv
    simp [createUndefinedTemps, emptyTempEnvironment] at hv
  | cons x ts ih =>
    obtain ⟨j, t⟩ := x
    intro i v hv
    by_cases hi : i = j
    · subst hi
      have hv' : some (clightModel p r).undefined = some v := (ite_eq_left rfl).symm.trans hv
      cases hv'
      exact PTree.gss _ _ _
    · exact (PTree.gso _ _ (fun h => hi (Values.ident_injective h))).trans
        (ih i v ((ite_eq_right hi).symm.trans hv))

/-- The names of translated declarations are the translated names, for every list of
declarations. -/
private theorem names : ∀ l : List (Clight.Ident × Clight.CType),
    (l.map typed).map Prod.fst = (l.map Prod.fst).map ident
  | [] => rfl
  | x :: l => congrArg (ident x.1 :: ·) (names l)

/-- **Function entry agrees.** For every program `p`, runtime `r` and `ge` whose composite
environment agrees with that of `p`, every function `f` and arguments `args`: if our
`FunctionEntry1` at `clightModel p r` and `allocator p r` enters `f` from `memory`, then from
every `m` agreeing with `memory`, `Clight.function_entry1 ge` of the translated function and
arguments enters it with some `e`, `le` and `m'` agreeing with our locals, temporaries and
memory. -/
theorem function_entry1 (hc : Composites.Agree p.composites ge.genv_cenv) {f : Clight.Function}
    {args : List Value} {memory memory' : Memory.State}
    {locals : LocalEnvironment (clightModel p r)} {temps : TempEnvironment (clightModel p r)}
    (hf : FunctionEntry1 (clightModel p r) (allocator p r) f args memory locals temps memory')
    {m : Mem.mem} (h : CertiLean.Memory.Agrees memory m) :
    ∃ e le m', Clight.function_entry1 ge (Translate.function f) (args.map val) m e le m' ∧
      Expr.Locals locals e ∧ Expr.Temps temps le ∧ CertiLean.Memory.Agrees memory' m' := by
  obtain ⟨am, hn, ha, hb, rfl⟩ := hf
  obtain ⟨e, m1, ha', hl, h1⟩ := alloc_variables hc ha (e := Clight.empty_env)
    (fun i => PTree.gempty _ (ident i)) h
  obtain ⟨m', hb', h'⟩ := bind_parameters hc hl hb h1
  have ha'' : Clight.alloc_variables ge Clight.empty_env m
      (f.parameters.map typed ++ f.variables.map typed) e m1 :=
    Eq.mp (congrArg (fun l => Clight.alloc_variables ge Clight.empty_env m l e m1)
      List.map_append) ha'
  have hn' : ((f.parameters.map typed).map Prod.fst ++
      (f.variables.map typed).map Prod.fst).Nodup := by
    rw [names, names, ← List.map_append, ← List.map_append]
    exact List.Pairwise.map ident (fun _ _ h e => h (Values.ident_injective e)) hn
  exact ⟨e, _, m', ⟨m1, (private% CompCert4Lean.Lib.Coqlib.coqlib_list_norepet_of_nodup) hn',
    ha'', hb', rfl⟩, hl, create_undef_temps f.temporaries, h'⟩

/-- Clearing two ranges of a permission map commutes, at every map and ranges. -/
private theorem clear_comm (f : Block → Int → Option Memory.Permission) (b1 : Block)
    (l1 h1 : Int) (b2 : Block) (l2 h2 : Int) :
    Memory.clearRange (Memory.clearRange f b1 l1 h1) b2 l2 h2 =
      Memory.clearRange (Memory.clearRange f b2 l2 h2) b1 l1 h1 := by
  funext qb o
  unfold Memory.clearRange
  by_cases c1 : qb = b1 ∧ l1 ≤ o ∧ o < h1 <;> by_cases c2 : qb = b2 ∧ l2 ≤ o ∧ o < h2
  · simp only [ite_eq_left c1, ite_eq_left c2]
  · simp only [ite_eq_left c1, ite_eq_right c2]
  · simp only [ite_eq_right c1, ite_eq_left c2]
  · simp only [ite_eq_right c1, ite_eq_right c2]

/-- After clearing a range, the current permission at an address in it is gone and elsewhere
unchanged, at every memory, range, address and permission. -/
private theorem permission_clear (memory : Memory.State) (b : Block) (lo hi : Int) (qb : Block)
    (o : Int) (q : Memory.Permission) :
    Memory.State.hasPermission { memory with
        currentPermission := Memory.clearRange memory.currentPermission b lo hi
        maximumPermission := Memory.clearRange memory.maximumPermission b lo hi }
      .current qb o q =
      if qb = b ∧ lo ≤ o ∧ o < hi then false else memory.hasPermission .current qb o q := by
  unfold Memory.State.hasPermission Memory.State.permissionAt Memory.clearRange
  by_cases c : qb = b ∧ lo ≤ o ∧ o < hi
  · simp only [ite_eq_left c]
  · simp only [ite_eq_right c]

/-- A free that succeeds had the range freeable and cleared it, at every memory and range. -/
private theorem free_some {memory memory' : Memory.State} {b : Block} {lo hi : Int}
    (hf : memory.free b lo hi = some memory') :
    (∀ o, lo ≤ o → o < hi → memory.hasPermission .current b o .freeable = true) ∧
      memory' = { memory with
        currentPermission := Memory.clearRange memory.currentPermission b lo hi
        maximumPermission := Memory.clearRange memory.maximumPermission b lo hi } := by
  unfold Memory.State.free at hf
  by_cases hr : memory.rangePermission .current b lo hi .freeable = true
  · rw [ite_eq_left hr] at hf
    exact ⟨(CertiLean.Memory.rangePermission_iff memory .current b lo hi .freeable).mp hr,
      (Option.some.inj hf).symm⟩
  · rw [ite_eq_right hr] at hf
    cases hf

/-- A free of a freeable range succeeds and clears it, at every memory and range. -/
private theorem free_of {memory : Memory.State} {b : Block} {lo hi : Int}
    (hr : ∀ o, lo ≤ o → o < hi → memory.hasPermission .current b o .freeable = true) :
    memory.free b lo hi = some { memory with
        currentPermission := Memory.clearRange memory.currentPermission b lo hi
        maximumPermission := Memory.clearRange memory.maximumPermission b lo hi } := by
  unfold Memory.State.free
  rw [ite_eq_left
    ((CertiLean.Memory.rangePermission_iff memory .current b lo hi .freeable).mpr hr)]

/-- If freeing one range and then another succeeds, so does the other order, with the same
memory, at every memory and two ranges. -/
private theorem free_free {memory memory' : Memory.State} {b1 : Block} {l1 h1 : Int}
    {b2 : Block} {l2 h2 : Int}
    (e : (memory.free b1 l1 h1).bind (·.free b2 l2 h2) = some memory') :
    (memory.free b2 l2 h2).bind (·.free b1 l1 h1) = some memory' := by
  cases e1 : memory.free b1 l1 h1 with
  | none => rw [e1] at e; cases e
  | some s1 =>
    rw [e1] at e
    simp only [Option.bind] at e
    obtain ⟨r1, rfl⟩ := free_some e1
    obtain ⟨r2, rfl⟩ := free_some e
    have q2 : ∀ o, l2 ≤ o → o < h2 → memory.hasPermission .current b2 o .freeable = true ∧
        ¬(b2 = b1 ∧ l1 ≤ o ∧ o < h1) := by
      intro o a c
      have hp := r2 o a c
      rw [permission_clear] at hp
      by_cases hc : b2 = b1 ∧ l1 ≤ o ∧ o < h1
      · rw [ite_eq_left hc] at hp
        cases hp
      · rw [ite_eq_right hc] at hp
        exact ⟨hp, hc⟩
    rw [free_of fun o a c => (q2 o a c).1]
    simp only [Option.bind]
    rw [free_of]
    · simp only [clear_comm _ b2 l2 h2 b1 l1 h1]
    · intro o a c
      rw [permission_clear]
      by_cases hc : b1 = b2 ∧ l2 ≤ o ∧ o < h2
      · exact absurd ⟨hc.1.symm, a, c⟩ (q2 o hc.2.1 hc.2.2).2
      · rw [ite_eq_right hc]
        exact r1 o a c

/-- **Frees commute.** At every memory of ours and every two ranges, freeing the first range
and then the second gives the same result (failure or memory) as the other order. -/
theorem free_comm (memory : Memory.State) (b1 : Block) (l1 h1 : Int) (b2 : Block) (l2 h2 : Int) :
    (memory.free b1 l1 h1).bind (·.free b2 l2 h2) =
      (memory.free b2 l2 h2).bind (·.free b1 l1 h1) := by
  cases e : (memory.free b1 l1 h1).bind (·.free b2 l2 h2) with
  | some s => exact (free_free e).symm
  | none =>
    cases e' : (memory.free b2 l2 h2).bind (·.free b1 l1 h1) with
    | none => rfl
    | some s =>
      rw [free_free e'] at e
      cases e

/-- A list of frees is the first free followed by the rest, at every memory and ranges. -/
private theorem freeList_cons (memory : Memory.State) (b : Block) (lo hi : Int)
    (l : List (Block × Int × Int)) :
    memory.freeList ((b, lo, hi) :: l) = (memory.free b lo hi).bind (·.freeList l) := by
  simp only [Memory.State.freeList]
  cases memory.free b lo hi <;> rfl

/-- **The order of frees does not matter.** At every memory of ours, two lists of ranges that
are permutations of each other free to the same result. -/
theorem freeList_perm {l l' : List (Block × Int × Int)} (hp : l.Perm l') (memory : Memory.State) :
    memory.freeList l = memory.freeList l' := by
  induction hp generalizing memory with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨b, lo, hi⟩ := x
    simp only [freeList_cons, ih]
  | swap x y l =>
    obtain ⟨b1, l1, h1⟩ := x
    obtain ⟨b2, l2, h2⟩ := y
    simp only [freeList_cons]
    have := congrArg (fun o => o.bind fun s => s.freeList l) (free_comm memory b2 l2 h2 b1 l1 h1)
    simpa only [Option.bind_assoc] using this
  | trans _ _ ih1 ih2 => exact (ih1 memory).trans (ih2 memory)

/-- **Frees in any order agree.** For all agreeing memories and every list `l` of ranges whose
frees succeed in ours, `Mem.free_list` succeeds on every permutation `R` of the translated ranges,
and the memories after them agree. At `List.Perm.refl` this is the same-order case. -/
theorem free_list_perm : ∀ (R : List (positive × Z × Z)) {memory : Memory.State}
    {m : Mem.mem} {l : List (Block × Int × Int)} {memory' : Memory.State},
    CertiLean.Memory.Agrees memory m → memory.freeList l = some memory' →
    (l.map fun x => (ident x.1, zOfInt x.2.1, zOfInt x.2.2)).Perm R →
    ∃ m', Mem.free_list m R = some m' ∧ CertiLean.Memory.Agrees memory' m'
  | [], memory, m, l, memory', h, hf, hp => by
    have hl : l = [] := List.map_eq_nil_iff.mp hp.eq_nil
    subst hl
    cases hf
    exact ⟨m, rfl, h⟩
  | _ :: R, memory, m, l, memory', h, hf, hp => by
    obtain ⟨⟨b, lo, hi⟩, hx, rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_cons.mpr (.inl rfl)))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    rw [freeList_perm List.perm_middle, freeList_cons] at hf
    cases e : memory.free b lo hi with
    | none => rw [e] at hf; cases hf
    | some freed =>
      rw [e] at hf
      change freed.freeList (s ++ t) = some memory' at hf
      obtain ⟨m1, h1, a1⟩ := CertiLean.Memory.free h e
      have hp' := ((List.perm_middle.map fun x : Block × Int × Int =>
        (ident x.1, zOfInt x.2.1, zOfInt x.2.2)).symm.trans hp).cons_inv
      obtain ⟨m2, h2, a2⟩ := free_list_perm R a1 hf hp'
      refine ⟨m2, ?_, a2⟩
      simp only [Mem.free_list, h1]
      exact h2

/-- Every CompCert4Lean `positive` is the translation of an identifier of ours. -/
private theorem ident_surjective : ∀ k : positive, ∃ i : Clight.Positive, ident i = k
  | .xH => ⟨.one, rfl⟩
  | .xO k => (ident_surjective k).elim fun i h => ⟨.bit0 i, by subst h; rfl⟩
  | .xI k => (ident_surjective k).elim fun i h => ⟨.bit1 i, by subst h; rfl⟩

/-- The entries of agreeing local environments are permutations of each other, at every local
environment of ours. -/
private theorem elements_perm {locals : LocalEnvironmentData Block} {e : Clight.env}
    (hl : Expr.Locals locals e) :
    (PTree.elements e).Perm
      (locals.elements.map fun x => (ident x.1, ident x.2.1, type x.2.2)) := by
  have hk := List.Pairwise.of_map Prod.fst (fun _ _ h e => h (congrArg Prod.fst e))
    ((private% CompCert4Lean.Lib.Coqlib.coqlib_list_norepet_to_nodup)
      (PTree.elements_keys_norepet e))
  have hn : (locals.elements.map fun x => (ident x.1, ident x.2.1, type x.2.2)).Nodup :=
    List.Pairwise.map _ (fun a b h e => by
      have := Values.ident_injective (congrArg Prod.fst e)
      rw [this] at h
      omega) locals.elementsOrdered
  refine (List.perm_ext_iff_of_nodup hk hn).mpr ?_
  rintro ⟨k, v⟩
  obtain ⟨i, rfl⟩ := ident_surjective k
  constructor
  · intro hm
    have hg := (hl i).symm.trans (PTree.elements_complete_proof e (ident i) v hm)
    obtain ⟨bnd, hb, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact List.mem_map.mpr ⟨(i, bnd), (locals.elementsLookup i bnd).mpr hb, rfl⟩
  · intro hm
    obtain ⟨⟨j, bnd⟩, hj, he⟩ := List.mem_map.mp hm
    have hji : j = i := Values.ident_injective (congrArg Prod.fst he)
    have hv : (ident bnd.1, type bnd.2) = v := congrArg Prod.snd he
    subst hji hv
    exact PTree.elements_correct_proof e _
      ((hl _).trans (congrArg (Option.map _) ((locals.elementsLookup _ bnd).mp hj)))

/-- **Freeing the locals agrees.** For every program `p` and `ge` whose composite environment
agrees with that of `p`, every local environment `locals` of ours and `e` agreeing with it, and
agreeing memories: if our freeing of `blocksOfLocals p.composites locals` succeeds, then
`Mem.free_list` of `blocks_of_env ge e` succeeds and the memories after them agree. No premise
on the blocks of the locals is needed. -/
theorem free_locals (hc : Composites.Agree p.composites ge.genv_cenv)
    {locals : LocalEnvironmentData Block} {e : Clight.env} (hl : Expr.Locals locals e)
    {memory memory' : Memory.State} {m : Mem.mem} (h : CertiLean.Memory.Agrees memory m)
    (hf : memory.freeList (blocksOfLocals p.composites locals) = some memory') :
    ∃ m', Mem.free_list m (Clight.blocks_of_env ge e) = some m' ∧
      CertiLean.Memory.Agrees memory' m' := by
  refine free_list_perm _ h hf ?_
  refine (((elements_perm hl).map (Clight.block_of_binding ge)).trans ?_).symm
  unfold blocksOfLocals
  refine List.Perm.of_eq ((List.map_map ..).trans
    ((List.map_congr_left fun x _ => ?_).trans (List.map_map ..).symm))
  show (ident x.2.1, zOfInt 0, Ctypes.sizeof ge.genv_cenv (type x.2.2)) =
    (ident x.2.1, zOfInt 0, zOfInt (Concrete.sizeOf p.composites x.2.2))
  exact Prod.ext rfl (Prod.ext rfl (Composites.sizeof hc x.2.2))

end CertiLean.Assign

