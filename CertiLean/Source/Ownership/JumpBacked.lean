/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Jump

/-!
# Backed entry states of join points

After a jump that the ownership checker accepts, the entry state of the join point is `Backed`
with the frame of the jump site, given `Backed` at the site (`Backed.jump_entry`). The static
premise `entryBackers` says that the backers of the borrowed entry records are variables of the
domain of the join point; the checker's witness decides it.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant
open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `entryBackers join`: the backers of every borrowed record of the entry state of `join` are
variables of its domain. -/
def entryBackers (join : Join) : Bool :=
  join.entry.all fun entry => match entry.2.kind with
    | .borrowed backers _ => backers.all join.domain.contains
    | _ => true

/-- Under `entryBackers join`, every backer of a borrowed record of `join.entry` is a variable of
`join.domain`. -/
theorem mem_domain_of_entryBackers {join : Join} (h : entryBackers join = true)
    {entry : FVarId × Var} (hmem : entry ∈ join.entry) {backers : List FVarId} {tokens : Nat}
    (hk : entry.2.kind = .borrowed backers tokens) {backer : FVarId} (hb : backer ∈ backers) :
    backer ∈ join.domain := by
  have := List.all_eq_true.mp h entry hmem
  simp only [hk, List.all_eq_true] at this
  simpa using this backer hb

/-- A member of `left` is a member of `right` when `sameElements left right`. -/
theorem mem_of_sameElements {left right : List FVarId} (h : sameElements left right = true)
    {x : FVarId} (hx : x ∈ left) : x ∈ right := by
  simp only [sameElements, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1 x hx

/-- A record of `normalize state` is owned or a record of `state`. -/
theorem mem_normalize {state : Ownership.State} {x : FVarId} {var : Var}
    (h : (x, var) ∈ Ownership.normalize state) : (∃ n, var.kind = .owned n) ∨ (x, var) ∈ state := by
  obtain ⟨⟨y, w⟩, hmem, heq⟩ := List.mem_map.mp h
  simp only at heq
  split at heq
  · cases heq; exact .inl ⟨0, rfl⟩
  · split at heq
    · cases heq; exact .inl ⟨_, rfl⟩
    · cases heq; exact .inr hmem

/-- Under `Backed` and `Values`, the logical value of a variable that is alive with fuel `fuel`
is backed by the frame or descends from the value of a variable of `backing state fuel x` that is
a key of `state`. -/
theorem Backed.backing {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Backed state frame logical counted) (hvalues : Values byteOrder state logical counted) :
    ∀ fuel x, aliveWithFuel state fuel x = true → ∀ value, logical.read x = some value →
      Backs counted frame value ∨ ∃ backer ∈ backing state fuel x, backer ∈ state.map (·.1) ∧
        ∃ backerValue, logical.read backer = some backerValue ∧
          Descends counted backerValue value
  | 0, _, halive, _, _ => by simp [aliveWithFuel] at halive
  | fuel + 1, x, halive, value, hread => by
      cases hget : state.get? x with
      | none => simp [aliveWithFuel, hget] at halive
      | some var =>
        have hmem := mem_of_get? hget
        have hbacked := h _ hmem value hread
        have hkey : x ∈ state.map (·.1) := List.mem_map_of_mem (f := (·.1)) hmem
        obtain ⟨kind, d, c, f, s, k⟩ := var
        cases kind with
        | owned n => 
                       exact .inr ⟨x, by rw [Ownership.backing, hget]; simp, hkey, value, hread,
                         .refl⟩
        | borrowed backers n =>
          cases n with
          | succ n => 
                        exact .inr ⟨x, by rw [Ownership.backing, hget]; simp, hkey, value, hread,
                          .refl⟩
          | zero =>
            simp only [aliveWithFuel, hget, Nat.lt_irrefl, decide_false, Bool.false_or,
              List.all_eq_true] at halive
            simp only [KindBacked] at hbacked
            rcases hbacked with hbacks | ⟨backer, hbacker, _, backerValue, hbackerRead, hdescends⟩
            · exact .inl hbacks
            · rcases Backed.backing h hvalues fuel backer (halive backer hbacker) backerValue
                  hbackerRead with hbacks | ⟨b, hb, hbkey, bv, hbr, hd⟩
              · exact .inl (hbacks.descends hdescends)
              · refine .inr ⟨b, ?_, hbkey, bv, hbr, hd.trans hdescends⟩
                rw [Ownership.backing, hget]
                exact List.mem_flatMap.mpr ⟨backer, hbacker, hb⟩
        | scalar => exact .inl (.persistent ((hvalues _ hmem value hread).noCounted (.inl rfl)))
        | persistent =>
          exact .inl (.persistent ((hvalues _ hmem value hread).noCounted (.inr rfl)))
        | token flag origin size =>
          exact .inr ⟨x, by rw [Ownership.backing, hget]; simp, hkey, value, hread, .refl⟩
        | flag => exact .inr ⟨x, by rw [Ownership.backing, hget]; simp, hkey, value, hread, .refl⟩

/-- A `forIn` over `PUnit` whose step only yields and that ends with `.ok` ran its step with
`.ok` on every element. -/
theorem forIn_ok_mem {α ε : Type} {f : α → PUnit → Except ε (ForInStep PUnit)}
    (hyield : ∀ a s, f a PUnit.unit = .ok s → s = .yield PUnit.unit) :
    ∀ {l : List α} {u : PUnit}, forIn l PUnit.unit f = .ok u →
      ∀ a ∈ l, ∃ s, f a PUnit.unit = .ok s
  | [], _, _, a, ha => by simp at ha
  | b :: l, u, h, a, ha => by
      rw [List.forIn_cons] at h
      cases hb : f b PUnit.unit with
      | error e => simp [hb, bind, Except.bind] at h
      | ok s =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨s, hb⟩
        · cases hyield b s hb
          simp only [hb, bind, Except.bind] at h
          exact forIn_ok_mem hyield h a ha

/-- For a jump `jmp target args` that the checker accepts in check mode: the join point `join`
of `target`, and the state `state'` after the transfer of the arguments, in which every variable
passed to a borrowed parameter whose entry record is borrowed with no tokens is alive and has the
backers of that record. -/
theorem checkCodeWithFuel_jump_borrowed {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) : ∃ join state', ctx.joins.lookup target = some join ∧
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      ∀ param x var backers, ((param, .fvar x), var) ∈
          (join.params.zip args.toList).zip (entryParams join args.toList) →
        param.borrow = true → var.kind = .borrowed backers 0 →
        state'.alive x = true ∧
          sameElements (backing state' (state'.length + 1) x) backers = true := by
  simp only [checkCodeWithFuel] at h
  cases hjoin : List.lookup target ctx.joins with
  | none => simp [hjoin] at h
  | some join =>
  simp only [hjoin, jump, hsearch, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨state', htransfer, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, hloop, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  refine ⟨join, state', rfl, htransfer, fun param x var backers hmem hborrow hkind => ?_⟩
  have hall := forIn_ok_mem (fun a s hs => ?_) hloop _ hmem
  · obtain ⟨s, hs⟩ := hall
    simp only [hborrow, hkind] at hs
    by_cases ha : state'.alive x = true
    · by_cases hb : sameElements (backing state' (state'.length + 1) x) backers = true
      · exact ⟨ha, hb⟩
      · simp [require, ha, hb, bind, Except.bind] at hs
    · simp [require, ha, bind, Except.bind] at hs
  · rcases a with ⟨⟨p, arg⟩, v⟩
    revert hs
    dsimp only
    split <;> intro hs <;> simp only [require, bind, Except.bind, pure, Except.pure] at hs <;>
      (repeat' split at hs) <;> simp_all

/-- A kind that agrees with a borrowed kind is borrowed with the same tokens and the same backers
up to order. -/
theorem Kind.borrowed_of_agrees {kind : Kind} {backers : List FVarId} {tokens : Nat}
    (h : kind.agrees (.borrowed backers tokens) = true) :
    ∃ backers', kind = .borrowed backers' tokens ∧ sameElements backers' backers = true := by
  cases kind <;> first
    | exact Bool.noConfusion h
    | (simp only [Kind.agrees, Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, by rw [h.1], h.2⟩)

/-- A value backed for a kind that agrees with a token or flag kind is backed by the frame. -/
theorem KindBacked.backs_of_agrees {keys : List FVarId} {frame : List Runtime.Value}
    {logical counted : Runtime.State} {kind kind' : Kind} {value : Runtime.Value}
    (h : kind.agrees kind' = true)
    (hkind' : (match kind' with | .token .. | .flag => true | _ => false) = true)
    (hb : KindBacked keys frame logical counted kind value) : Backs counted frame value := by
  cases kind <;> cases kind' <;> first
    | exact hb
    | exact Bool.noConfusion h
    | exact Bool.noConfusion hkind'

/-- Zipping a list with its image pairs every element with its image. -/
theorem zip_map_self {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

/-- For a jump that the checker accepts in check mode from a state with `Tracks` and `Backed`, under
the premises of `Tracks.jump_entry` without `EntryOrigins` and persistence, when every variable of
the domain of the join point has an entry record and the backers of its borrowed entry records lie
in the domain (`entryBackers`): the entry state is `Backed` after the binding of the parameters,
for the frame of the site. This covers every program and every accepted jump. -/
theorem Backed.jump_entry {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted bound countedBound : Runtime.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {values : List Runtime.Value}
    {join : Join} (h : Tracks byteOrder state frame cells logical counted)
    (hbacked : Backed state frame logical counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hentry : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args.toList values)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hnodup : (join.params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
      some bound)
    (hcounted : CertiLean.bindParams (model primitives') join.params values counted =
      some countedBound)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId))
    (hdomain : ∀ x ∈ join.domain, x ∈ join.entry.map (·.1))
    (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1)) (hbackers : entryBackers join = true) :
    Backed join.entry frame bound countedBound := by
  obtain ⟨join', state', hjoin', htransfer, hborrowed⟩ :=
    checkCodeWithFuel_jump_borrowed hcheck hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  obtain ⟨join'', state'', hjoin'', htransfer', -, hall, harity⟩ :=
    checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin''
  cases hjoin''
  rw [htransfer] at htransfer'
  cases htransfer'
  have hconsume := consumeArgs_of_transfer htransfer
  have hbacked' := Backed.consumeArgs hbacked h.nodup hconsume
  have hvalues' := h.values.transfer htransfer
  have hbind' :=
    (bindParams_ghostRC (rt := model primitives) join.params values logical).symm.trans hbind
  obtain ⟨hheap, hnext⟩ := State.heap_next_of_bindParams hcounted
  have hkeep : Keeps counted countedBound := Keeps.of_heap hheap hnext
  have hsite : ∀ y ∈ state.map (·.1), bound.read y = logical.read y := fun y hy =>
    CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne hbind'
      (fun param hparam => (hfresh y hy param hparam).symm)
  -- A backer of a borrowed entry record backs it at the entry.
  have hlift : ∀ {entry : FVarId × Var}, entry ∈ join.entry → ∀ {backers : List FVarId}
      {tokens : Nat}, entry.2.kind = .borrowed backers tokens → ∀ {value : Runtime.Value}
      {site : List FVarId},
      (Backs counted frame value ∨ ∃ backer ∈ site, backer ∈ state'.map (·.1) ∧
        ∃ backerValue, logical.read backer = some backerValue ∧
          Descends counted backerValue value) → (∀ b ∈ site, b ∈ backers) →
      KindBacked (join.entry.map (·.1)) frame bound countedBound (.borrowed backers tokens)
        value := by
    intro entry hmem backers tokens hk value site hb hsub
    rcases hb with hbacks | ⟨b, hb, -, bv, hbr, hd⟩
    · exact .inl (hbacks.keep hkeep)
    · have hbd := mem_domain_of_entryBackers hbackers hmem hk (hsub b hb)
      exact .inr ⟨b, hsub b hb, hdomain b hbd, bv, (hsite b (hscope b hbd)).trans hbr,
        hd.keep hkeep⟩
  rintro ⟨y, e⟩ hmem v hread
  show KindBacked _ _ _ _ e.kind v
  have hlookup : join.entry.lookup y = some e := by
    rw [← get?_eq_lookup]
    exact get?_of_mem hnodupEntry hmem
  rcases hentryKeys y (List.mem_map_of_mem (f := (·.1)) hmem) with hd | hp
  · have hys : y ∈ state.map (·.1) := hscope y hd
    have hreadL : logical.read y = some v := (hsite y hys).symm.trans hread
    obtain ⟨var, hvis⟩ : ∃ var, (y, var) ∈ (Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1 := by
      obtain ⟨p, hp, hpy⟩ := List.mem_map.mp ((mem_visible htransfer y).2 ⟨hd, hys⟩)
      exact ⟨p.2, by rw [← hpy]; exact hp⟩
    have hy := List.all_eq_true.mp hall _ hvis
    simp only [hlookup] at hy
    have hnorm := (List.mem_filter.mp hvis).1
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hy
    cases hk : e.kind with
    | borrowed backers n =>
      rw [hk] at hy
      rcases hy.1 with hag | ⟨-, hm⟩
      · obtain ⟨backers', hvk, hsame⟩ := Kind.borrowed_of_agrees hag
        rcases mem_normalize hnorm with ⟨n', hown⟩ | hsite'
        · rw [hvk] at hown
          cases hown
        · have hb := hbacked' _ hsite' v hreadL
          simp only [hvk, KindBacked] at hb
          exact hlift hmem hk hb (fun b hb' => mem_of_sameElements hsame hb')
      · simp at hm
    | token flag origin size =>
      rw [hk] at hy
      rcases hy.1 with hag | ⟨-, hm⟩
      · rcases mem_normalize hnorm with ⟨n', hown⟩ | hsite'
        · rw [hown] at hag
          exact Bool.noConfusion hag
        · exact (KindBacked.backs_of_agrees hag rfl (hbacked' _ hsite' v hreadL)).keep hkeep
      · simp at hm
    | flag =>
      rw [hk] at hy
      rcases hy.1 with hag | ⟨-, hm⟩
      · rcases mem_normalize hnorm with ⟨n', hown⟩ | hsite'
        · rw [hown] at hag
          exact Bool.noConfusion hag
        · exact (KindBacked.backs_of_agrees hag rfl (hbacked' _ hsite' v hreadL)).keep hkeep
      · simp at hm
    | owned _ | scalar | persistent => trivial
  · obtain ⟨param, hparam, rfl⟩ := List.mem_map.mp hp
    have hpk := List.all_eq_true.mp hentry param hparam
    simp only [hlookup] at hpk
    obtain ⟨arg, harg⟩ :=
      CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq harity hparam
    obtain ⟨value, hpv, heval⟩ := exists_zip_evalArgs hargs harg
    have hv : v = value := by
      have := CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnodup hbind'
        hpv
      rw [hread] at this
      exact Option.some.inj this
    subst hv
    cases hk : e.kind with
    | borrowed backers n =>
      cases n with
      | succ n => cases hr : refType param.type <;> simp [paramEntryKind, hr, hk] at hpk
      | zero =>
        have hborrow : param.borrow = true := by
          cases hr : refType param.type <;> simp [paramEntryKind, hr, hk] at hpk
          exact hpk
        cases arg with
        | erased =>
          have hv := heval.erased_value
          subst hv
          exact .inl (.persistent (fun address h => by cases h))
        | type _ h => exact absurd h (by decide)
        | fvar x =>
          have hx : logical.read x = some v := heval.fvar_read
          have hrec : ((param, Arg.fvar x), e) ∈
              (join.params.zip args.toList).zip (entryParams join args.toList) := by
            have : entryParams join args.toList = (join.params.zip args.toList).map
                fun pa => (join.entry.lookup pa.1.fvarId).getD { kind := .owned 0 } := rfl
            rw [this, zip_map_self]
            exact List.mem_map.mpr ⟨_, harg, by simp [hlookup]⟩
          obtain ⟨halive, hsame⟩ := hborrowed param x e backers hrec hborrow hk
          exact hlift hmem hk (Backed.backing hbacked' hvalues' _ x halive _ hx)
            (fun b hb => mem_of_sameElements hsame hb)
    | token _ _ _ => cases hr : refType param.type <;> simp [paramEntryKind, hr, hk] at hpk
    | flag => cases hr : refType param.type <;> simp [paramEntryKind, hr, hk] at hpk
    | owned _ | scalar | persistent => trivial
