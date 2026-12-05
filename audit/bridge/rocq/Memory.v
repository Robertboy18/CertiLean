(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's memory states ([Memory.Mem.mem])
    and the imported Lean model [LeanCodegen.CompCert.V318.Concrete.Memory.State]
    (the overview is in README.md, "What it checks").

    [mem_match s m] says that the two states agree at every block and offset:
    the contents through [memval_of_lean], the current and maximal
    permissions through [perm_of_lean], and the next block.  A [Mem.mem] also
    carries three invariants ([access_max], [nextblock_noaccess],
    [contents_default]); the relation does not require them of the Lean
    state, it only holds of the Lean states that satisfy them.

    Proved below, for related states ([mem_match s m] is a premise of every
    theorem about states except [empty_match]; the encoding and decoding
    lemmas are about values and cells and have no premise): allocation, free,
    the byte-level load and store ([State.loadBytes], [State.storeBytes]
    against [Mem.loadbytes], [Mem.storebytes]) and [State.validPointer]
    preserve or respect [mem_match] with no other premise; the typed load and
    store do so up to the value encoding: [State.load] and [Mem.load] read
    corresponding cells and apply [decode] and [decode_val] to them
    ([load_match], which also takes [decode_match c]), and [State.store]
    preserves [mem_match] when [encode] and [encode_val] agree on the stored
    value ([store_match], which also takes [encode_match c v]).

    The encodings agree on every chunk and value ([encode_match_all]), so
    [State.store] preserves [mem_match] for every chunk and value with
    [mem_match s m] as its only premise: there is no separate premise that the
    encodings agree ([store_mem_match]). The decodings agree on every chunk
    and cell list ([decode_match_all]): on cell lists that are not all bytes
    by [decode_fragments_match]; on all-byte lists both sides read the same
    word, and [Word32.cast] agrees with [Int.sign_ext] and [Int.zero_ext]
    ([cast_i8_signed_match] and the next three) and [loadResult .bool] with
    [Val.norm_bool] ([loadResult_bool_match]), through the values of
    [BitVec.setWidth], [BitVec.toInt] and [BitVec.ofInt] in [N] and [Z]. So,
    on related states, [State.load] is [Mem.load] on every chunk, with
    [mem_match s m] as the only premise and no separate premise that the
    decodings agree ([load_match_all]).

    The arithmetic of Lean's [Int] and [Nat] is related to [Z] and [N] by the
    equations of the imported definitions, and Lean's [Nat.mod] through the
    imported theorems [Nat.mod_add_div] and [Nat.mod_lt]. *)
From Stdlib Require Import ZArith NArith Lia List.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memdata Memory.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Value.

Module L := Bridge.ImportStep.

(** * Reduction by name

    The bridge reduction tactics unfold Lean's helpers for [match]
    ([f_match_N], [f__sparseCasesOn_N]), the [casesOn] and the [recl]
    recursors of the V318 namespaces, chosen by their imported names.
    Lean numbers [match_N] and [_sparseCasesOn_N] per declaration and
    shares an identical helper with an earlier declaration, so a new
    [match] in a bridged module renumbers them; no number is written down
    here.  The tactics compute no numeral: every other constant (Lean's
    [Nat], [Int] and word functions included) stays folded.  They are
    [matcher_red] and [matcher_red_at] (below), [scalar_red] (Scalar.v),
    and [location_red] and [assign_red] (Access.v).

    [MatcherRed.run zeta extra] runs, in each focused goal, one [lazy]
    (beta, iota, and zeta when [zeta] is true) whose delta list is the
    constants [extra] and the helpers that [collect] finds: the constants
    of the goal and of the bodies of [extra] that [kind] accepts, the
    helpers of the body of every matcher found (an unfolded matcher can
    expose further helpers), and the recursor at the head of the body of
    every [casesOn] and [_sparseCasesOn_N] found. *)
From Ltac2 Require Ltac2.
Module MatcherRed.
Import Ltac2.Ltac2.

(** [p] occurs in [s] at index [i]. *)
Ltac2 at_index (p : string) (s : string) (i : int) : bool :=
  let n := String.length p in
  if Int.lt i 0 then false
  else if Int.lt (String.length s) (Int.add i n) then false
  else String.equal (String.sub s i n) p.

(** [p] occurs in [s] at an index [i] or later. *)
Ltac2 rec occurs (p : string) (s : string) (i : int) : bool :=
  if Int.lt (String.length s) (Int.add i (String.length p)) then false
  else if at_index p s i then true else occurs p s (Int.add i 1).

(** The imported name of [c] starts with [LeanCodegen_CompCert_V318_] and
    names a matcher (2), or a [casesOn], a [_sparseCasesOn_N] or a [recl]
    recursor (1); 0 otherwise. *)
Ltac2 kind (c : constant) : int :=
  match List.last_opt (Env.path (Std.ConstRef c)) with
  | Some id =>
      let s := Ident.to_string id in
      let ends p := at_index p s (Int.sub (String.length s) (String.length p)) in
      if at_index "LeanCodegen_CompCert_V318_" s 0 then
        if occurs "__sparseCasesOn_" s 0 then 1
        else if occurs "_match_" s 0 then 2
        else if ends "_casesOn" then 1
        else if ends "_recl" then 1 else 0
      else 0
  | None => 0
  end.

(** The head constant of [t] under its lambdas, if any. *)
Ltac2 rec head (t : constr) : constant option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda _ b => head b
  | Constr.Unsafe.App f _ => head f
  | Constr.Unsafe.Constant c _ => Some c
  | _ => None
  end.

(** The body of the constant [c]. *)
Ltac2 body (c : constant) : constr :=
  Std.eval_unfold [(Std.ConstRef c, Std.AllOccurrences)] (Env.instantiate (Std.ConstRef c)).

(** Add to [hits] every constant of [t] that [kind] accepts, and the
    helpers they reach: all those of a matcher's body, and the head of a
    [casesOn] or [_sparseCasesOn_N] body (its recursor); [seen] holds the
    constants already tested. *)
Ltac2 rec collect (seen : constant FSet.t ref) (hits : constant list ref) (t : constr) : unit :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Constant c _ => visit seen hits c
  | _ => Constr.Unsafe.iter (collect seen hits) t
  end
with visit (seen : constant FSet.t ref) (hits : constant list ref) (c : constant) : unit :=
  if FSet.mem c (Ref.get seen) then ()
  else
    (Ref.set seen (FSet.add c (Ref.get seen));
     let k := kind c in
     if Int.equal k 0 then ()
     else
       (Ref.set hits (c :: Ref.get hits);
        if Int.equal k 2 then collect seen hits (body c)
        else match head (body c) with Some r => visit seen hits r | None => () end)).

(** The constants [extra], and the helpers of the goal and of the bodies
    of [extra]. *)
Ltac2 helpers (extra : Std.reference list) : Std.reference list :=
  let seen := Ref.ref (FSet.empty FSet.Tags.constant_tag) in
  let hits := Ref.ref [] in
  List.iter (fun r => match r with Std.ConstRef c => collect seen hits (body c) | _ => () end) extra;
  collect seen hits (Control.goal ());
  List.append extra (List.map (fun c => Std.ConstRef c) (Ref.get hits)).

(** One [lazy] in each focused goal whose delta list is [helpers extra]. *)
Ltac2 run (zeta : bool) (extra : Std.reference list) : unit :=
  Control.enter (fun () =>
    Std.lazy {
      Std.rStrength := Std.Norm; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
      Std.rCofix := true; Std.rZeta := zeta; Std.rDelta := false; Std.rConst := helpers extra }
      { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences }).

(** [run true []]: the reduction of [scalar_red] (Scalar.v). *)
Ltac2 scalar () : unit := run true [].

(** [run false []]. *)
Ltac2 goal () : unit := run false [].

(** [run false] with the constant at the head of the term [f] (an Ltac1
    value) as [extra]. *)
Ltac2 run_at (f : Ltac1.t) : unit :=
  match Option.bind (Ltac1.to_constr f) head with
  | Some c => run false [Std.ConstRef c]
  | None => Control.zero (Tactic_failure (Some (Message.of_string "matcher_red_at: not a constant")))
  end.
End MatcherRed.

(** [MatcherRed.run false []]: unfold, with beta and iota and without
    zeta, the helpers of the V318 namespaces that [MatcherRed] finds in the
    goal (matchers, [_sparseCasesOn_N], [casesOn] and [recl] recursors, and
    the helpers their bodies expose). *)
Ltac matcher_red := ltac2:(MatcherRed.goal ()).

(** [MatcherRed.run false [f]]: unfold the constant [f] and, as
    [matcher_red] does, the helpers found in the goal and in the body of
    [f]. *)
Ltac matcher_red_at f := let t := ltac2:(g |- MatcherRed.run_at g) in t f.

Local Abbreviation LOption := L.Option_inst1.
Local Abbreviation LList := L.List_inst1.
Local Abbreviation LState := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LMemValue := L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue.
Local Abbreviation LPermission := L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission.
Local Abbreviation LPermissionKind := L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind.
Local Abbreviation LQuantity := L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity.
Local Abbreviation LChunk := L.LeanCodegen_CompCert_V318_Clight_MemoryChunk.
Local Abbreviation LBlock := L.LeanCodegen_CompCert_V318_Concrete_Block.

Local Abbreviation NAdd a b :=
  (L.HAdd_hAdd_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHAdd_inst1 Lean.Nat L.instAddNat) a b).
Local Abbreviation NMul a b :=
  (L.HMul_hMul_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHMul_inst1 Lean.Nat L.instMulNat) a b).
Local Abbreviation NSub a b :=
  (L.HSub_hSub_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHSub_inst1 Lean.Nat L.instSubNat) a b).
Local Abbreviation NMod a b :=
  (L.HMod_hMod_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHMod_inst1 Lean.Nat L.Nat_instMod) a b).
Local Abbreviation NDiv a b :=
  (L.HDiv_hDiv_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHDiv_inst1 Lean.Nat L.Nat_instDiv) a b).
Local Abbreviation IAdd a b :=
  (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd) a b).
Local Abbreviation ISub a b :=
  (L.HSub_hSub_inst7 L.Int L.Int L.Int (L.instHSub_inst1 L.Int L.Int_instSub) a b).
Local Abbreviation IMod a b :=
  (L.HMod_hMod_inst7 L.Int L.Int L.Int (L.instHMod_inst1 L.Int L.Int_instMod) a b).
Local Abbreviation IOne :=
  (L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero) (L.instOfNat (Lean.Nat_succ Lean.Nat_zero))).
Local Abbreviation decide := (L.Decidable_decide _).

(** * Lean's decisions *)

Lemma lean_eq_eq {A : Type} (a b : A) : Lean.eq a b -> a = b.
Proof. intros h. destruct h. reflexivity. Qed.

(** [ite] depends only on the Boolean of its decision. *)
Lemma ite_decide {A : Type} (c : SProp) (d : L.Decidable c) (t e : A) :
  L.ite A c d t e = if bool_of_lean (decide d) then t else e.
Proof. destruct d as [[|] r]; reflexivity. Qed.

Lemma decide_true (c : SProp) (d : L.Decidable c) : bool_of_lean (decide d) = true -> c.
Proof. destruct d as [[|] r]; cbn; intros h; [discriminate h | exact r]. Qed.

Lemma decide_false (c : SProp) (d : L.Decidable c) : bool_of_lean (decide d) = false -> L.Not c.
Proof. destruct d as [[|] r]; cbn; intros h; [exact r | discriminate h]. Qed.

(** A decision of an equality returns [true] exactly on equal arguments. *)
Lemma decide_eq_true {X : Type} (d : forall x y : X, L.Decidable (Lean.eq x y)) (x y : X) :
  bool_of_lean (decide (d x y)) = true <-> x = y.
Proof.
  split.
  - intros h. apply lean_eq_eq. exact (decide_true _ _ h).
  - intros <-. destruct (bool_of_lean (decide (d x x))) eqn:E; [reflexivity|].
    destruct (decide_false _ _ E (Lean.eq_refl x)).
Qed.

Lemma bool_of_lean_and (a b : L.Bool) :
  bool_of_lean (L.Bool_and a b) = (bool_of_lean a && bool_of_lean b)%bool.
Proof. destruct a, b; reflexivity. Qed.

Lemma decide_and (p q : SProp) (dp : L.Decidable p) (dq : L.Decidable q) :
  bool_of_lean (decide (L.instDecidableAnd p q dp dq)) =
  (bool_of_lean (decide dp) && bool_of_lean (decide dq))%bool.
Proof. apply bool_of_lean_and. Qed.

Lemma decide_bool_true (x : L.Bool) :
  bool_of_lean (decide (L.instDecidableEqBool x L.Bool_true)) = bool_of_lean x.
Proof. destruct x; reflexivity. Qed.

Lemma zle_leb (a b : Z) : proj_sumbool (zle a b) = Z.leb a b.
Proof. destruct (zle a b); cbn; symmetry; [apply Z.leb_le | apply Z.leb_gt]; lia. Qed.
Lemma zlt_ltb (a b : Z) : proj_sumbool (zlt a b) = Z.ltb a b.
Proof. destruct (zlt a b); cbn; symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia. Qed.

(** * Lean's [Nat] against [N] *)

Lemma N_of_Nat_zero : Lean.N_of_Nat Lean.Nat_zero = 0%N.
Proof. reflexivity. Qed.

Lemma N_of_Nat_hadd (a b : Lean.Nat) : Lean.N_of_Nat (NAdd a b) = (Lean.N_of_Nat a + Lean.N_of_Nat b)%N.
Proof. exact (N_of_Nat_add a b). Qed.
Lemma N_of_Nat_hmul (a b : Lean.Nat) : Lean.N_of_Nat (NMul a b) = (Lean.N_of_Nat a * Lean.N_of_Nat b)%N.
Proof. exact (N_of_Nat_mul a b). Qed.

Lemma N_of_Nat_hsub (a b : Lean.Nat) : Lean.N_of_Nat (NSub a b) = (Lean.N_of_Nat a - Lean.N_of_Nat b)%N.
Proof.
  change (NSub a b) with (L.Nat_sub a b).
  induction b as [|b IH].
  - change (L.Nat_sub a Lean.Nat_zero) with a. rewrite N_of_Nat_zero. lia.
  - change (L.Nat_sub a (Lean.Nat_succ b)) with (L.Nat_pred (L.Nat_sub a b)).
    rewrite N_of_Nat_succ. revert IH. destruct (L.Nat_sub a b) as [|n]; intros IH.
    + change (L.Nat_pred Lean.Nat_zero) with Lean.Nat_zero. rewrite N_of_Nat_zero in *. lia.
    + change (L.Nat_pred (Lean.Nat_succ n)) with n. rewrite N_of_Nat_succ in IH. lia.
Qed.

Lemma Nat_lt_N (a b : Lean.Nat) :
  L.LT_lt_inst1 Lean.Nat L.instLTNat a b -> (Lean.N_of_Nat a < Lean.N_of_Nat b)%N.
Proof.
  intros h. change (Lean.Nat_le (Lean.Nat_succ a) b) in h.
  apply Lean.Nat_le_nat_le' in h. unfold Lean.N_of_Nat.
  change (Lean.nat_of_Nat (Lean.Nat_succ a)) with (S (Lean.nat_of_Nat a)) in h. lia.
Qed.

Lemma N_Nat_lt (a b : Lean.Nat) :
  (Lean.N_of_Nat a < Lean.N_of_Nat b)%N -> L.LT_lt_inst1 Lean.Nat L.instLTNat a b.
Proof.
  intros h. change (Lean.Nat_le (Lean.Nat_succ a) b). apply Lean.nat_le_Nat_le.
  unfold Lean.N_of_Nat in h.
  change (Lean.nat_of_Nat (Lean.Nat_succ a)) with (S (Lean.nat_of_Nat a)). lia.
Qed.

(** Lean's [Nat.mod] is [N.modulo], through Lean's [Nat.mod_add_div] and [Nat.mod_lt]. *)
Lemma N_of_Nat_hmod (a b : Lean.Nat) : Lean.N_of_Nat b <> 0%N ->
  Lean.N_of_Nat (NMod a b) = (Lean.N_of_Nat a mod Lean.N_of_Nat b)%N.
Proof.
  intros hb.
  pose proof (f_equal Lean.N_of_Nat (lean_eq_eq _ _ (L.Nat_mod_add_div a b))) as E.
  rewrite N_of_Nat_hadd, N_of_Nat_hmul in E.
  assert (lt : (Lean.N_of_Nat (NMod a b) < Lean.N_of_Nat b)%N).
  { apply Nat_lt_N. apply L.Nat_mod_lt. apply N_Nat_lt.
    match goal with |- (Lean.N_of_Nat ?z < _)%N => change (Lean.N_of_Nat z) with 0%N end. lia. }
  apply (N.mod_unique _ _ (Lean.N_of_Nat (NDiv a b))); lia.
Qed.

(** * Lean's [Int] against [Z] *)

Lemma Z_of_lean_subNatNat (m n : Lean.Nat) :
  Z_of_lean (L.Int_subNatNat m n) = (Z.of_N (Lean.N_of_Nat m) - Z.of_N (Lean.N_of_Nat n))%Z.
Proof.
  unfold L.Int_subNatNat.
  pose proof (N_of_Nat_hsub n m) as E1. pose proof (N_of_Nat_hsub m n) as E2.
  revert E1. destruct (NSub n m) as [|k]; intros E1.
  - change (Z_of_lean (L.Int_ofNat (NSub m n)) = (Z.of_N (Lean.N_of_Nat m) - Z.of_N (Lean.N_of_Nat n))%Z).
    cbn [Z_of_lean]. rewrite E2. rewrite N_of_Nat_zero in E1. lia.
  - change (Z_of_lean (L.Int_negSucc k) = (Z.of_N (Lean.N_of_Nat m) - Z.of_N (Lean.N_of_Nat n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_succ in E1. lia.
Qed.

Lemma Z_of_lean_add (a b : L.Int) : Z_of_lean (IAdd a b) = (Z_of_lean a + Z_of_lean b)%Z.
Proof.
  change (IAdd a b) with (L.Int_add a b).
  destruct a as [m|m], b as [n|n].
  - change (Z_of_lean (L.Int_ofNat (NAdd m n)) = (Z_of_lean (L.Int_ofNat m) + Z_of_lean (L.Int_ofNat n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hadd. lia.
  - change (Z_of_lean (L.Int_subNatNat m (Lean.Nat_succ n)) =
      (Z_of_lean (L.Int_ofNat m) + Z_of_lean (L.Int_negSucc n))%Z).
    rewrite Z_of_lean_subNatNat. cbn [Z_of_lean]. rewrite N_of_Nat_succ. lia.
  - change (Z_of_lean (L.Int_subNatNat n (Lean.Nat_succ m)) =
      (Z_of_lean (L.Int_negSucc m) + Z_of_lean (L.Int_ofNat n))%Z).
    rewrite Z_of_lean_subNatNat. cbn [Z_of_lean]. rewrite N_of_Nat_succ. lia.
  - change (Z_of_lean (L.Int_negSucc (Lean.Nat_succ (NAdd m n))) =
      (Z_of_lean (L.Int_negSucc m) + Z_of_lean (L.Int_negSucc n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_succ, N_of_Nat_hadd. lia.
Qed.

Lemma Z_of_lean_neg (a : L.Int) : Z_of_lean (L.Int_neg a) = (- Z_of_lean a)%Z.
Proof.
  destruct a as [[|n]|n].
  - reflexivity.
  - change (Z_of_lean (L.Int_negSucc n) = (- Z_of_lean (L.Int_ofNat (Lean.Nat_succ n)))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_succ. lia.
  - change (Z_of_lean (L.Int_ofNat (Lean.Nat_succ n)) = (- Z_of_lean (L.Int_negSucc n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_succ. lia.
Qed.

Lemma Z_of_lean_sub (a b : L.Int) : Z_of_lean (ISub a b) = (Z_of_lean a - Z_of_lean b)%Z.
Proof.
  change (ISub a b) with (IAdd a (L.Int_neg b)). rewrite Z_of_lean_add, Z_of_lean_neg. lia.
Qed.

Lemma Z_of_lean_one : Z_of_lean IOne = 1%Z.
Proof. reflexivity. Qed.

Lemma Z_of_lean_succ (a : L.Int) : Z_of_lean (IAdd a IOne) = (Z_of_lean a + 1)%Z.
Proof. rewrite Z_of_lean_add. reflexivity. Qed.

Lemma Z_of_lean_toNat (a : L.Int) : Z.of_N (Lean.N_of_Nat (L.Int_toNat a)) = Z.max 0 (Z_of_lean a).
Proof.
  destruct a as [n|n]; cbn [Z_of_lean].
  - change (L.Int_toNat (L.Int_ofNat n)) with n. lia.
  - change (L.Int_toNat (L.Int_negSucc n)) with Lean.Nat_zero. rewrite N_of_Nat_zero. lia.
Qed.

(** Lean's [Int.emod] by a positive divisor is [Z.modulo]. *)
Lemma Z_of_lean_emod (a : L.Int) (k : Lean.Nat) : Lean.N_of_Nat k <> 0%N ->
  Z_of_lean (IMod a (L.Int_ofNat k)) = (Z_of_lean a mod Z.of_N (Lean.N_of_Nat k))%Z.
Proof.
  intros hk. change (IMod a (L.Int_ofNat k)) with (L.Int_emod a (L.Int_ofNat k)).
  destruct a as [m|m].
  - change (Z_of_lean (L.Int_ofNat (NMod m k)) = (Z_of_lean (L.Int_ofNat m) mod Z.of_N (Lean.N_of_Nat k))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hmod by exact hk. apply N2Z.inj_mod.
  - change (Z_of_lean (L.Int_subNatNat k (Lean.Nat_succ (NMod m k))) =
      (Z_of_lean (L.Int_negSucc m) mod Z.of_N (Lean.N_of_Nat k))%Z).
    rewrite Z_of_lean_subNatNat, N_of_Nat_succ, N_of_Nat_hmod by exact hk. cbn [Z_of_lean].
    rewrite N2Z.inj_succ, N2Z.inj_mod.
    set (M := Z.of_N (Lean.N_of_Nat m)). set (K := Z.of_N (Lean.N_of_Nat k)).
    assert (kpos : (0 < K)%Z) by (subst K; lia).
    pose proof (Z.div_mod M K ltac:(lia)) as D. pose proof (Z.mod_pos_bound M K kpos) as B.
    apply (Z.mod_unique _ _ (- (M / K) - 1)); [left; lia | nia].
Qed.

Lemma decide_le (a b : L.Int) :
  bool_of_lean (decide (L.Int_decLe a b)) = Z.leb (Z_of_lean a) (Z_of_lean b).
Proof.
  change (bool_of_lean (L.Decidable_decide (L.Int_NonNeg (ISub b a)) (L.Int_decNonneg (ISub b a)))
    = Z.leb (Z_of_lean a) (Z_of_lean b)).
  pose proof (Z_of_lean_sub b a) as E. revert E. destruct (ISub b a) as [n|n]; intros E; cbn [Z_of_lean] in E.
  - change (true = Z.leb (Z_of_lean a) (Z_of_lean b)).
    symmetry. apply Z.leb_le. lia.
  - change (false = Z.leb (Z_of_lean a) (Z_of_lean b)).
    symmetry. apply Z.leb_gt. lia.
Qed.

Lemma decide_lt (a b : L.Int) :
  bool_of_lean (decide (L.Int_decLt a b)) = Z.ltb (Z_of_lean a) (Z_of_lean b).
Proof.
  change (bool_of_lean (L.Decidable_decide _ (L.Int_decLe (IAdd a IOne) b))
    = Z.ltb (Z_of_lean a) (Z_of_lean b)).
  rewrite decide_le, Z_of_lean_succ.
  destruct (Z.ltb_spec (Z_of_lean a) (Z_of_lean b)); [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

Lemma decide_int_eq (a b : L.Int) :
  bool_of_lean (decide (L.Int_instDecidableEq a b)) = proj_sumbool (zeq (Z_of_lean a) (Z_of_lean b)).
Proof.
  destruct (zeq (Z_of_lean a) (Z_of_lean b)) as [e|n]; cbn.
  - apply (decide_eq_true L.Int_instDecidableEq). apply Z_of_lean_injective. exact e.
  - destruct (bool_of_lean (decide (L.Int_instDecidableEq a b))) eqn:E; [|reflexivity].
    apply (decide_eq_true L.Int_instDecidableEq) in E. subst b. contradiction.
Qed.

Lemma decide_positive_eq (a b : LBlock) :
  bool_of_lean (decide (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive a b)) =
  proj_sumbool (peq (positive_of_lean a) (positive_of_lean b)).
Proof.
  destruct (peq (positive_of_lean a) (positive_of_lean b)) as [e|n]; cbn.
  - apply (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive).
    apply positive_of_lean_injective. exact e.
  - destruct (bool_of_lean (decide (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive a b))) eqn:E;
      [|reflexivity].
    apply (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive) in E.
    subst b. contradiction.
Qed.

Lemma positive_of_lean_succ (p : LBlock) :
  positive_of_lean (L.LeanCodegen_CompCert_V318_FrontendHelpers_positiveSucc p) =
  Pos.succ (positive_of_lean p).
Proof.
  induction p as [|p IH|p IH]; [reflexivity | reflexivity|].
  change (L.LeanCodegen_CompCert_V318_FrontendHelpers_positiveSucc
            (L.LeanCodegen_CompCert_V318_Clight_Positive_bit1 p))
    with (L.LeanCodegen_CompCert_V318_Clight_Positive_bit0
            (L.LeanCodegen_CompCert_V318_FrontendHelpers_positiveSucc p)).
  cbn [positive_of_lean]. rewrite IH. reflexivity.
Qed.

(** * Point updates *)

Lemma updateBlock_spec {A : Type} (f : LBlock -> A) (b : LBlock) (v : A) (q : LBlock) :
  L.LeanCodegen_CompCert_V318_Concrete_Memory_updateBlock A f b v q =
  if peq (positive_of_lean q) (positive_of_lean b) then v else f q.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_updateBlock.
  rewrite ite_decide, decide_positive_eq. destruct (peq _ _); reflexivity.
Qed.

Lemma updateOffset_spec {A : Type} (f : L.Int -> A) (o : L.Int) (v : A) (q : L.Int) :
  L.LeanCodegen_CompCert_V318_Concrete_Memory_updateOffset A f o v q =
  if zeq (Z_of_lean q) (Z_of_lean o) then v else f q.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_updateOffset.
  rewrite ite_decide, decide_int_eq. destruct (zeq _ _); reflexivity.
Qed.

(** * The relation *)

Definition perm_of_lean (p : LPermission) : permission :=
  match p with
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_freeable => Freeable
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_writable => Writable
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_readable => Readable
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_nonempty => Nonempty
  end.

Definition kind_of_lean (k : LPermissionKind) : perm_kind :=
  match k with
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_maximum => Max
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current => Cur
  end.

Definition quantity_of_lean (q : LQuantity) : quantity :=
  match q with
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q32 => Q32
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q64 => Q64
  end.

(** A Lean [UInt8] as a CompCert [byte]: its unsigned value. *)
Definition byte_of_uint8 (u : L.UInt8) : byte :=
  Byte.repr (Z.of_N (Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.toBitVec1 u))))).

Definition memval_of_lean (v : LMemValue) : memval :=
  match v with
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_undefined => Undef
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_byte u => Byte (byte_of_uint8 u)
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_fragment v q n =>
      Fragment (val_of_lean v) (quantity_of_lean q) (Lean.nat_of_Nat n)
  end.

Local Abbreviation contents := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_contents.
Local Abbreviation currentPermission := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_currentPermission.
Local Abbreviation maximumPermission := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_maximumPermission.
Local Abbreviation nextBlock := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock.

(** [mem_match s m]: the Lean state [s] and the CompCert state [m] agree on
    the next block and, at every block and offset, on the cell and on the
    current and maximal permissions.  Blocks and offsets range over all of
    [positive] and [Z], since [positive_of_lean] and [Z_of_lean] are
    bijections (Types.v). *)
Definition mem_match (s : LState) (m : mem) : Prop :=
  positive_of_lean (nextBlock s) = Mem.nextblock m
  /\ (forall b o, memval_of_lean (contents s b o)
        = ZMap.get (Z_of_lean o) (PMap.get (positive_of_lean b) (Mem.mem_contents m)))
  /\ (forall b o, option_of_lean perm_of_lean (currentPermission s b o)
        = PMap.get (positive_of_lean b) (Mem.mem_access m) (Z_of_lean o) Cur)
  /\ (forall b o, option_of_lean perm_of_lean (maximumPermission s b o)
        = PMap.get (positive_of_lean b) (Mem.mem_access m) (Z_of_lean o) Max).

Lemma mem_match_mk co cu mx nb (m : mem) :
  positive_of_lean nb = Mem.nextblock m ->
  (forall b o, memval_of_lean (co b o)
     = ZMap.get (Z_of_lean o) (PMap.get (positive_of_lean b) (Mem.mem_contents m))) ->
  (forall b o, option_of_lean perm_of_lean (cu b o)
     = PMap.get (positive_of_lean b) (Mem.mem_access m) (Z_of_lean o) Cur) ->
  (forall b o, option_of_lean perm_of_lean (mx b o)
     = PMap.get (positive_of_lean b) (Mem.mem_access m) (Z_of_lean o) Max) ->
  mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mk co cu mx nb) m.
Proof. intros h1 h2 h3 h4. exact (conj h1 (conj h2 (conj h3 h4))). Qed.

(** Lean's [Memory.empty] and CompCert's [Mem.empty] are related. *)
Theorem empty_match : mem_match L.LeanCodegen_CompCert_V318_Concrete_Memory_empty Mem.empty.
Proof.
  apply mem_match_mk; [reflexivity | | |]; intros b o; cbn [Mem.mem_contents Mem.mem_access Mem.empty];
    rewrite ?PMap.gi, ?ZMap.gi; reflexivity.
Qed.

(** Results of the two sides: both fail, or both succeed with related results. *)
Definition option_match {A B : Type} (R : A -> B -> Prop) (x : LOption A) (y : option B) : Prop :=
  match x, y with
  | L.Option_none_inst1 _, None => True
  | L.Option_some_inst1 _ a, Some b => R a b
  | _, _ => False
  end.

(** * Permissions *)

Lemma implies_spec (a r : LPermission) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_implies a r) = true <->
  perm_order (perm_of_lean a) (perm_of_lean r).
Proof.
  destruct a, r; split; intros h;
    first [ reflexivity | constructor | exfalso; exact (Bool.diff_false_true h) | inversion h ].
Qed.

Lemma hasPermission_match s m k b o p : mem_match s m ->
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_hasPermission s k b o p) = true <->
  Mem.perm m (positive_of_lean b) (Z_of_lean o) (kind_of_lean k) (perm_of_lean p).
Proof.
  intros (_ & _ & Hc & Hm). unfold Mem.perm.
  assert (E : option_of_lean perm_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_permissionAt s k b o)
              = PMap.get (positive_of_lean b) (Mem.mem_access m) (Z_of_lean o) (kind_of_lean k)).
  { destruct k; [exact (Hm b o) | exact (Hc b o)]. }
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_hasPermission. rewrite <- E.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_permissionAt s k b o) as [|a].
  - change (bool_of_lean L.Bool_false = true <-> False).
    split; [intros h; exact (Bool.diff_false_true h) | intros []].
  - change (bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_implies a p) = true
            <-> perm_order (perm_of_lean a) (perm_of_lean p)).
    apply implies_spec.
Qed.

Lemma allOffsets_true (P : L.Int -> L.Bool) (lo : L.Int) (n : Lean.Nat) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_allOffsets P lo n) = true <->
  (forall z, (Z_of_lean lo <= z < Z_of_lean lo + Z.of_N (Lean.N_of_Nat n))%Z ->
     bool_of_lean (P (Z_to_lean z)) = true).
Proof.
  revert lo. induction n as [|n IH]; intros lo.
  - change (bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_allOffsets P lo Lean.Nat_zero))
      with true.
    rewrite N_of_Nat_zero. split; [intros _ z hz; lia | reflexivity].
  - change (L.LeanCodegen_CompCert_V318_Concrete_Memory_allOffsets P lo (Lean.Nat_succ n))
      with (L.Bool_and (P lo) (L.LeanCodegen_CompCert_V318_Concrete_Memory_allOffsets P (IAdd lo IOne) n)).
    rewrite bool_of_lean_and, andb_true_iff, IH, Z_of_lean_succ, N_of_Nat_succ, N2Z.inj_succ.
    split.
    + intros [h1 h2] z hz. destruct (Z.eq_dec z (Z_of_lean lo)) as [->|ne].
      * rewrite Z_to_of. exact h1.
      * apply h2. lia.
    + intros h. split.
      * rewrite <- (Z_to_of lo). apply h. lia.
      * intros z hz. apply h. lia.
Qed.

(** [State.rangePermission] decides [Mem.range_perm]. *)
Theorem rangePermission_match s m k b lo hi p : mem_match s m ->
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_rangePermission s k b lo hi p) = true <->
  Mem.range_perm m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi) (kind_of_lean k) (perm_of_lean p).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_rangePermission.
  rewrite allOffsets_true, Z_of_lean_toNat, Z_of_lean_sub. unfold Mem.range_perm. split.
  - intros h z hz. rewrite <- (Z_of_to z). apply (hasPermission_match s m k b (Z_to_lean z) p M).
    apply h. lia.
  - intros h z hz. apply (hasPermission_match s m k b (Z_to_lean z) p M). rewrite Z_of_to. apply h. lia.
Qed.

Lemma chunk_size_match (c : LChunk) :
  size_chunk (chunk_of_lean c) = Z.of_N (Lean.N_of_Nat (L.LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize c)).
Proof. destruct c; reflexivity. Qed.

Lemma chunk_size_nat_match (c : LChunk) :
  size_chunk_nat (chunk_of_lean c) = Lean.nat_of_Nat (L.LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize c).
Proof. destruct c; reflexivity. Qed.

Lemma chunk_align_match (c : LChunk) :
  align_chunk (chunk_of_lean c) = Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_chunkAlignment c).
Proof. destruct c; reflexivity. Qed.

Lemma Z_of_lean_emod_pos (a b : L.Int) : (0 < Z_of_lean b)%Z ->
  Z_of_lean (IMod a b) = (Z_of_lean a mod Z_of_lean b)%Z.
Proof. destruct b as [k|k]; cbn [Z_of_lean]; intros h; [apply Z_of_lean_emod; lia | lia]. Qed.

Lemma aligned_match (c : LChunk) (o : L.Int) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_aligned c o) = true <->
  (align_chunk (chunk_of_lean c) | Z_of_lean o)%Z.
Proof.
  pose proof (align_chunk_pos (chunk_of_lean c)) as pos.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_aligned.
  rewrite decide_int_eq, Z_of_lean_emod_pos, <- chunk_align_match by (rewrite <- chunk_align_match; lia).
  change (Z_of_lean (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero))) with 0%Z.
  rewrite <- Z.mod_divide by lia.
  destruct (zeq _ 0) as [e|n]; cbn; split; intros h; first [reflexivity | exact e | discriminate h | contradiction].
Qed.

(** [State.validAccess] decides [Mem.valid_access]. *)
Theorem validAccess_match s m c b o p : mem_match s m ->
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validAccess s c b o p) = true <->
  Mem.valid_access m (chunk_of_lean c) (positive_of_lean b) (Z_of_lean o) (perm_of_lean p).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validAccess, Mem.valid_access.
  rewrite bool_of_lean_and, andb_true_iff, (rangePermission_match s m _ _ _ _ _ M), aligned_match,
    Z_of_lean_add.
  cbn [Z_of_lean]. rewrite <- chunk_size_match. reflexivity.
Qed.

(** [State.validPointer] is [Mem.valid_pointer]. *)
Theorem validPointer_match s m b o : mem_match s m ->
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validPointer s b o) =
  Mem.valid_pointer m (positive_of_lean b) (Z_of_lean o).
Proof.
  intros M. unfold Mem.valid_pointer.
  pose proof (hasPermission_match s m L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current b o
    L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_nonempty M) as H.
  destruct (Mem.perm_dec m (positive_of_lean b) (Z_of_lean o) Cur Nonempty) as [h|h]; cbn.
  - apply H. exact h.
  - destruct (bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validPointer s b o)) eqn:E;
      [|reflexivity].
    exfalso. apply h. apply H. exact E.
Qed.

(** * Cells *)

Lemma getCells_match (f : L.Int -> LMemValue) (c : ZMap.t memval) (o : L.Int) (n : Lean.Nat) :
  (forall q, memval_of_lean (f q) = ZMap.get (Z_of_lean q) c) ->
  list_of_lean memval_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_getCells f o n) =
  Mem.getN (Lean.nat_of_Nat n) (Z_of_lean o) c.
Proof.
  intros H. revert o. induction n as [|n IH]; intros o; [reflexivity|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_getCells f o (Lean.Nat_succ n))
    with (L.List_cons_inst1 _ (f o) (L.LeanCodegen_CompCert_V318_Concrete_Memory_getCells f (IAdd o IOne) n)).
  change (Lean.nat_of_Nat (Lean.Nat_succ n)) with (S (Lean.nat_of_Nat n)).
  cbn [list_of_lean Mem.getN]. rewrite H, IH, Z_of_lean_succ. reflexivity.
Qed.

Lemma setCells_match (cells : LList LMemValue) (o : L.Int) (f : L.Int -> LMemValue) (c : ZMap.t memval) :
  (forall q, memval_of_lean (f q) = ZMap.get (Z_of_lean q) c) ->
  forall q, memval_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_setCells cells o f q) =
  ZMap.get (Z_of_lean q) (Mem.setN (list_of_lean memval_of_lean cells) (Z_of_lean o) c).
Proof.
  revert o f c. induction cells as [|x xs IH]; intros o f c H.
  - exact H.
  - change (L.LeanCodegen_CompCert_V318_Concrete_Memory_setCells (L.List_cons_inst1 _ x xs) o f)
      with (L.LeanCodegen_CompCert_V318_Concrete_Memory_setCells xs (IAdd o IOne)
              (L.LeanCodegen_CompCert_V318_Concrete_Memory_updateOffset _ f o x)).
    cbn [list_of_lean Mem.setN]. rewrite <- Z_of_lean_succ. apply IH. intros q.
    rewrite updateOffset_spec. destruct (Z.eq_dec (Z_of_lean q) (Z_of_lean o)) as [e|ne].
    + rewrite e, zeq_true, ZMap.gss. reflexivity.
    + rewrite zeq_false, ZMap.gso by exact ne. apply H.
Qed.

Lemma length_match {A B : Type} (f : A -> B) (l : LList A) :
  Z.of_N (Lean.N_of_Nat (L.List_length_inst1 _ l)) = Z.of_nat (length (list_of_lean f l)).
Proof.
  induction l as [|x xs IH]; [reflexivity|].
  change (L.List_length_inst1 _ (L.List_cons_inst1 _ x xs))
    with (NAdd (L.List_length_inst1 _ xs) (Lean.Nat_succ Lean.Nat_zero)).
  rewrite N_of_Nat_hadd, N_of_Nat_succ, N_of_Nat_zero, N2Z.inj_add, IH. cbn [list_of_lean length]. lia.
Qed.

Lemma nat_of_lean_toNat (a : L.Int) : Lean.nat_of_Nat (L.Int_toNat a) = Z.to_nat (Z_of_lean a).
Proof. pose proof (Z_of_lean_toNat a) as E. unfold Lean.N_of_Nat in E. rewrite nat_N_Z in E. lia. Qed.

(** * The operations *)

(** CompCert's Memory.v makes these opaque to tactics (its [Global Opaque]); their definitions are unfolded below. *)
Local Transparent Mem.alloc Mem.free Mem.store Mem.load Mem.storebytes Mem.loadbytes.

(** [State.allocate] and [Mem.alloc]: related states and the same block. *)
Theorem allocate_match s m lo hi : mem_match s m ->
  exists s' b,
    L.LeanCodegen_CompCert_V318_Concrete_Memory_State_allocate s lo hi = L.Prod_mk_inst3 _ _ s' b
    /\ mem_match s' (fst (Mem.alloc m (Z_of_lean lo) (Z_of_lean hi)))
    /\ positive_of_lean b = snd (Mem.alloc m (Z_of_lean lo) (Z_of_lean hi)).
Proof.
  intros (Hn & Hc & Hcur & Hmax). eexists _, _. split; [reflexivity|].
  unfold Mem.alloc. cbn [fst snd]. split; [|exact Hn].
  apply mem_match_mk; cbn [Mem.nextblock Mem.mem_contents Mem.mem_access].
  - rewrite positive_of_lean_succ, Hn. reflexivity.
  - intros q o. rewrite updateBlock_spec, PMap.gsspec, Hn.
    destruct (peq _ _); [rewrite ZMap.gi; reflexivity | apply Hc].
  - intros q o. rewrite updateBlock_spec, PMap.gsspec, Hn.
    destruct (peq _ _); [| apply Hcur].
    cbv beta. rewrite ite_decide, decide_and, decide_le, decide_lt, zle_leb, zlt_ltb.
    destruct (_ && _)%bool; reflexivity.
  - intros q o. rewrite updateBlock_spec, PMap.gsspec, Hn.
    destruct (peq _ _); [| apply Hmax].
    cbv beta. rewrite ite_decide, decide_and, decide_le, decide_lt, zle_leb, zlt_ltb.
    destruct (_ && _)%bool; reflexivity.
Qed.

Lemma clearRange_match (map : LBlock -> L.Int -> LOption LPermission) (access : PMap.t (Z -> perm_kind -> option permission))
    (k : perm_kind) b lo hi :
  (forall q o, option_of_lean perm_of_lean (map q o) = PMap.get (positive_of_lean q) access (Z_of_lean o) k) ->
  forall q o,
  option_of_lean perm_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_clearRange map b lo hi q o) =
  PMap.get (positive_of_lean q)
    (PMap.set (positive_of_lean b)
       (fun ofs k => if zle (Z_of_lean lo) ofs && zlt ofs (Z_of_lean hi) then None
                     else PMap.get (positive_of_lean b) access ofs k) access)
    (Z_of_lean o) k.
Proof.
  intros H q o. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_clearRange.
  rewrite ite_decide, decide_and, decide_and, decide_positive_eq, decide_le, decide_lt, PMap.gsspec.
  destruct (peq _ _) as [e|ne]; cbn [proj_sumbool andb].
  - rewrite zle_leb, zlt_ltb. destruct (_ && _)%bool; [reflexivity|]. rewrite <- e. apply H.
  - apply H.
Qed.

(** [State.free] and [Mem.free]: both fail, or both succeed with related states. *)
Theorem free_match s m b lo hi : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_free s b lo hi)
    (Mem.free m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi)).
Proof.
  intros M. pose proof M as (Hn & Hc & Hcur & Hmax).
  pose proof (rangePermission_match s m L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current
    b lo hi L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_freeable M) as R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_free, Mem.free.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.range_perm_dec m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi) Cur Freeable) as [r|r].
  - rewrite (proj2 R r). cbn [option_match]. unfold Mem.unchecked_free.
    apply mem_match_mk; cbn [Mem.nextblock Mem.mem_contents Mem.mem_access];
      [exact Hn | exact Hc | apply clearRange_match, Hcur | apply clearRange_match, Hmax].
  - generalize (proj1 R). destruct (bool_of_lean _); intros h;
      [exfalso; exact (r (h eq_refl)) | first [exact I | reflexivity]].
Qed.

(** [State.loadBytes] is [Mem.loadbytes]. *)
Theorem loadBytes_match s m b o n : mem_match s m ->
  option_of_lean (list_of_lean memval_of_lean) (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadBytes s b o n)
  = Mem.loadbytes m (positive_of_lean b) (Z_of_lean o) (Z_of_lean n).
Proof.
  intros M. pose proof M as (Hn & Hc & Hcur & Hmax).
  pose proof (rangePermission_match s m L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current
    b o (IAdd o n) L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_readable M) as R.
  rewrite Z_of_lean_add in R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadBytes, Mem.loadbytes.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.range_perm_dec m (positive_of_lean b) (Z_of_lean o) (Z_of_lean o + Z_of_lean n) Cur Readable)
    as [r|r].
  - rewrite (proj2 R r). cbn [option_of_lean]. f_equal.
    rewrite <- nat_of_lean_toNat. apply getCells_match. apply Hc.
  - generalize (proj1 R). destruct (bool_of_lean _); intros h;
      [exfalso; exact (r (h eq_refl)) | first [exact I | reflexivity]].
Qed.

(** [State.storeBytes] and [Mem.storebytes]: both fail, or both succeed with related states. *)
Theorem storeBytes_match s m b o cells : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_storeBytes s b o cells)
    (Mem.storebytes m (positive_of_lean b) (Z_of_lean o) (list_of_lean memval_of_lean cells)).
Proof.
  intros M. pose proof M as (Hn & Hc & Hcur & Hmax).
  pose proof (rangePermission_match s m L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current
    b o (IAdd o (L.Int_ofNat (L.List_length_inst1 _ cells)))
    L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_writable M) as R.
  rewrite Z_of_lean_add in R. cbn [Z_of_lean] in R. rewrite (length_match memval_of_lean) in R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_storeBytes, Mem.storebytes.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.range_perm_dec m (positive_of_lean b) (Z_of_lean o)
              (Z_of_lean o + Z.of_nat (length (list_of_lean memval_of_lean cells))) Cur Writable) as [r|r].
  - rewrite (proj2 R r). cbn [option_match].
    apply mem_match_mk; cbn [Mem.nextblock Mem.mem_contents Mem.mem_access]; [exact Hn | | exact Hcur | exact Hmax].
    intros q p. rewrite updateBlock_spec, PMap.gsspec.
    destruct (peq _ _); [apply setCells_match, Hc | apply Hc].
  - generalize (proj1 R). destruct (bool_of_lean _); intros h;
      [exfalso; exact (r (h eq_refl)) | first [exact I | reflexivity]].
Qed.

(** * Typed load and store, up to the value encoding *)

(** The two value encodings agree on a chunk and a value. *)
Definition encode_match (c : LChunk) (v : L.LeanCodegen_CompCert_V318_Concrete_Value) : Prop :=
  list_of_lean memval_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_encode c v) =
  encode_val (chunk_of_lean c) (val_of_lean v).

(** The two value decodings agree on a chunk, for every cell list. *)
Definition decode_match (c : LChunk) : Prop :=
  forall cells : LList LMemValue,
    val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_decode c cells) =
    decode_val (chunk_of_lean c) (list_of_lean memval_of_lean cells).

(** [State.load] and [Mem.load] read corresponding cells under the same
    condition; the Lean side returns [decode] of the cells and the CompCert
    side [decode_val] of their images. *)
Theorem load_cells_match s m c b o : mem_match s m ->
  let cells := L.LeanCodegen_CompCert_V318_Concrete_Memory_getCells (contents s b) o
                 (L.LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize c) in
  list_of_lean memval_of_lean cells =
    Mem.getN (size_chunk_nat (chunk_of_lean c)) (Z_of_lean o) (PMap.get (positive_of_lean b) (Mem.mem_contents m))
  /\ option_match
       (fun v v' => v = L.LeanCodegen_CompCert_V318_Concrete_Memory_decode c cells
                    /\ v' = decode_val (chunk_of_lean c) (list_of_lean memval_of_lean cells))
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load s c b o)
       (Mem.load (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o)).
Proof.
  intros M cells. pose proof M as (Hn & Hc & Hcur & Hmax).
  assert (G : list_of_lean memval_of_lean cells =
    Mem.getN (size_chunk_nat (chunk_of_lean c)) (Z_of_lean o) (PMap.get (positive_of_lean b) (Mem.mem_contents m))).
  { unfold cells. rewrite chunk_size_nat_match. apply getCells_match. apply Hc. }
  split; [exact G|].
  pose proof (validAccess_match s m c b o L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_readable M) as R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load, Mem.load.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.valid_access_dec m (chunk_of_lean c) (positive_of_lean b) (Z_of_lean o) Readable) as [r|r].
  - rewrite (proj2 R r). cbn [option_match]. rewrite <- G. split; reflexivity.
  - generalize (proj1 R). destruct (bool_of_lean _); intros h; [exfalso; exact (r (h eq_refl)) | exact I].
Qed.

(** [State.load] is [Mem.load] on a chunk whose decodings agree. *)
Theorem load_match s m c b o : mem_match s m -> decode_match c ->
  option_of_lean val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load s c b o) =
  Mem.load (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o).
Proof.
  intros M D. pose proof (load_cells_match s m c b o M) as H. cbv zeta in H. destruct H as [_ H]. revert H.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load s c b o) as [|v],
    (Mem.load (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o)) as [v'|];
    cbn [option_match option_of_lean]; intros H; try contradiction; try reflexivity.
  destruct H as [-> ->]. f_equal. apply D.
Qed.

(** [State.store] and [Mem.store]: both fail, or both succeed with related
    states, for a chunk and value whose encodings agree. *)
Theorem store_match s m c b o v : mem_match s m -> encode_match c v ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store s c b o v)
    (Mem.store (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o) (val_of_lean v)).
Proof.
  intros M Enc. pose proof M as (Hn & Hc & Hcur & Hmax).
  pose proof (validAccess_match s m c b o L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_writable M) as R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store, Mem.store.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.valid_access_dec m (chunk_of_lean c) (positive_of_lean b) (Z_of_lean o) Writable) as [r|r].
  - rewrite (proj2 R r). cbn [option_match].
    apply mem_match_mk; cbn [Mem.nextblock Mem.mem_contents Mem.mem_access]; [exact Hn | | exact Hcur | exact Hmax].
    intros q p. rewrite updateBlock_spec, PMap.gsspec, <- Enc.
    destruct (peq _ _); [apply setCells_match, Hc | apply Hc].
  - generalize (proj1 R). destruct (bool_of_lean _); intros h; [exfalso; exact (r (h eq_refl)) | exact I].
Qed.

(** Instances of [encode_match]: [Many32] and [Many64] on every value, and
    every chunk on the undefined value and on pointers.  The values whose
    bytes [encode_val] stores ([inj_bytes]) follow in "The byte encodings"
    ([encode_match_all]). *)
Lemma encode_match_any32 v : encode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any32 v.
Proof. destruct v; reflexivity. Qed.

Lemma encode_match_any64 v : encode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any64 v.
Proof. destruct v; reflexivity. Qed.

Lemma encode_match_undefined c : encode_match c L.LeanCodegen_CompCert_V318_Concrete_Value_undefined.
Proof. destruct c; reflexivity. Qed.

Lemma encode_match_pointer c b o :
  encode_match c (L.LeanCodegen_CompCert_V318_Concrete_Value_pointer b o).
Proof. destruct c; reflexivity. Qed.

(** * The value decoding *)

Lemma nat_of_Nat_injective (a b : Lean.Nat) : Lean.nat_of_Nat a = Lean.nat_of_Nat b -> a = b.
Proof.
  revert b. induction a as [|a IH]; intros [|b]; cbn [Lean.nat_of_Nat]; intros h;
    try discriminate h; [reflexivity|].
  injection h as h. rewrite (IH _ h). reflexivity.
Qed.

Lemma val_of_lean_injective (a b : L.LeanCodegen_CompCert_V318_Concrete_Value) :
  val_of_lean a = val_of_lean b -> a = b.
Proof. intros h. rewrite <- (val_to_of a), <- (val_to_of b), h. reflexivity. Qed.

Lemma quantity_of_lean_injective (a b : LQuantity) : quantity_of_lean a = quantity_of_lean b -> a = b.
Proof. destruct a, b; cbn; intros h; first [reflexivity | discriminate h]. Qed.

Lemma bool_eq_iff (a b : bool) : (a = true <-> b = true) -> a = b.
Proof.
  destruct a, b; intros [h1 h2]; first [reflexivity | discriminate (h1 eq_refl) | discriminate (h2 eq_refl)].
Qed.

Lemma size_quantity_match (q : LQuantity) :
  size_quantity_nat (quantity_of_lean q) =
  Lean.nat_of_Nat (L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_size q).
Proof. destruct q; reflexivity. Qed.

(** [check_value] accepts exactly the images of [injectValueRec]. *)
Lemma check_value_match (v : L.LeanCodegen_CompCert_V318_Concrete_Value) (q : LQuantity) (n : Lean.Nat)
    (cells : LList LMemValue) :
  cells = L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValueRec v q n <->
  check_value (Lean.nat_of_Nat n) (val_of_lean v) (quantity_of_lean q) (list_of_lean memval_of_lean cells) = true.
Proof.
  revert cells. induction n as [|n IH]; intros cells.
  - change (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValueRec v q Lean.Nat_zero)
      with (L.List_nil_inst1 LMemValue).
    destruct cells as [|c cells]; cbn [list_of_lean Lean.nat_of_Nat check_value];
      split; intros h; first [reflexivity | discriminate h].
  - change (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValueRec v q (Lean.Nat_succ n))
      with (L.List_cons_inst1 _ (L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_fragment v q n)
              (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValueRec v q n)).
    change (Lean.nat_of_Nat (Lean.Nat_succ n)) with (S (Lean.nat_of_Nat n)).
    destruct cells as [|c cells]; cbn [list_of_lean check_value];
      [split; intros h; discriminate h|].
    destruct c as [| u | w r m]; cbn [memval_of_lean check_value];
      [split; intros h; discriminate h | split; intros h; discriminate h |].
    rewrite !andb_true_iff, <- IH. split.
    + intros h. injection h as -> -> -> ->.
      split; [split; [split|]|];
        [apply proj_sumbool_is_true; reflexivity | apply proj_sumbool_is_true; reflexivity
        | apply Nat.eqb_refl | reflexivity].
    + intros [[[h1 h2] h3] h4].
      apply proj_sumbool_true, val_of_lean_injective in h1.
      apply proj_sumbool_true, quantity_of_lean_injective in h2.
      apply Nat.eqb_eq, nat_of_Nat_injective in h3.
      subst. reflexivity.
Qed.

(** [projectValue] is [proj_value]. *)
Theorem projectValue_match (q : LQuantity) (cells : LList LMemValue) :
  val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectValue q cells) =
  proj_value (quantity_of_lean q) (list_of_lean memval_of_lean cells).
Proof.
  destruct cells as [|c rest]; [reflexivity|].
  destruct c as [| u | v r n]; [reflexivity | reflexivity |].
  set (cells := L.List_cons_inst1 _ (L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_fragment v r n) rest).
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectValue q cells)
    with (L.ite _ (Lean.eq cells (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValue q v))
            (L.instDecidableEqList_inst1 _ L.LeanCodegen_CompCert_V318_Concrete_Memory_instDecidableEqMemValue
               cells (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValue q v))
            v L.LeanCodegen_CompCert_V318_Concrete_Value_undefined).
  change (proj_value (quantity_of_lean q) (list_of_lean memval_of_lean cells))
    with (if check_value (size_quantity_nat (quantity_of_lean q)) (val_of_lean v) (quantity_of_lean q)
               (list_of_lean memval_of_lean cells) then val_of_lean v else Vundef).
  assert (E : bool_of_lean (L.Decidable_decide _
      (L.instDecidableEqList_inst1 _ L.LeanCodegen_CompCert_V318_Concrete_Memory_instDecidableEqMemValue
         cells (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectValue q v))) =
    check_value (size_quantity_nat (quantity_of_lean q)) (val_of_lean v) (quantity_of_lean q)
      (list_of_lean memval_of_lean cells)).
  { apply bool_eq_iff. rewrite decide_eq_true, size_quantity_match. apply check_value_match. }
  rewrite ite_decide, E. destruct (check_value _ _ _ _); reflexivity.
Qed.

(** [projectBytes] succeeds exactly when [proj_bytes] does, with
    corresponding bytes. *)
Lemma projectBytes_match (cells : LList LMemValue) :
  option_match (fun bytes bl => list_of_lean byte_of_uint8 bytes = bl)
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells)
    (proj_bytes (list_of_lean memval_of_lean cells)).
Proof.
  induction cells as [|c cells IH]; [reflexivity|].
  destruct c as [| u | v q n]; [exact I | | exact I].
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes
            (L.List_cons_inst1 _ (L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_byte u) cells))
    with (L.Option_map_inst3 _ _ (L.List_cons_inst1 _ u)
            (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells)).
  cbn [list_of_lean memval_of_lean proj_bytes].
  revert IH.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells),
    (proj_bytes (list_of_lean memval_of_lean cells)); intros IH;
    first [exact IH | exact (f_equal (cons (byte_of_uint8 u)) IH)].
Qed.

(** On cells that are not all bytes, [decode] is [decode_val] for every chunk. *)
Theorem decode_fragments_match (c : LChunk) (cells : LList LMemValue) :
  proj_bytes (list_of_lean memval_of_lean cells) = None ->
  val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_decode c cells) =
  decode_val (chunk_of_lean c) (list_of_lean memval_of_lean cells).
Proof.
  intros N. pose proof (projectBytes_match cells) as P. rewrite N in P.
  unfold decode_val. rewrite N.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_decode.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells) as [|bytes];
    [|contradiction P].
  generalize (projectValue_match L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q64 cells)
    (projectValue_match L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q32 cells).
  cbn [quantity_of_lean].
  generalize (proj_value Q64 (list_of_lean memval_of_lean cells))
    (proj_value Q32 (list_of_lean memval_of_lean cells))
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectValue L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q64 cells)
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectValue L.LeanCodegen_CompCert_V318_Concrete_Memory_Quantity_q32 cells).
  intros w64 w32 p64 p32 <- <-.
  destruct c; try reflexivity; first [destruct p64; reflexivity | destruct p32; reflexivity].
Qed.

(** Instances of [decode_match]: [Many32] and [Many64]. *)
Theorem decode_match_any32 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any32.
Proof.
  intros cells. destruct (proj_bytes (list_of_lean memval_of_lean cells)) as [l|] eqn:N;
    [|apply decode_fragments_match, N].
  pose proof (projectBytes_match cells) as P. rewrite N in P.
  unfold decode_val. rewrite N. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_decode.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells); [contradiction P | reflexivity].
Qed.

Theorem decode_match_any64 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_any64.
Proof.
  intros cells. destruct (proj_bytes (list_of_lean memval_of_lean cells)) as [l|] eqn:N;
    [|apply decode_fragments_match, N].
  pose proof (projectBytes_match cells) as P. rewrite N in P.
  unfold decode_val. rewrite N. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_decode.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells); [contradiction P | reflexivity].
Qed.

(** * The byte encodings *)

(** Lean's [Nat.div] is [N.div], through Lean's [Nat.mod_add_div] and [Nat.mod_lt]. *)
Lemma N_of_Nat_hdiv (a b : Lean.Nat) : Lean.N_of_Nat b <> 0%N ->
  Lean.N_of_Nat (NDiv a b) = (Lean.N_of_Nat a / Lean.N_of_Nat b)%N.
Proof.
  intros hb.
  pose proof (f_equal Lean.N_of_Nat (lean_eq_eq _ _ (L.Nat_mod_add_div a b))) as E.
  rewrite N_of_Nat_hadd, N_of_Nat_hmul, (N_of_Nat_hmod a b hb) in E.
  pose proof (N.mod_lt (Lean.N_of_Nat a) (Lean.N_of_Nat b) hb) as lt.
  apply (N.div_unique _ _ _ (Lean.N_of_Nat a mod Lean.N_of_Nat b)); lia.
Qed.

Lemma bitvec_ofNat_val (w x : Lean.Nat) :
  Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.BitVec_ofNat w x))) = (Lean.N_of_Nat x mod 2 ^ Lean.N_of_Nat w)%N.
Proof.
  change (Lean.val _ (L.toFin _ (L.BitVec_ofNat w x))) with (NMod x (bitvec_modulus w)).
  assert (h : Lean.N_of_Nat (bitvec_modulus w) <> 0%N).
  { rewrite N_of_Nat_bitvec_modulus. apply N.pow_nonzero. discriminate. }
  rewrite (N_of_Nat_hmod _ _ h), N_of_Nat_bitvec_modulus. reflexivity.
Qed.

Lemma byte_repr_mod (x : Z) : Byte.repr (x mod 256) = Byte.repr x.
Proof. apply Byte.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Byte.modulus Byte.modulus_pos). Qed.

Lemma byte_of_uint8_ofNat (x : Lean.Nat) :
  byte_of_uint8 (L.UInt8_ofNat x) = Byte.repr (Z.of_N (Lean.N_of_Nat x)).
Proof.
  unfold byte_of_uint8, L.UInt8_ofNat. cbn [L.toBitVec1]. rewrite bitvec_ofNat_val.
  match goal with |- context [(2 ^ Lean.N_of_Nat ?w)%N] => change (Lean.N_of_Nat w) with 8%N end.
  rewrite N2Z.inj_mod. apply byte_repr_mod.
Qed.

(** The numeral [256] of Lean's [Nat]. *)
Local Abbreviation Lit256 :=
  (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_of_N 256) (L.instOfNatNat (Lean.Nat_of_N 256))).

Lemma N_of_Nat_Lit256 : Lean.N_of_Nat Lit256 = 256%N.
Proof. reflexivity. Qed.

Lemma Lit256_nonzero : Lean.N_of_Nat Lit256 <> 0%N.
Proof. rewrite N_of_Nat_Lit256. discriminate. Qed.

Lemma bytesOfNat_match (k x : Lean.Nat) :
  list_of_lean byte_of_uint8 (L.LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat k x) =
  bytes_of_int (Lean.nat_of_Nat k) (Z.of_N (Lean.N_of_Nat x)).
Proof.
  revert x. induction k as [|k IH]; intros x; [reflexivity|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat (Lean.Nat_succ k) x)
    with (L.List_cons_inst1 _ (L.UInt8_ofNat (NMod x Lit256))
            (L.LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat k (NDiv x Lit256))).
  change (Lean.nat_of_Nat (Lean.Nat_succ k)) with (S (Lean.nat_of_Nat k)).
  cbn [list_of_lean bytes_of_int]. rewrite byte_of_uint8_ofNat, IH.
  rewrite (N_of_Nat_hmod _ _ Lit256_nonzero), (N_of_Nat_hdiv _ _ Lit256_nonzero), N_of_Nat_Lit256.
  rewrite N2Z.inj_mod, N2Z.inj_div. change (Z.of_N 256) with 256%Z. rewrite byte_repr_mod. reflexivity.
Qed.

Lemma injectBytes_match (bytes : LList L.UInt8) :
  list_of_lean memval_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectBytes bytes) =
  inj_bytes (list_of_lean byte_of_uint8 bytes).
Proof.
  induction bytes as [|u bytes IH]; [reflexivity|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectBytes (L.List_cons_inst1 _ u bytes))
    with (L.List_cons_inst1 _ (L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue_byte u)
            (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectBytes bytes)).
  cbn [list_of_lean memval_of_lean]. rewrite IH. reflexivity.
Qed.

Lemma encode_bytes_match (k x : Lean.Nat) :
  list_of_lean memval_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_injectBytes
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_bytesOfNat k x)) =
  inj_bytes (encode_int (Lean.nat_of_Nat k) (Z.of_N (Lean.N_of_Nat x))).
Proof. rewrite injectBytes_match, bytesOfNat_match. reflexivity. Qed.

Lemma uint32_toNat_match (u : L.UInt32) :
  Z.of_N (Lean.N_of_Nat (L.UInt32_toNat u)) = Int.unsigned (uint32_of_lean u).
Proof.
  destruct u as [[[v h]]]. unfold uint32_of_lean. cbn [Lean.val L.toFin L.toBitVec].
  pose proof (bitvec_lt_inv _ _ h) as b.
  change (Lean.N_of_Nat _) with 32%N in b at 2.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with (2 ^ 32 - 1)%Z; lia).
  reflexivity.
Qed.

Lemma uint64_toNat_match (u : L.UInt64) :
  Z.of_N (Lean.N_of_Nat (L.UInt64_toNat u)) = Int64.unsigned (uint64_of_lean u).
Proof.
  destruct u as [[[v h]]]. unfold uint64_of_lean. cbn [Lean.val L.toFin L.toBitVec0].
  pose proof (bitvec_lt_inv _ _ h) as b.
  change (Lean.N_of_Nat _) with 64%N in b at 2.
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with (2 ^ 64 - 1)%Z; lia).
  reflexivity.
Qed.

(** [encode_match] on integers, longs and floats, for every chunk. *)
Ltac encode_bytes :=
  etransitivity; [apply encode_bytes_match|];
  rewrite ?uint32_toNat_match, ?uint64_toNat_match; reflexivity.

Lemma encode_match_int c (bits : L.UInt32) :
  encode_match c (L.LeanCodegen_CompCert_V318_Concrete_Value_int bits).
Proof.
  unfold encode_match.
  destruct c; [encode_bytes | encode_bytes | encode_bytes | encode_bytes | encode_bytes | encode_bytes
    | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity].
Qed.

Lemma encode_match_long c (bits : L.UInt64) :
  encode_match c (L.LeanCodegen_CompCert_V318_Concrete_Value_long bits).
Proof.
  unfold encode_match.
  destruct c; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | encode_bytes | reflexivity | reflexivity | reflexivity | reflexivity].
Qed.

Lemma encode_match_single c (bits : L.UInt32) :
  encode_match c (L.LeanCodegen_CompCert_V318_Concrete_Value_single bits).
Proof.
  unfold encode_match.
  destruct c; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | | reflexivity | reflexivity | reflexivity].
  etransitivity; [apply encode_bytes_match|]. rewrite uint32_toNat_match.
  transitivity (inj_bytes (encode_int 4 (Int.unsigned (Float32.to_bits (Float32.of_bits (uint32_of_lean bits))))));
    [rewrite Float32.to_of_bits; reflexivity | reflexivity].
Qed.

Lemma encode_match_float c (bits : L.UInt64) :
  encode_match c (L.LeanCodegen_CompCert_V318_Concrete_Value_float bits).
Proof.
  unfold encode_match.
  destruct c; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | | reflexivity | reflexivity].
  etransitivity; [apply encode_bytes_match|]. rewrite uint64_toNat_match.
  transitivity (inj_bytes (encode_int 8 (Int64.unsigned (Float.to_bits (Float.of_bits (uint64_of_lean bits))))));
    [rewrite Float.to_of_bits; reflexivity | reflexivity].
Qed.

(** [encode] is [encode_val] for every chunk and value. *)
Theorem encode_match_all c v : encode_match c v.
Proof.
  destruct v as [| i | l | f | s | b o];
    [exact (encode_match_undefined c) | exact (encode_match_int c i) | exact (encode_match_long c l)
    | exact (encode_match_float c f) | exact (encode_match_single c s) | exact (encode_match_pointer c b o)].
Qed.

(** [State.store] and [Mem.store]: both fail, or both succeed with related states. *)
Theorem store_mem_match s m c b o v : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store s c b o v)
    (Mem.store (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o) (val_of_lean v)).
Proof. intros M. exact (store_match s m c b o v M (encode_match_all c v)). Qed.

(** * The byte decodings *)

Lemma uint8_toNat_match (u : L.UInt8) :
  Z.of_N (Lean.N_of_Nat (L.UInt8_toNat u)) = Byte.unsigned (byte_of_uint8 u).
Proof.
  destruct u as [[[v h]]]. unfold byte_of_uint8. cbn [Lean.val L.toFin L.toBitVec1].
  pose proof (bitvec_lt_inv _ _ h) as b.
  change (Lean.N_of_Nat _) with 8%N in b at 2.
  rewrite Byte.unsigned_repr by (change Byte.max_unsigned with (2 ^ 8 - 1)%Z; lia).
  reflexivity.
Qed.

Lemma natOfBytes_match (bytes : LList L.UInt8) :
  Z.of_N (Lean.N_of_Nat (L.LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes bytes)) =
  decode_int (list_of_lean byte_of_uint8 bytes).
Proof.
  transitivity (int_of_bytes (list_of_lean byte_of_uint8 bytes)); [|reflexivity].
  induction bytes as [|u bytes IH]; [reflexivity|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes (L.List_cons_inst1 _ u bytes))
    with (NAdd (L.UInt8_toNat u) (NMul Lit256 (L.LeanCodegen_CompCert_V318_Concrete_Memory_natOfBytes bytes))).
  rewrite N_of_Nat_hadd, N_of_Nat_hmul, N_of_Nat_Lit256, N2Z.inj_add, N2Z.inj_mul, uint8_toNat_match, IH.
  cbn [list_of_lean int_of_bytes]. change (Z.of_N 256) with 256%Z. lia.
Qed.

Lemma uint32_ofNat_match (n : Lean.Nat) :
  uint32_of_lean (L.UInt32_ofNat n) = Int.repr (Z.of_N (Lean.N_of_Nat n)).
Proof.
  unfold uint32_of_lean, L.UInt32_ofNat. cbn [L.toBitVec]. rewrite bitvec_ofNat_val.
  match goal with |- context [(2 ^ Lean.N_of_Nat ?w)%N] => change (Lean.N_of_Nat w) with 32%N end.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 32)) with Int.modulus.
  apply Int.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int.modulus Int.modulus_pos).
Qed.

Lemma uint64_ofNat_match (n : Lean.Nat) :
  uint64_of_lean (L.UInt64_ofNat n) = Int64.repr (Z.of_N (Lean.N_of_Nat n)).
Proof.
  unfold uint64_of_lean, L.UInt64_ofNat. cbn [L.toBitVec0]. rewrite bitvec_ofNat_val.
  match goal with |- context [(2 ^ Lean.N_of_Nat ?w)%N] => change (Lean.N_of_Nat w) with 64%N end.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 64)) with Int64.modulus.
  apply Int64.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int64.modulus Int64.modulus_pos).
Qed.

(** Reduce [decode_match c] on [cells] to the case where every cell is a
    byte, and expose the decoded bytes on both sides. *)
Ltac decode_bytes_open cells :=
  let N := fresh "N" in let P := fresh "P" in let bl := fresh "bl" in let bytes := fresh "bytes" in
  destruct (proj_bytes (list_of_lean memval_of_lean cells)) as [bl|] eqn:N;
    [|apply decode_fragments_match, N];
  pose proof (projectBytes_match cells) as P; rewrite N in P;
  unfold decode_val; rewrite N; unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_decode;
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_projectBytes cells) as [|bytes];
    [contradiction P|];
  cbn [option_match] in P; subst bl; lazy beta iota zeta delta [chunk_of_lean];
  rewrite <- natOfBytes_match, <- ?uint32_ofNat_match.

(** [decode_bytes_open], then close the goal when both sides decode the
    bytes to the same word. *)
Ltac decode_bytes cells := decode_bytes_open cells; rewrite <- ?uint64_ofNat_match; reflexivity.

(** Instances of [decode_match]: the chunks that decode bytes without a
    sign or zero extension. *)
Theorem decode_match_int32 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int32.
Proof. intros cells. decode_bytes cells. Qed.

Theorem decode_match_int64 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64.
Proof. intros cells. decode_bytes cells. Qed.

Theorem decode_match_float32 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float32.
Proof. intros cells. decode_bytes cells. Qed.

Theorem decode_match_float64 : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float64.
Proof. intros cells. decode_bytes cells. Qed.

(** * The sign and zero extensions and [Mbool] *)

(** The value of a Lean bit vector as an [N]. *)
Definition bvn {w : Lean.Nat} (x : L.BitVec w) : N := Lean.N_of_Nat (L.BitVec_toNat w x).

(** [dite] on a decision that returns [true] takes the first branch. *)
Lemma dite_true {A : Type} (c : SProp) (d : L.Decidable c) (t : c -> A) (e : L.Not c -> A)
  (h : bool_of_lean (decide d) = true) : L.dite A c d t e = t (decide_true c d h).
Proof. revert h. destruct d as [[|] r]; intros h; [discriminate h | reflexivity]. Qed.

(** [dite] on a decision that returns [false] takes the second branch. *)
Lemma dite_false {A : Type} (c : SProp) (d : L.Decidable c) (t : c -> A) (e : L.Not c -> A)
  (h : bool_of_lean (decide d) = false) : L.dite A c d t e = e (decide_false c d h).
Proof. revert h. destruct d as [[|] r]; intros h; [reflexivity | discriminate h]. Qed.

(** [BitVec.setWidth w v x] keeps [x] when [w <= v] and reduces it modulo
    [2 ^ v] otherwise. *)
Lemma setWidth_val (w v : Lean.Nat) (x : L.BitVec w) :
  bvn (L.BitVec_setWidth w v x) =
  if N.leb (Lean.N_of_Nat w) (Lean.N_of_Nat v) then bvn x else (bvn x mod 2 ^ Lean.N_of_Nat v)%N.
Proof.
  unfold L.BitVec_setWidth.
  destruct (bool_of_lean (decide (L.Nat_decLe w v))) eqn:E.
  - rewrite (dite_true _ _ _ _ E).
    pose proof (decide_true _ _ E) as le. change (Lean.Nat_le w v) in le.
    apply Lean.Nat_le_nat_le' in le.
    replace (N.leb _ _) with true by (symmetry; apply N.leb_le; unfold Lean.N_of_Nat; lia).
    reflexivity.
  - rewrite (dite_false _ _ _ _ E).
    pose proof (decide_false _ _ E) as nle.
    replace (N.leb _ _) with false.
    + unfold bvn. change (L.BitVec_toNat v (L.BitVec_ofNat v (L.BitVec_toNat w x)))
        with (Lean.val _ (L.toFin _ (L.BitVec_ofNat v (L.BitVec_toNat w x)))).
      apply bitvec_ofNat_val.
    + symmetry. apply N.leb_gt. destruct (N.lt_ge_cases (Lean.N_of_Nat v) (Lean.N_of_Nat w)) as [lt|ge]; [exact lt|].
      assert (le : L.LE_le_inst1 Lean.Nat L.instLENat w v)
        by (change (Lean.Nat_le w v); apply Lean.nat_le_Nat_le; unfold Lean.N_of_Nat in ge; lia).
      destruct (nle le).
Qed.

(** [BitVec.toInt w x] is [x] when [2 * x < 2 ^ w] and [x - 2 ^ w]
    otherwise. *)
Lemma toInt_val (w : Lean.Nat) (x : L.BitVec w) :
  Z_of_lean (L.BitVec_toInt w x) =
  if (2 * bvn x <? 2 ^ Lean.N_of_Nat w)%N then Z.of_N (bvn x) else (Z.of_N (bvn x) - 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
Proof.
  unfold L.BitVec_toInt. rewrite ite_decide.
  change (L.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat _ _ w) with (bitvec_modulus w).
  destruct (bool_of_lean (decide (L.Nat_decLt _ _))) eqn:E.
  - pose proof (Nat_lt_N _ _ (decide_true _ _ E)) as lt.
    rewrite N_of_Nat_hmul, N_of_Nat_bitvec_modulus in lt.
    replace (N.ltb _ _) with true by (symmetry; apply N.ltb_lt; exact lt).
    reflexivity.
  - pose proof (decide_false _ _ E) as nlt.
    replace (N.ltb _ _) with false.
    + change (Z_of_lean (ISub (L.Int_ofNat (L.BitVec_toNat w x)) (L.Int_ofNat (bitvec_modulus w))) =
        (Z.of_N (bvn x) - 2 ^ Z.of_N (Lean.N_of_Nat w))%Z).
      rewrite Z_of_lean_sub. cbn [Z_of_lean]. rewrite N_of_Nat_bitvec_modulus, N2Z.inj_pow. reflexivity.
    + symmetry. apply N.ltb_ge. destruct (N.lt_ge_cases (2 * bvn x) (2 ^ Lean.N_of_Nat w)) as [lt|ge]; [|exact ge].
      assert (l : L.LT_lt_inst1 Lean.Nat L.instLTNat (NMul (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
          (L.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)))) (L.BitVec_toNat w x)) (bitvec_modulus w))
        by (apply N_Nat_lt; rewrite N_of_Nat_hmul, N_of_Nat_bitvec_modulus; exact lt).
      destruct (nlt l).
Qed.

(** [BitVec.ofInt n i] is [i] modulo [2 ^ n]. *)
Lemma ofInt_val (n : Lean.Nat) (i : L.Int) :
  Z.of_N (bvn (L.BitVec_ofInt n i)) = (Z_of_lean i mod 2 ^ Z.of_N (Lean.N_of_Nat n))%Z.
Proof.
  unfold L.BitVec_ofInt.
  change (L.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat _ _ n) with (bitvec_modulus n).
  unfold bvn. change (L.BitVec_toNat n (L.BitVec_ofNatLT n ?a ?p)) with a.
  assert (h : Lean.N_of_Nat (bitvec_modulus n) <> 0%N)
    by (rewrite N_of_Nat_bitvec_modulus; apply N.pow_nonzero; discriminate).
  rewrite Z_of_lean_toNat, Z_of_lean_emod by exact h.
  rewrite N_of_Nat_bitvec_modulus, N2Z.inj_pow.
  pose proof (Z.mod_pos_bound (Z_of_lean i) (2 ^ Z.of_N (Lean.N_of_Nat n))) as B.
  assert (P : (0 < 2 ^ Z.of_N (Lean.N_of_Nat n))%Z) by (apply Z.pow_pos_nonneg; lia).
  specialize (B P). lia.
Qed.

(** [setWidth_val] when the width shrinks. *)
Lemma setWidth_lt_val (w v : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat v < Lean.N_of_Nat w)%N ->
  bvn (L.BitVec_setWidth w v x) = (bvn x mod 2 ^ Lean.N_of_Nat v)%N.
Proof. intros h. rewrite setWidth_val. replace (N.leb _ _) with false; [reflexivity|]. symmetry. apply N.leb_gt. exact h. Qed.

(** [setWidth_val] when the width does not shrink. *)
Lemma setWidth_ge_val (w v : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat w <= Lean.N_of_Nat v)%N ->
  bvn (L.BitVec_setWidth w v x) = bvn x.
Proof. intros h. rewrite setWidth_val. replace (N.leb _ _) with true; [reflexivity|]. symmetry. apply N.leb_le. exact h. Qed.

(** Replace [Lean.N_of_Nat] of every Lean [Nat] literal in the goal by the [N]
    literal. *)
Ltac numerals :=
  repeat match goal with |- context [Lean.N_of_Nat (L.OfNat_ofNat_inst1 Lean.Nat ?n ?i)] =>
    let k := eval vm_compute in (Lean.N_of_Nat (L.OfNat_ofNat_inst1 Lean.Nat n i)) in
    change (Lean.N_of_Nat (L.OfNat_ofNat_inst1 Lean.Nat n i)) with k end.

(** The value of a bit vector of width [w] is below [2 ^ w]. *)
Lemma bvn_lt (w : Lean.Nat) (x : L.BitVec w) : (bvn x < 2 ^ Lean.N_of_Nat w)%N.
Proof. destruct x as [[v h]]. exact (bitvec_lt_inv _ _ h). Qed.

(** [Zsign_ext n] of [A], for [n] 8 and 16, is the representative of [A]
    modulo [2 ^ n] in [[-2 ^ (n - 1), 2 ^ (n - 1))]. *)
Ltac Zsign_ext_cases_tac n h m :=
  intros A;
  pose proof (Zbits.Zsign_ext_range n A ltac:(lia)) as R;
  pose proof (Zbits.eqmod_Zsign_ext n A ltac:(lia)) as [k K];
  change (two_p (n - 1)) with h in R; change (two_p n) with m in K; change (2 ^ n)%Z with m;
  pose proof (Z.div_mod A m ltac:(lia)) as D;
  pose proof (Z.mod_pos_bound A m ltac:(lia)) as B;
  destruct (Z.ltb_spec (2 * (A mod m)) m); lia.

Lemma Zsign_ext_cases_8 (A : Z) :
  Zbits.Zsign_ext 8 A = if (2 * (A mod 2 ^ 8) <? 2 ^ 8)%Z then (A mod 2 ^ 8)%Z else (A mod 2 ^ 8 - 2 ^ 8)%Z.
Proof. revert A. Zsign_ext_cases_tac 8%Z 128%Z 256%Z. Qed.

Lemma Zsign_ext_cases_16 (A : Z) :
  Zbits.Zsign_ext 16 A = if (2 * (A mod 2 ^ 16) <? 2 ^ 16)%Z then (A mod 2 ^ 16)%Z else (A mod 2 ^ 16 - 2 ^ 16)%Z.
Proof. revert A. Zsign_ext_cases_tac 16%Z 32768%Z 65536%Z. Qed.

(** [N.ltb] is [Z.ltb] of the images in [Z]. *)
Lemma N_ltb_Z (x y : N) : N.ltb x y = Z.ltb (Z.of_N x) (Z.of_N y).
Proof. destruct (N.ltb_spec x y), (Z.ltb_spec (Z.of_N x) (Z.of_N y)); lia. Qed.

(** [Int.repr] ignores a reduction modulo [2 ^ 32]. *)
Lemma repr_mod_modulus (x : Z) : Int.repr (x mod 2 ^ 32) = Int.repr x.
Proof. apply Int.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int.modulus Int.modulus_pos). Qed.

(** Unfold [Word32.cast] on a constant size and signedness down to
    [BitVec.setWidth], [BitVec.ofInt] and [BitVec.toInt], and state both
    sides through [bvn]. *)
Ltac cast_unfold u :=
  matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_Word32_cast;
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signExtend,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_zeroExtend, L.BitVec_signExtend, L.BitVec_zeroExtend, L.BitVec_truncate;
  unfold uint32_of_lean;
  change (Lean.val _ (L.toFin _ (L.toBitVec (L.UInt32_ofBitVec ?b)))) with (L.BitVec_toNat _ b);
  change (Lean.N_of_Nat (L.BitVec_toNat ?w ?b)) with (@bvn w b);
  change (Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.toBitVec u)))) with (bvn (L.UInt32_toBitVec u)).

(** Name the value [a] of [u] and bound it in [Z]. *)
Ltac cast_bound u :=
  pose proof (bvn_lt _ (L.UInt32_toBitVec u)) as B; numerals;
  set (a := bvn (L.UInt32_toBitVec u)) in *;
  assert (B' : (0 <= Z.of_N a < 4294967296)%Z)
    by (split; [lia | change 4294967296%Z with (Z.of_N (2 ^ 32)); apply N2Z.inj_lt; exact B]).

(** Prove a sign-extension instance of [Word32.cast] of width [n]
    ([z] in [Z]) with the case lemma [lemma] for [Zsign_ext n]. *)
Ltac cast_signed u n z lemma :=
  cast_unfold u;
  rewrite ofInt_val, toInt_val, setWidth_lt_val by reflexivity;
  numerals; cast_bound u;
  unfold Int.sign_ext; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia);
  rewrite lemma, N_ltb_Z, N2Z.inj_mul, N2Z.inj_mod, N2Z.inj_pow;
  change (Z.of_N 2) with 2%Z; change (Z.of_N n) with z; change (Z.of_N 32) with 32%Z;
  apply repr_mod_modulus.

(** Prove a zero-extension instance of [Word32.cast] of width [n]
    ([z] in [Z]). *)
Ltac cast_unsigned u n z :=
  cast_unfold u;
  rewrite setWidth_ge_val by (apply N.leb_le; reflexivity);
  rewrite setWidth_lt_val by reflexivity;
  numerals; cast_bound u;
  unfold Int.zero_ext; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia);
  rewrite Zbits.Zzero_ext_mod by lia; rewrite two_p_equiv, N2Z.inj_mod, N2Z.inj_pow;
  change (Z.of_N 2) with 2%Z; change (Z.of_N n) with z; reflexivity.

(** [Word32.cast] against [Int.sign_ext] and [Int.zero_ext]. *)
Lemma cast_i8_signed_match (u : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_cast L.LeanCodegen_CompCert_V318_Clight_IntSize_i8
    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed u) = Int.sign_ext 8 (uint32_of_lean u).
Proof. cast_signed u 8%N 8%Z Zsign_ext_cases_8. Qed.

Lemma cast_i16_signed_match (u : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_cast L.LeanCodegen_CompCert_V318_Clight_IntSize_i16
    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed u) = Int.sign_ext 16 (uint32_of_lean u).
Proof. cast_signed u 16%N 16%Z Zsign_ext_cases_16. Qed.

Lemma cast_i8_unsigned_match (u : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_cast L.LeanCodegen_CompCert_V318_Clight_IntSize_i8
    L.LeanCodegen_CompCert_V318_Clight_Signedness_unsigned u) = Int.zero_ext 8 (uint32_of_lean u).
Proof. cast_unsigned u 8%N 8%Z. Qed.

Lemma cast_i16_unsigned_match (u : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_cast L.LeanCodegen_CompCert_V318_Clight_IntSize_i16
    L.LeanCodegen_CompCert_V318_Clight_Signedness_unsigned u) = Int.zero_ext 16 (uint32_of_lean u).
Proof. cast_unsigned u 16%N 16%Z. Qed.

(** The decision of a disjunction is the disjunction of the decisions. *)
Lemma decide_or (p q : SProp) (dp : L.Decidable p) (dq : L.Decidable q) :
  bool_of_lean (decide (L.instDecidableOr p q dp dq)) =
  (bool_of_lean (decide dp) || bool_of_lean (decide dq))%bool.
Proof. destruct dp as [[|] rp], dq as [[|] rq]; reflexivity. Qed.

(** The decision of an equality of [UInt32] is [Int.eq] of the images. *)
Lemma decide_uint32_eq (a b : L.UInt32) :
  bool_of_lean (decide (L.instDecidableEqUInt32 a b)) = Int.eq (uint32_of_lean a) (uint32_of_lean b).
Proof.
  pose proof (Int.eq_spec (uint32_of_lean a) (uint32_of_lean b)) as S.
  destruct (Int.eq (uint32_of_lean a) (uint32_of_lean b)).
  - apply (decide_eq_true L.instDecidableEqUInt32).
    rewrite <- (uint32_to_of a), <- (uint32_to_of b), S. reflexivity.
  - destruct (bool_of_lean (decide (L.instDecidableEqUInt32 a b))) eqn:E; [|reflexivity].
    apply (decide_eq_true L.instDecidableEqUInt32) in E. subst b. contradiction.
Qed.

(** [Word32.repr i] is [Int.repr i]. *)
Lemma uint32_of_repr (i : L.Int) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_repr i) = Int.repr (Z_of_lean i).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_repr, L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_repr, uint32_of_lean.
  change (Lean.val _ (L.toFin _ (L.toBitVec (L.UInt32_ofBitVec ?b)))) with (L.BitVec_toNat _ b).
  change (Lean.N_of_Nat (L.BitVec_toNat ?w ?b)) with (@bvn w b).
  rewrite ofInt_val. numerals. change (Z.of_N 32) with 32%Z. apply repr_mod_modulus.
Qed.

(** [Word32.zero] is [Int.zero] and [Word32.one] is [Int.one]. *)
Lemma uint32_of_zero : uint32_of_lean L.LeanCodegen_CompCert_V318_Concrete_Word32_zero = Int.zero.
Proof. unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_zero. rewrite uint32_of_repr. reflexivity. Qed.

Lemma uint32_of_one : uint32_of_lean L.LeanCodegen_CompCert_V318_Concrete_Word32_one = Int.one.
Proof. unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_one. rewrite uint32_of_repr. reflexivity. Qed.

(** The test of [loadResult .bool] on a word [w] is [Val.norm_bool]. *)
Lemma bool_ite_match (w : L.UInt32) :
  val_of_lean (L.ite L.LeanCodegen_CompCert_V318_Concrete_Value
    (Lean.Or (Lean.eq w L.LeanCodegen_CompCert_V318_Concrete_Word32_zero) (Lean.eq w L.LeanCodegen_CompCert_V318_Concrete_Word32_one))
    (L.instDecidableOr _ _ (L.instDecidableEqUInt32 w L.LeanCodegen_CompCert_V318_Concrete_Word32_zero)
       (L.instDecidableEqUInt32 w L.LeanCodegen_CompCert_V318_Concrete_Word32_one))
    (L.LeanCodegen_CompCert_V318_Concrete_Value_int w) L.LeanCodegen_CompCert_V318_Concrete_Value_undefined) =
  Val.norm_bool (Vint (uint32_of_lean w)).
Proof.
  rewrite ite_decide, decide_or, !decide_uint32_eq, uint32_of_zero, uint32_of_one.
  unfold Val.norm_bool, Val.is_bool, Vtrue, Vfalse.
  generalize (Int.eq_spec (uint32_of_lean w) Int.zero) (Int.eq_spec (uint32_of_lean w) Int.one).
  destruct (Int.eq (uint32_of_lean w) Int.zero), (Int.eq (uint32_of_lean w) Int.one); intros h0 h1;
    destruct (Val.eq (Vint (uint32_of_lean w)) (Vint Int.one)), (Val.eq (Vint (uint32_of_lean w)) (Vint Int.zero)).
  all: cbn [proj_sumbool orb val_of_lean].
  all: try reflexivity; congruence.
Qed.

(** [loadResult .bool] of an integer is [Val.norm_bool] of its low byte. *)
Lemma loadResult_bool_match (u : L.UInt32) :
  val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_loadResult L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_bool
    (L.LeanCodegen_CompCert_V318_Concrete_Value_int u)) = Val.norm_bool (Vint (Int.zero_ext 8 (uint32_of_lean u))).
Proof.
  matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_Memory_loadResult.
  rewrite <- cast_i8_unsigned_match. apply bool_ite_match.
Qed.

(** Instances of [decode_match]: [Mbool], [Mint8signed], [Mint8unsigned],
    [Mint16signed] and [Mint16unsigned]. *)
Theorem decode_match_bool : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_bool.
Proof. intros cells. decode_bytes_open cells. rewrite <- loadResult_bool_match. reflexivity. Qed.

Theorem decode_match_int8signed : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Signed.
Proof. intros cells. decode_bytes_open cells. rewrite <- cast_i8_signed_match. reflexivity. Qed.

Theorem decode_match_int8unsigned : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned.
Proof. intros cells. decode_bytes_open cells. rewrite <- cast_i8_unsigned_match. reflexivity. Qed.

Theorem decode_match_int16signed : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Signed.
Proof. intros cells. decode_bytes_open cells. rewrite <- cast_i16_signed_match. reflexivity. Qed.

Theorem decode_match_int16unsigned : decode_match L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Unsigned.
Proof. intros cells. decode_bytes_open cells. rewrite <- cast_i16_unsigned_match. reflexivity. Qed.

(** The two value decodings agree on every chunk. *)
Theorem decode_match_all (c : LChunk) : decode_match c.
Proof.
  destruct c; first [exact decode_match_bool | exact decode_match_int8signed | exact decode_match_int8unsigned
    | exact decode_match_int16signed | exact decode_match_int16unsigned | exact decode_match_int32
    | exact decode_match_int64 | exact decode_match_float32 | exact decode_match_float64
    | exact decode_match_any32 | exact decode_match_any64].
Qed.

(** [State.load] is [Mem.load] on every chunk. *)
Theorem load_match_all s m c b o : mem_match s m ->
  option_of_lean val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load s c b o) =
  Mem.load (chunk_of_lean c) m (positive_of_lean b) (Z_of_lean o).
Proof. intros M. exact (load_match s m c b o M (decode_match_all c)). Qed.
