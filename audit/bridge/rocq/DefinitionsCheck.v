(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The initializer check at the global environment

    [definitions_check ge defs] decides the two premises of CompCert's [Genv.init_mem_exists]
    at every global variable of [defs]: its initializer is aligned from offset [0]
    ([init_data_list_aligned_b]) and every [Init_addrof] in it names a symbol that
    [Genv.find_symbol ge] binds ([addrof_check]).  audit/bridge/entry/EntryInitialState.v proves [Genv.init_mem] with [ClightEq.globals_init_b], which asks for membership in the
    definitions' names instead of a binding in the global environment.

    [definitions_check_iff]: at the global environment of every Clight program the two checks
    agree ([addrof_check_iff]: [addrof_check] holds at an [Init_addrof x o] exactly when
    [Genv.find_symbol ge x] is [Some]; CompCert's [Genv.find_symbol_exists] and
    [Genv.find_symbol_inversion] relate the binding to the names).  So the deleted statements are
    corollaries: [init_mem_of_definitions_check] here (the deleted lemma's statement, at every
    Clight program) from ClightEq's [init_mem_of_globals_init_b], and [entry_definitions_check]
    in EntryInitialState.v from its [globals_init_b] fact.
    audit/bridge/entry/run.sh compiles this file after ClightEq.v;
    compose/run.sh does not load it. *)

From compcert Require Import Coqlib AST Globalenvs Ctypes Clight.
Require Import ClightEq.

Definition addrof_check (ge : Genv.t Clight.fundef type) (i : init_data) : bool :=
  match i with
  | Init_addrof symbol _ =>
      match Genv.find_symbol ge symbol with Some _ => true | None => false end
  | _ => true
  end.

Definition definitions_check (ge : Genv.t Clight.fundef type)
    (defs : list (ident * globdef Clight.fundef type)) : bool :=
  forallb
    (fun d =>
      match snd d with
      | Gvar v => init_data_list_aligned_b 0%Z (gvar_init v) && forallb (addrof_check ge) (gvar_init v)
      | Gfun _ => true
      end)
    defs.

Lemma addrof_check_iff (ge : Genv.t Clight.fundef type) x o :
  addrof_check ge (Init_addrof x o) = true <-> exists b, Genv.find_symbol ge x = Some b.
Proof.
  cbv beta iota delta [addrof_check].
  destruct (Genv.find_symbol ge x) as [b|].
  - split; [intros _; exists b; reflexivity | intros _; reflexivity].
  - split; [intros E; cbv beta iota in E; discriminate E | intros (b & E); discriminate E].
Qed.

(** At the global environment of every Clight program, [definitions_check] is
    [ClightEq.globals_init_b]. *)
Theorem definitions_check_iff (p : Clight.program) :
  definitions_check (Genv.globalenv (Ctypes.program_of_program p))
    (AST.prog_defs (Ctypes.program_of_program p)) = true <->
  globals_init_b (AST.prog_defs (Ctypes.program_of_program p)) = true.
Proof.
  unfold definitions_check, globals_init_b. split; intros H.
  - rewrite forallb_forall in H |- *. intros [id g] Hd. specialize (H (id, g) Hd).
    destruct g as [f|v]; cbn [snd] in H |- *; [reflexivity|].
    apply andb_prop in H. destruct H as [Ha Hs]. rewrite Ha. cbn [andb].
    unfold init_data_symbols_b. rewrite forallb_forall in Hs |- *. intros i Hi. specialize (Hs i Hi).
    destruct i as [n|n|n|n|n|n|n|x o]; try reflexivity.
    cbv beta iota.
    apply addrof_check_iff in Hs. destruct Hs as [b Hb].
    apply existsb_exists. exists x. split; [|apply Pos.eqb_refl].
    first [ exact (Genv.find_symbol_inversion _ _ _ Hb)
          | exact (Genv.find_symbol_inversion _ _ Hb)
          | eapply Genv.find_symbol_inversion; exact Hb ].
  - rewrite forallb_forall in H |- *. intros [id g] Hd. specialize (H (id, g) Hd).
    destruct g as [f|v]; cbn [snd] in H |- *; [reflexivity|].
    apply andb_prop in H. destruct H as [Ha Hs]. rewrite Ha. cbn [andb].
    unfold init_data_symbols_b in Hs. rewrite forallb_forall in Hs |- *. intros i Hi. specialize (Hs i Hi).
    destruct i as [n|n|n|n|n|n|n|x o]; try reflexivity.
    cbv beta iota in Hs.
    apply existsb_exists in Hs. destruct Hs as (y & Iy & E).
    apply Pos.eqb_eq in E. subst y.
    apply in_map_iff in Iy. destruct Iy as ([y g] & Ey & Ig). cbn [fst] in Ey. subst y.
    destruct (Genv.find_symbol_exists _ _ _ Ig) as [b Hb].
    apply (proj2 (addrof_check_iff _ x o)). exists b. exact Hb.
Qed.

(** [Genv.init_mem] succeeds at every Clight program whose definitions pass
    [definitions_check] at its global environment. *)
Lemma init_mem_of_definitions_check :
  forall p : Clight.program,
    definitions_check (Genv.globalenv (Ctypes.program_of_program p))
      (AST.prog_defs (Ctypes.program_of_program p)) = true ->
    exists m0, Genv.init_mem (Ctypes.program_of_program p) = Some m0.
Proof.
  intros p H. exact (init_mem_of_globals_init_b (Ctypes.program_of_program p) (proj1 (definitions_check_iff p) H)).
Qed.
