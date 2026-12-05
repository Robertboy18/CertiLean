(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * T3's external calls: CompCert's injection property, proved for its builtins

  T3's simulation form relates the states of two Clight
  programs by a memory injection [f]; at each external call it needs the call of the target to
  match the call of the source through [f].  This file states that property as CompCert does
  and splits the external functions into the two kinds that differ in what is known of them:

  - [inject_at sem]: CompCert's [ec_mem_inject] field (common/Events.v) for the semantics [sem],
    word for word.  Its premise on the two symbol environments is CompCert's
    [Events.symbols_inject f ge1 ge2] (Events.v:450): the same public symbols, displacement 0 on
    every block that carries a symbol and the symbol at its image, every public symbol mapped
    (at displacement 0), and the same volatility of mapped blocks.  (A weaker premise that asks
    neither for displacement 0 nor for the public symbols to be mapped is false:
    rocq/InjectCounter.v proves both counterexamples.)
  - [interpreted ef]: [ef] is a builtin whose semantics CompCert defines: every external
    function but [EF_external], [EF_inline_asm], and an [EF_builtin] or [EF_runtime] whose name
    and signature [Builtins.lookup_builtin_function] does not know (those three call CompCert's
    two parameters [external_functions_sem] and [inline_assembly_sem]).
  - [builtin_inject]: for every interpreted [ef], [inject_at (external_call ef)], proved from
    CompCert's own lemmas of each builtin ([volatile_load_ok], ..., [known_builtin_ok]), not
    from CompCert's axioms [external_functions_properties] and [inline_assembly_properties].
  - [ext_inject]: the premise that stays, ONLY for the external functions that are not
    interpreted: the uninterpreted runtime externals (lean.h's functions are [EF_external]).
    It is what CompCert's axiom [external_functions_properties] asserts of them (its
    [ec_mem_inject] field), kept as a premise here, never as an axiom.
  - [call_inject]: both together, for every external function.

  Everything holds for every external function, every symbol environment, injection and
  memory: nothing here is about one program. *)

From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Events Builtins.

(** CompCert's [ec_mem_inject] (common/Events.v, record [extcall_properties]) for [sem]. *)
Definition inject_at (sem : extcall_sem) : Prop :=
  forall ge1 ge2 vargs m1 t vres m2 f m1' vargs',
  symbols_inject f ge1 ge2 ->
  sem ge1 vargs m1 t vres m2 ->
  Mem.inject f m1 m1' ->
  Val.inject_list f vargs vargs' ->
  exists f' vres' m2',
     sem ge2 vargs' m1' t vres' m2'
  /\ Val.inject f' vres vres'
  /\ Mem.inject f' m2 m2'
  /\ Mem.unchanged_on (loc_unmapped f) m1 m2
  /\ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
  /\ inject_incr f f'
  /\ inject_separated f f' m1 m1'.

(** The external functions whose semantics CompCert defines (its builtins). *)
Definition interpreted (ef : external_function) : bool :=
  match ef with
  | EF_external _ _ | EF_inline_asm _ _ _ => false
  | EF_builtin name sg | EF_runtime name sg =>
      match lookup_builtin_function name sg with Some _ => true | None => false end
  | _ => true
  end.

(** The builtins meet CompCert's injection property, from CompCert's lemma of each one. *)
Theorem builtin_inject ef : interpreted ef = true -> inject_at (external_call ef).
Proof.
  destruct ef; cbn [interpreted]; intros H; try discriminate; unfold external_call;
    try (unfold builtin_or_external_sem;
         destruct (lookup_builtin_function name sg) as [bf|]; [|discriminate];
         exact (ec_mem_inject (known_builtin_ok bf))).
  - exact (ec_mem_inject (volatile_load_ok chunk)).
  - exact (ec_mem_inject (volatile_store_ok chunk)).
  - exact (ec_mem_inject extcall_malloc_ok).
  - exact (ec_mem_inject extcall_free_ok).
  - exact (ec_mem_inject (extcall_memcpy_ok sz al)).
  - exact (ec_mem_inject (extcall_annot_ok text targs)).
  - exact (ec_mem_inject (extcall_annot_val_ok text targ)).
  - exact (ec_mem_inject (extcall_debug_ok targs)).
Qed.

(** The premise on the external functions that are not interpreted (CompCert's two
    parameters): the injection property of the uninterpreted runtime externals. *)
Definition ext_inject : Prop :=
  forall ef, interpreted ef = false -> inject_at (external_call ef).

(** Every external function, from the premise on the uninterpreted ones and [builtin_inject]. *)
Theorem call_inject : ext_inject -> forall ef, inject_at (external_call ef).
Proof.
  intros X ef. destruct (interpreted ef) eqn:I; [exact (builtin_inject ef I) | exact (X ef I)].
Qed.
