(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit lemmas for the local allocation of a generated function:
  [alloc_variables] from the empty environment, [function_entry1] and its
  memory laws, the availability of local stores, and the assignment laws of
  automatic array elements. BoxedArgumentSemantics.v builds on these lemmas.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

Require Import Coqlib.
From Coq Require Import Psatz.
Require Import Maps.
Require Import Integers.
Require Import AST.
Require Import Values.
Require Import Memory.
Require Import Ctypes.
Require Import Cop.
Require Import Clight.
Require Import SimplLocalsproof.
Require Import ClightAccessSemantics.

Open Scope Z_scope.

(**
  Starting from CompCert's empty local environment, distinct identifiers
  allocated by [alloc_variables] receive distinct memory blocks.
*)
Lemma lean_alloc_variables_empty_injective:
  forall (ge: genv)
         (id1 id2: ident) (b1 b2: block) (ty1 ty2: type)
         (m m': mem) (vars: list (ident * type)) (e': env),
  alloc_variables ge empty_env m vars e' m' ->
  e' ! id1 = Some (b1, ty1) ->
  e' ! id2 = Some (b2, ty2) ->
  id1 <> id2 ->
  b1 <> b2.
Proof.
  intros ge id1 id2 b1 b2 ty1 ty2 m m' vars e'
    Halloc Hlookup1 Hlookup2 Hidentifiers.
  eapply
    (alloc_variables_injective ge id1 b1 ty1 id2 b2 ty2
      empty_env m vars e' m' Halloc).
  - intros Hempty1 _ _.
    unfold empty_env in Hempty1.
    rewrite PTree.gempty in Hempty1.
    discriminate.
  - intros id b ty Hempty.
    unfold empty_env in Hempty.
    rewrite PTree.gempty in Hempty.
    discriminate.
  - exact Hlookup1.
  - exact Hlookup2.
  - exact Hidentifiers.
Qed.

(**
  The distinct-local-block fact is available directly from a
  [function_entry1] derivation.
*)
Lemma lean_function_entry1_local_blocks_injective:
  forall (ge: genv) (f: function) (arguments: list val)
         (call_memory entry_memory: mem)
         (locals: env) (temps: temp_env)
         (id1 id2: ident) (b1 b2: block) (ty1 ty2: type),
  function_entry1 ge f arguments call_memory
    locals temps entry_memory ->
  locals ! id1 = Some (b1, ty1) ->
  locals ! id2 = Some (b2, ty2) ->
  id1 <> id2 ->
  b1 <> b2.
Proof.
  intros ge f arguments call_memory entry_memory locals temps
    id1 id2 b1 b2 ty1 ty2 Hentry Hlookup1 Hlookup2 Hidentifiers.
  inv Hentry.
  eapply lean_alloc_variables_empty_injective; eauto.
Qed.

(**
  Every block valid in the call memory is distinct from each automatic local
  block freshly allocated by [function_entry1].
*)
Lemma lean_function_entry1_preexisting_block_distinct_from_local:
  forall (ge: genv) (f: function) (arguments: list val)
         (call_memory entry_memory: mem)
         (locals: env) (temps: temp_env)
         (existing_block local_block: block)
         (identifier: ident) (ty: type),
  function_entry1 ge f arguments call_memory
    locals temps entry_memory ->
  Mem.valid_block call_memory existing_block ->
  locals ! identifier = Some (local_block, ty) ->
  local_block <> existing_block.
Proof.
  intros ge f arguments call_memory entry_memory locals temps
    existing_block local_block identifier ty
    Hentry Hvalid Hlookup.
  inv Hentry.
  assert (Hfresh: Ple (Mem.nextblock call_memory) local_block).
  {
    match goal with
    | Halloc: alloc_variables _ _ _ _ _ _ |- _ =>
        pose proof
          (alloc_variables_range _ _ _ _ _ _ _ _ _ Halloc Hlookup)
          as Hrange;
        destruct Hrange as [Hempty | [Hrange _]]
    end.
    - unfold empty_env in Hempty.
      rewrite PTree.gempty in Hempty.
      discriminate.
    - exact Hrange.
  }
  unfold Mem.valid_block in Hvalid.
  red.
  intro Hequal.
  subst local_block.
  unfold block in *.
  extlia.
Qed.

(** A by-value chunk has exactly the size of its source type. *)
Lemma lean_sizeof_by_value_eq:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk),
  access_mode ty = By_value chunk ->
  size_chunk chunk = sizeof cenv ty.
Proof.
  unfold access_mode.
  intros cenv ty chunk Hmode.
  destruct ty; try destruct i; try destruct s; try destruct f;
    inv Hmode; auto;
    unfold Mptr; simpl; destruct Archi.ptr64; auto.
Qed.

(** By-value chunks fit in their source type for every composite environment. *)
Lemma lean_sizeof_by_value:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk),
  access_mode ty = By_value chunk ->
  size_chunk chunk <= sizeof cenv ty.
Proof.
  intros.
  rewrite <- (lean_sizeof_by_value_eq cenv ty chunk H).
  lia.
Qed.

(** Every by-value source type occupies at most eight bytes. *)
Lemma lean_sizeof_by_value_upper_bound:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk),
  access_mode ty = By_value chunk ->
  sizeof cenv ty <= 8.
Proof.
  intros cenv ty chunk Hmode.
  rewrite <- (lean_sizeof_by_value_eq cenv ty chunk Hmode).
  destruct chunk; simpl; lia.
Qed.

(**
  Every generated signed-[int] array index denotes its unwrapped scaled byte
  offset on the pinned LP64 target.
*)
Lemma lean_automatic_array_element_offset_unsigned:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk)
         (index: Z),
  Archi.ptr64 = true ->
  access_mode ty = By_value chunk ->
  0 <= index < 2 ^ 31 ->
  Ptrofs.unsigned
    (lean_automatic_array_element_offset cenv ty index) =
  sizeof cenv ty * index.
Proof.
  intros cenv ty chunk index Hptr64 Hmode Hindex.
  unfold lean_automatic_array_element_offset.
  rewrite Ptrofs.add_zero_l.
  apply Ptrofs.unsigned_repr.
  split.
  - generalize (sizeof_pos cenv ty).
    nia.
  - generalize (lean_sizeof_by_value_upper_bound cenv ty chunk Hmode).
    unfold Ptrofs.max_unsigned.
    rewrite (Ptrofs.modulus_eq64 Hptr64).
    unfold Int64.modulus, Int64.wordsize, Wordsize_64.wordsize,
      two_power_nat.
    simpl.
    nia.
Qed.

(**
  Allocation preserves writable scalar storage for every by-value binding
  already present in the local environment, and establishes it for every
  newly allocated by-value binding.
*)
Lemma lean_alloc_variables_preserve_by_value_access:
  forall (ge: genv) (e: env) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem),
  alloc_variables ge e m vars e' m' ->
  (forall id b ty chunk,
    e ! id = Some (b, ty) ->
    access_mode ty = By_value chunk ->
    Mem.valid_access m chunk b 0 Freeable) ->
  forall id b ty chunk,
    e' ! id = Some (b, ty) ->
    access_mode ty = By_value chunk ->
    Mem.valid_access m' chunk b 0 Freeable.
Proof.
  intros ge e m vars e' m' Halloc.
  induction Halloc; intros Hinitial lookup_id lookup_block lookup_ty
    lookup_chunk Hlookup Hmode.
  - eapply Hinitial; eauto.
  - eapply IHHalloc.
    + intros id0 b0 ty0 chunk0 Hset Haccess.
      rewrite PTree.gsspec in Hset.
      destruct (peq id0 id).
      * subst id0.
        inv Hset.
        eapply Mem.valid_access_alloc_same; eauto.
        -- lia.
        -- rewrite Z.add_0_l.
           eapply lean_sizeof_by_value; eauto.
        -- apply Z.divide_0_r.
      * eapply Mem.valid_access_alloc_other; eauto.
    + exact Hlookup.
    + exact Hmode.
Qed.

(**
  In particular, every by-value binding produced from CompCert's empty local
  environment has writable storage in the final allocation memory.
*)
Lemma lean_alloc_variables_empty_by_value_access:
  forall (ge: genv) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem)
         (id: ident) (b: block) (ty: type) (chunk: memory_chunk),
  alloc_variables ge empty_env m vars e' m' ->
  e' ! id = Some (b, ty) ->
  access_mode ty = By_value chunk ->
  Mem.valid_access m' chunk b 0 Freeable.
Proof.
  intros ge m vars e' m' id b ty chunk Halloc Hlookup Hmode.
  eapply lean_alloc_variables_preserve_by_value_access; eauto.
  intros initial_id initial_block initial_ty initial_chunk Hempty.
  unfold empty_env in Hempty.
  rewrite PTree.gempty in Hempty.
  discriminate.
Qed.

(**
  Allocation preserves writable element storage for every automatic array
  already present in the local environment, and establishes it for each
  newly allocated automatic array.
*)
Lemma lean_alloc_variables_preserve_automatic_array_element_access:
  forall (ge: genv) (e: env) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem),
  alloc_variables ge e m vars e' m' ->
  (forall identifier destination element_ty length attribute chunk index,
    e ! identifier =
      Some (destination, Tarray element_ty length attribute) ->
    access_mode element_ty = By_value chunk ->
    0 <= index < length ->
    index < 2 ^ 31 ->
    Mem.valid_access m chunk destination
      (sizeof ge element_ty * index) Freeable) ->
  forall identifier destination element_ty length attribute chunk index,
    e' ! identifier =
      Some (destination, Tarray element_ty length attribute) ->
    access_mode element_ty = By_value chunk ->
    0 <= index < length ->
    index < 2 ^ 31 ->
    Mem.valid_access m' chunk destination
      (sizeof ge element_ty * index) Freeable.
Proof.
  intros ge e m vars e' m' Halloc.
  induction Halloc;
    intros Hinitial identifier destination element_ty length attribute
      chunk index Hlookup Hmode Hinside Hsigned.
  - eapply Hinitial; eauto.
  - eapply IHHalloc.
    + intros identifier0 destination0 element_ty0 length0 attribute0
        chunk0 index0 Hset Haccess Hinside0 Hsigned0.
      rewrite PTree.gsspec in Hset.
      destruct (peq identifier0 id).
      * subst identifier0.
        inv Hset.
        eapply Mem.valid_access_alloc_same; eauto.
        -- generalize (sizeof_pos ge element_ty0).
           nia.
        -- simpl.
           rewrite Z.max_r by lia.
           rewrite
             (lean_sizeof_by_value_eq ge element_ty0 chunk0 Haccess).
           assert (Hsizepos: 0 < sizeof ge element_ty0).
           {
             pose proof (size_chunk_pos chunk0) as Hchunkpos.
             rewrite
               (lean_sizeof_by_value_eq ge element_ty0 chunk0 Haccess)
               in Hchunkpos.
             lia.
           }
           nia.
        -- rewrite <-
             (lean_sizeof_by_value_eq ge element_ty0 chunk0 Haccess).
           destruct (align_size_chunk_divides chunk0)
             as [factor Hfactor].
           exists (factor * index0).
           rewrite Hfactor.
           ring.
      * eapply Mem.valid_access_alloc_other; eauto.
    + exact Hlookup.
    + exact Hmode.
    + exact Hinside.
    + exact Hsigned.
Qed.

(**
  Every element represented by a generated signed-[int] subscript has
  writable storage after allocation from CompCert's empty local environment.
*)
Lemma lean_alloc_variables_empty_automatic_array_element_access:
  forall (ge: genv) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem)
         (identifier: ident) (destination: block)
         (element_ty: type) (length: Z) (attribute: attr)
         (chunk: memory_chunk) (index: Z),
  alloc_variables ge empty_env m vars e' m' ->
  e' ! identifier =
    Some (destination, Tarray element_ty length attribute) ->
  access_mode element_ty = By_value chunk ->
  0 <= index < length ->
  index < 2 ^ 31 ->
  Mem.valid_access m' chunk destination
    (sizeof ge element_ty * index) Freeable.
Proof.
  intros ge m vars e' m' identifier destination element_ty length
    attribute chunk index Halloc Hlookup Hmode Hinside Hsigned.
  eapply
    lean_alloc_variables_preserve_automatic_array_element_access;
    eauto.
  intros initial_identifier initial_destination initial_element_ty
    initial_length initial_attribute initial_chunk initial_index Hempty.
  unfold empty_env in Hempty.
  rewrite PTree.gempty in Hempty.
  discriminate.
Qed.

(**
  Every by-value local in an environment admits a concrete full-width
  assignment in the current memory.
*)
Definition by_value_local_store_available
    (cenv: composite_env) (e: env) (m: mem) : Prop :=
  forall (identifier: ident) (destination: block)
         (ty: type) (chunk: memory_chunk) (value: val),
  e ! identifier = Some (destination, ty) ->
  access_mode ty = By_value chunk ->
  exists stored_memory,
    assign_loc cenv ty
      m destination Ptrofs.zero Full value stored_memory.

(**
  Every representable in-bounds element of an automatic array admits a
  concrete full-width assignment in the current memory.
*)
Definition automatic_array_element_store_available
    (cenv: composite_env) (e: env) (m: mem) : Prop :=
  forall (identifier: ident) (destination: block)
         (element_ty: type) (length: Z) (attribute: attr)
         (chunk: memory_chunk) (index: Z) (value: val),
  e ! identifier =
    Some (destination, Tarray element_ty length attribute) ->
  access_mode element_ty = By_value chunk ->
  0 <= index < length ->
  index < 2 ^ 31 ->
  exists stored_memory,
    assign_loc cenv element_ty m destination
      (lean_automatic_array_element_offset cenv element_ty index)
      Full value stored_memory.

(**
  The complete writable-storage invariant mirrored by Lean's
  [ClightSemantics.ByValueLocalStoreAvailable].
*)
Record by_value_local_stores_available
    (cenv: composite_env) (e: env) (m: mem) : Prop := {
  scalar_local_store_available:
    by_value_local_store_available cenv e m;
  array_element_store_available:
    automatic_array_element_store_available cenv e m
}.

(**
  Allocation from CompCert's empty local environment establishes assignment
  availability for every by-value local.
*)
Lemma lean_alloc_variables_empty_scalar_local_stores_available:
  forall (ge: genv) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem),
  alloc_variables ge empty_env m vars e' m' ->
  by_value_local_store_available (genv_cenv ge) e' m'.
Proof.
  intros ge m vars e' m' Halloc.
  red.
  intros identifier destination ty chunk value Hlookup Hmode.
  assert (Hfreeable:
    Mem.valid_access m' chunk destination 0 Freeable).
  {
    eapply lean_alloc_variables_empty_by_value_access; eauto.
  }
  assert (Hwritable:
    Mem.valid_access m' chunk destination 0 Writable).
  {
    eapply Mem.valid_access_freeable_any; eauto.
  }
  destruct
    (Mem.valid_access_store m' chunk destination 0 value Hwritable)
    as [stored_memory Hstore].
  exists stored_memory.
  eapply assign_loc_value with (chunk := chunk).
  - exact Hmode.
  - apply lean_storev_of_store.
    rewrite Ptrofs.unsigned_zero.
    exact Hstore.
Qed.

(**
  Allocation from CompCert's empty local environment establishes assignment
  availability for every representable automatic-array element.
*)
Lemma lean_alloc_variables_empty_automatic_array_element_stores_available:
  forall (ge: genv) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem),
  Archi.ptr64 = true ->
  alloc_variables ge empty_env m vars e' m' ->
  automatic_array_element_store_available (genv_cenv ge) e' m'.
Proof.
  intros ge m vars e' m' Hptr64 Halloc.
  red.
  intros identifier destination element_ty length attribute chunk index
    value Hlookup Hmode Hinside Hsigned.
  assert (Hfreeable:
    Mem.valid_access m' chunk destination
      (sizeof ge element_ty * index) Freeable).
  {
    eapply
      lean_alloc_variables_empty_automatic_array_element_access;
      eauto.
  }
  assert (Hwritable:
    Mem.valid_access m' chunk destination
      (sizeof ge element_ty * index) Writable).
  {
    eapply Mem.valid_access_freeable_any; eauto.
  }
  destruct
    (Mem.valid_access_store m' chunk destination
      (sizeof ge element_ty * index) value Hwritable)
    as [stored_memory Hstore].
  exists stored_memory.
  eapply assign_loc_value with (chunk := chunk).
  - exact Hmode.
  - apply lean_storev_of_store.
    rewrite
      (lean_automatic_array_element_offset_unsigned
        (genv_cenv ge) element_ty chunk index Hptr64 Hmode).
    + exact Hstore.
    + lia.
Qed.

(**
  Allocation establishes the complete scalar-and-array writable-storage
  invariant consumed by generated function-entry proofs.
*)
Lemma lean_alloc_variables_empty_by_value_local_stores_available:
  forall (ge: genv) (m: mem)
         (vars: list (ident * type)) (e': env) (m': mem),
  Archi.ptr64 = true ->
  alloc_variables ge empty_env m vars e' m' ->
  by_value_local_stores_available (genv_cenv ge) e' m'.
Proof.
  intros ge m vars e' m' Hptr64 Halloc.
  constructor.
  - eapply lean_alloc_variables_empty_scalar_local_stores_available;
      eauto.
  - eapply
      lean_alloc_variables_empty_automatic_array_element_stores_available;
      eauto.
Qed.

(** CompCert's local-block allocator is a total function. *)
Lemma lean_local_allocator_total:
  forall (m: mem) (size: Z),
  exists (allocated_memory: mem) (allocated_block: block),
    Mem.alloc m 0 size = (allocated_memory, allocated_block).
Proof.
  intros m size.
  destruct (Mem.alloc m 0 size) as [allocated_memory allocated_block]
    eqn:Hallocate.
  eauto.
Qed.

(**
  A successful full-width assignment to a by-value object witnesses writable
  access at its exact destination.
*)
Lemma lean_by_value_assignment_valid_access:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk)
         (m m': mem) (destination: block) (offset: ptrofs) (value: val),
  access_mode ty = By_value chunk ->
  assign_loc cenv ty m destination offset Full value m' ->
  Mem.valid_access m chunk destination
    (Ptrofs.unsigned offset) Writable.
Proof.
  intros cenv ty chunk m m' destination offset value Hmode Hassign.
  inv Hassign.
  - rewrite Hmode in H.
    inv H.
    apply Mem.storev_store in H0.
    eapply Mem.store_valid_access_3; eauto.
  - rewrite Hmode in H.
    discriminate.
Qed.

(** Full-width by-value assignments preserve all valid accesses. *)
Lemma lean_by_value_assignment_preserves_valid_access:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk)
         (m m': mem) (destination: block) (offset: ptrofs) (value: val)
         (tracked_chunk: memory_chunk) (tracked_block: block)
         (tracked_offset: Z) (tracked_permission: permission),
  access_mode ty = By_value chunk ->
  assign_loc cenv ty m destination offset Full value m' ->
  Mem.valid_access m tracked_chunk tracked_block
    tracked_offset tracked_permission ->
  Mem.valid_access m' tracked_chunk tracked_block
    tracked_offset tracked_permission.
Proof.
  intros cenv ty chunk m m' destination offset value
    tracked_chunk tracked_block tracked_offset tracked_permission
    Hmode Hassign Hvalid.
  inv Hassign.
  - rewrite Hmode in H.
    inv H.
    apply Mem.storev_store in H0.
    eapply Mem.store_valid_access_1; eauto.
  - rewrite Hmode in H.
    discriminate.
Qed.

(**
  Assignment availability for every by-value local survives each full-width
  by-value assignment, including an assignment to the same local.
*)
Lemma lean_by_value_assignment_preserves_local_store_availability:
  forall (cenv: composite_env) (e: env) (m m': mem)
         (assigned_ty: type) (assigned_chunk: memory_chunk)
         (assigned_block: block) (assigned_offset: ptrofs)
         (assigned_value: val),
  access_mode assigned_ty = By_value assigned_chunk ->
  by_value_local_store_available cenv e m ->
  assign_loc cenv assigned_ty
    m assigned_block assigned_offset Full assigned_value m' ->
  by_value_local_store_available cenv e m'.
Proof.
  intros cenv e m m' assigned_ty assigned_chunk
    assigned_block assigned_offset assigned_value
    Hassigned_mode Havailable Hassign.
  red.
  intros identifier destination ty chunk value Hlookup Hmode.
  destruct
    (Havailable identifier destination ty chunk Vundef Hlookup Hmode)
    as [probe_memory Hprobe].
  assert (Hvalid:
    Mem.valid_access m chunk destination 0 Writable).
  {
    pose proof
      (lean_by_value_assignment_valid_access cenv ty chunk
        m probe_memory destination Ptrofs.zero Vundef Hmode Hprobe)
      as Hprobe_valid.
    rewrite Ptrofs.unsigned_zero in Hprobe_valid.
    exact Hprobe_valid.
  }
  assert (Hvalid':
    Mem.valid_access m' chunk destination 0 Writable).
  {
    exact
      (lean_by_value_assignment_preserves_valid_access
        cenv assigned_ty assigned_chunk
        m m' assigned_block assigned_offset assigned_value
        chunk destination 0 Writable
        Hassigned_mode Hassign Hvalid).
  }
  destruct
    (Mem.valid_access_store m' chunk destination 0 value Hvalid')
    as [stored_memory Hstore].
  exists stored_memory.
  eapply assign_loc_value with (chunk := chunk).
  - exact Hmode.
  - apply lean_storev_of_store.
    rewrite Ptrofs.unsigned_zero.
    exact Hstore.
Qed.

(**
  Assignment availability for automatic-array elements survives every
  full-width by-value assignment, including one in the same array block.
*)
Lemma
  lean_by_value_assignment_preserves_automatic_array_element_store_availability:
  forall (cenv: composite_env) (e: env) (m m': mem)
         (assigned_ty: type) (assigned_chunk: memory_chunk)
         (assigned_block: block) (assigned_offset: ptrofs)
         (assigned_value: val),
  access_mode assigned_ty = By_value assigned_chunk ->
  automatic_array_element_store_available cenv e m ->
  assign_loc cenv assigned_ty
    m assigned_block assigned_offset Full assigned_value m' ->
  automatic_array_element_store_available cenv e m'.
Proof.
  intros cenv e m m' assigned_ty assigned_chunk
    assigned_block assigned_offset assigned_value
    Hassigned_mode Havailable Hassign.
  red.
  intros identifier destination element_ty length attribute chunk index
    value Hlookup Hmode Hinside Hsigned.
  destruct
    (Havailable identifier destination element_ty length attribute chunk
      index Vundef Hlookup Hmode Hinside Hsigned)
    as [probe_memory Hprobe].
  assert (Hvalid:
    Mem.valid_access m chunk destination
      (Ptrofs.unsigned
        (lean_automatic_array_element_offset cenv element_ty index))
      Writable).
  {
    eapply lean_by_value_assignment_valid_access; eauto.
  }
  assert (Hvalid':
    Mem.valid_access m' chunk destination
      (Ptrofs.unsigned
        (lean_automatic_array_element_offset cenv element_ty index))
      Writable).
  {
    exact
      (lean_by_value_assignment_preserves_valid_access
        cenv assigned_ty assigned_chunk
        m m' assigned_block assigned_offset assigned_value
        chunk destination
        (Ptrofs.unsigned
          (lean_automatic_array_element_offset cenv element_ty index))
        Writable Hassigned_mode Hassign Hvalid).
  }
  destruct
    (Mem.valid_access_store m' chunk destination
      (Ptrofs.unsigned
        (lean_automatic_array_element_offset cenv element_ty index))
      value Hvalid')
    as [stored_memory Hstore].
  exists stored_memory.
  eapply assign_loc_value with (chunk := chunk).
  - exact Hmode.
  - apply lean_storev_of_store.
    exact Hstore.
Qed.

(**
  The complete scalar-and-array writable-storage invariant survives every
  full-width by-value assignment.
*)
Lemma lean_by_value_assignment_preserves_local_stores_availability:
  forall (cenv: composite_env) (e: env) (m m': mem)
         (assigned_ty: type) (assigned_chunk: memory_chunk)
         (assigned_block: block) (assigned_offset: ptrofs)
         (assigned_value: val),
  access_mode assigned_ty = By_value assigned_chunk ->
  by_value_local_stores_available cenv e m ->
  assign_loc cenv assigned_ty
    m assigned_block assigned_offset Full assigned_value m' ->
  by_value_local_stores_available cenv e m'.
Proof.
  intros cenv e m m' assigned_ty assigned_chunk
    assigned_block assigned_offset assigned_value
    Hassigned_mode Havailable Hassign.
  destruct Havailable as [Hscalar Harray].
  constructor.
  - eapply lean_by_value_assignment_preserves_local_store_availability;
      eauto.
  - eapply
      lean_by_value_assignment_preserves_automatic_array_element_store_availability;
      eauto.
Qed.

(**
  A full-width store to one representable automatic-array element preserves
  a by-value read from every distinct representable element.
*)
Lemma lean_automatic_array_assignment_preserves_other_element:
  forall (cenv: composite_env) (element_ty: type) (chunk: memory_chunk)
         (m m': mem) (array_block: block)
         (assigned_index read_index: Z)
         (assigned_value read_value: val),
  Archi.ptr64 = true ->
  access_mode element_ty = By_value chunk ->
  0 <= assigned_index < 2 ^ 31 ->
  0 <= read_index < 2 ^ 31 ->
  assigned_index <> read_index ->
  assign_loc cenv element_ty m array_block
    (lean_automatic_array_element_offset
      cenv element_ty assigned_index)
    Full assigned_value m' ->
  deref_loc element_ty m array_block
    (lean_automatic_array_element_offset
      cenv element_ty read_index)
    Full read_value ->
  deref_loc element_ty m' array_block
    (lean_automatic_array_element_offset
      cenv element_ty read_index)
    Full read_value.
Proof.
  intros cenv element_ty chunk m m' array_block assigned_index
    read_index assigned_value read_value Hptr64 Hmode Hassigned Hread
    Hdistinct Hassign Hderef.
  assert (Hsize: sizeof cenv element_ty > 0).
  {
    rewrite <- (lean_sizeof_by_value_eq cenv element_ty chunk Hmode).
    apply size_chunk_pos.
  }
  inv Hassign; try congruence.
  inv Hderef; try congruence.
  assert (Hchunk0: chunk0 = chunk) by congruence.
  assert (Hchunk1: chunk1 = chunk) by congruence.
  subst chunk0.
  subst chunk1.
  econstructor; eauto.
  apply Mem.storev_store in H0.
  apply Mem.loadv_load in H2.
  apply lean_loadv_of_load.
  rewrite <- H2.
  eapply Mem.load_store_other; eauto.
  right.
  rewrite
    (lean_automatic_array_element_offset_unsigned
      cenv element_ty chunk assigned_index Hptr64 Hmode Hassigned).
  rewrite
    (lean_automatic_array_element_offset_unsigned
      cenv element_ty chunk read_index Hptr64 Hmode Hread).
  rewrite
    (lean_sizeof_by_value_eq cenv element_ty chunk Hmode).
  destruct (Z.lt_trichotomy assigned_index read_index)
    as [Hlt | [Heq | Hgt]].
  - right.
    nia.
  - contradiction.
  - left.
    nia.
Qed.

(**
  One theorem-shaped package matching the Lean
  [ClightSemantics.AutomaticArrayElementAssignmentLaws] boundary.
*)
Record lean_automatic_array_element_assignment_laws
    (ge: genv) : Prop := {
  automatic_array_target_lp64:
    Archi.ptr64 = true;
  automatic_array_by_value_assignment_laws:
    lean_by_value_assignment_laws ge;
  automatic_array_assignment_preserves_other:
    forall (element_ty: type) (chunk: memory_chunk)
           (m m': mem) (array_block: block)
           (assigned_index read_index: Z)
           (assigned_value read_value: val),
    access_mode element_ty = By_value chunk ->
    0 <= assigned_index < 2 ^ 31 ->
    0 <= read_index < 2 ^ 31 ->
    assigned_index <> read_index ->
    assign_loc (genv_cenv ge) element_ty m array_block
      (lean_automatic_array_element_offset
        (genv_cenv ge) element_ty assigned_index)
      Full assigned_value m' ->
    deref_loc element_ty m array_block
      (lean_automatic_array_element_offset
        (genv_cenv ge) element_ty read_index)
      Full read_value ->
    deref_loc element_ty m' array_block
      (lean_automatic_array_element_offset
        (genv_cenv ge) element_ty read_index)
      Full read_value
}.

Theorem lean_automatic_array_element_assignment_laws_checked:
  Archi.ptr64 = true ->
  forall ge, lean_automatic_array_element_assignment_laws ge.
Proof.
  intros Hptr64 ge.
  constructor.
  - exact Hptr64.
  - apply lean_by_value_assignment_laws_checked.
  - intros element_ty chunk m m' array_block assigned_index read_index
      assigned_value read_value Hmode Hassigned Hread Hdistinct
      Hassign Hderef.
    exact
      (lean_automatic_array_assignment_preserves_other_element
        (genv_cenv ge) element_ty chunk m m' array_block
        assigned_index read_index assigned_value read_value Hptr64
        Hmode Hassigned Hread Hdistinct Hassign Hderef).
Qed.

Print Assumptions lean_automatic_array_element_assignment_laws_checked.

(**
  Binding the exact singleton pointer parameter emitted for boxed arguments
  preserves valid access to every allocated local block.
*)
Lemma lean_singleton_pointer_bind_preserves_valid_access:
  forall (ge: genv) (e: env) (m m': mem)
         (parameter: ident) (parameter_pointee: type) (parameter_attr: attr)
         (argument: val)
         (tracked_chunk: memory_chunk) (tracked_block: block)
         (tracked_offset: Z) (tracked_permission: permission),
  bind_parameters ge e m
    ((parameter, Tpointer parameter_pointee parameter_attr) :: nil)
    (argument :: nil) m' ->
  Mem.valid_access m tracked_chunk tracked_block
    tracked_offset tracked_permission ->
  Mem.valid_access m' tracked_chunk tracked_block
    tracked_offset tracked_permission.
Proof.
  intros ge e m m' parameter parameter_pointee parameter_attr argument
    tracked_chunk tracked_block tracked_offset tracked_permission
    Hbind Hvalid.
  inv Hbind.
  match goal with
  | Htail: bind_parameters _ _ _ nil nil _ |- _ => inv Htail
  end.
  match goal with
  | Hassign: assign_loc _ (Tpointer _ _) _ _ _ Full _ _ |- _ =>
      inv Hassign; try discriminate
  end.
  match goal with
  | Hstore: Mem.storev _ _ _ _ = Some _ |- _ =>
      apply Mem.storev_store in Hstore;
      eapply Mem.store_valid_access_1; eauto
  end.
Qed.

(**
  The exact singleton boxed-argument function entry therefore provides an
  actual successor memory for assigning any value to a pointer-typed local.
*)
Lemma lean_function_entry1_singleton_pointer_local_store_exists:
  forall (ge: genv) (f: function)
         (argument_identifier: ident)
         (argument_pointee: type) (argument_attr: attr)
         (argument_value: val)
         (call_memory entry_memory: mem)
         (locals: env) (temps: temp_env)
         (destination_identifier: ident) (destination_block: block)
         (value_pointee: type) (value_attr: attr) (value: val),
  function_entry1 ge f (argument_value :: nil) call_memory
    locals temps entry_memory ->
  f.(fn_params) =
    ((argument_identifier, Tpointer argument_pointee argument_attr) :: nil) ->
  locals ! destination_identifier =
    Some (destination_block, Tpointer value_pointee value_attr) ->
  exists stored_memory,
    assign_loc ge (Tpointer value_pointee value_attr)
      entry_memory destination_block Ptrofs.zero Full value stored_memory.
Proof.
  intros ge f argument_identifier argument_pointee argument_attr
    argument_value call_memory entry_memory locals temps
    destination_identifier destination_block value_pointee value_attr value
    Hentry Hparameters Hdestination.
  inv Hentry.
  match goal with
  | Halloc:
      alloc_variables _ empty_env call_memory
        (fn_params f ++ fn_vars f) locals ?allocation_memory,
    Hbind:
      bind_parameters _ locals ?allocation_memory
        (fn_params f) (argument_value :: nil) entry_memory |- _ =>
      rewrite Hparameters in Halloc, Hbind;
      assert (Hallocated:
        Mem.valid_access allocation_memory Mptr destination_block 0 Freeable)
        by
          (eapply lean_alloc_variables_empty_by_value_access; eauto;
           reflexivity);
      assert (Hentered:
        Mem.valid_access entry_memory Mptr destination_block 0 Freeable)
        by
          (eapply lean_singleton_pointer_bind_preserves_valid_access; eauto);
      assert (Hwritable:
        Mem.valid_access entry_memory Mptr destination_block 0 Writable)
        by
          (eapply Mem.valid_access_freeable_any; eauto);
      destruct
        (Mem.valid_access_store entry_memory Mptr destination_block 0
          value Hwritable) as [stored_memory Hstore];
      exists stored_memory;
      eapply assign_loc_value with (chunk := Mptr);
      [ reflexivity
      | apply lean_storev_of_store;
        rewrite Ptrofs.unsigned_zero;
        exact Hstore ]
  end.
Qed.

(**
  A successful pointer assignment witnesses writable access at its exact
  destination.
*)
Lemma lean_pointer_assignment_valid_access:
  forall (cenv: composite_env) (pointee: type) (attribute: attr)
         (m m': mem) (destination: block) (offset: ptrofs) (value: val),
  assign_loc cenv (Tpointer pointee attribute)
    m destination offset Full value m' ->
  Mem.valid_access m Mptr destination (Ptrofs.unsigned offset) Writable.
Proof.
  intros cenv pointee attribute m m' destination offset value Hassign.
  inv Hassign; try discriminate.
  simpl in H.
  inv H.
  apply Mem.storev_store in H0.
  eapply Mem.store_valid_access_3; eauto.
Qed.

(** Pointer assignments preserve valid access at every memory location. *)
Lemma lean_pointer_assignment_preserves_valid_access:
  forall (cenv: composite_env) (pointee: type) (attribute: attr)
         (m m': mem) (destination: block) (offset: ptrofs) (value: val)
         (tracked_chunk: memory_chunk) (tracked_block: block)
         (tracked_offset: Z) (tracked_permission: permission),
  assign_loc cenv (Tpointer pointee attribute)
    m destination offset Full value m' ->
  Mem.valid_access m tracked_chunk tracked_block
    tracked_offset tracked_permission ->
  Mem.valid_access m' tracked_chunk tracked_block
    tracked_offset tracked_permission.
Proof.
  intros cenv pointee attribute m m' destination offset value
    tracked_chunk tracked_block tracked_offset tracked_permission
    Hassign Hvalid.
  inv Hassign; try discriminate.
  apply Mem.storev_store in H0.
  eapply Mem.store_valid_access_1; eauto.
Qed.

(**
  Every pointer-typed local in an environment admits a concrete scalar
  assignment in the current memory.
*)
Definition pointer_local_store_available
    (cenv: composite_env) (e: env) (m: mem) : Prop :=
  forall (identifier: ident) (destination: block)
         (pointee: type) (attribute: attr) (value: val),
  e ! identifier = Some (destination, Tpointer pointee attribute) ->
  exists stored_memory,
    assign_loc cenv (Tpointer pointee attribute)
      m destination Ptrofs.zero Full value stored_memory.

(**
  The singleton boxed-argument entry establishes assignment availability for
  every pointer-typed local.
*)
Lemma lean_function_entry1_singleton_pointer_local_stores_available:
  forall (ge: genv) (f: function)
         (argument_identifier: ident)
         (argument_pointee: type) (argument_attr: attr)
         (argument_value: val)
         (call_memory entry_memory: mem)
         (locals: env) (temps: temp_env),
  function_entry1 ge f (argument_value :: nil) call_memory
    locals temps entry_memory ->
  f.(fn_params) =
    ((argument_identifier, Tpointer argument_pointee argument_attr) :: nil) ->
  pointer_local_store_available (genv_cenv ge) locals entry_memory.
Proof.
  intros ge f argument_identifier argument_pointee argument_attr
    argument_value call_memory entry_memory locals temps Hentry Hparameters.
  red.
  intros identifier destination pointee attribute value Hlookup.
  eapply lean_function_entry1_singleton_pointer_local_store_exists; eauto.
Qed.

(**
  Assignment availability for all pointer locals survives every pointer
  assignment, including an assignment to the same local.
*)
Lemma lean_pointer_assignment_preserves_local_store_availability:
  forall (cenv: composite_env) (e: env) (m m': mem)
         (assigned_pointee: type) (assigned_attribute: attr)
         (assigned_block: block) (assigned_offset: ptrofs)
         (assigned_value: val),
  pointer_local_store_available cenv e m ->
  assign_loc cenv (Tpointer assigned_pointee assigned_attribute)
    m assigned_block assigned_offset Full assigned_value m' ->
  pointer_local_store_available cenv e m'.
Proof.
  intros cenv e m m' assigned_pointee assigned_attribute
    assigned_block assigned_offset assigned_value Havailable Hassign.
  red.
  intros identifier destination pointee attribute value Hlookup.
  destruct
    (Havailable identifier destination pointee attribute Vundef Hlookup)
    as [probe_memory Hprobe].
  assert (Hvalid:
    Mem.valid_access m Mptr destination 0 Writable).
  {
    pose proof
      (lean_pointer_assignment_valid_access cenv pointee attribute
        m probe_memory destination Ptrofs.zero Vundef Hprobe)
      as Hprobe_valid.
    rewrite Ptrofs.unsigned_zero in Hprobe_valid.
    exact Hprobe_valid.
  }
  assert (Hvalid':
    Mem.valid_access m' Mptr destination 0 Writable).
  {
    eapply lean_pointer_assignment_preserves_valid_access; eauto.
  }
  destruct
    (Mem.valid_access_store m' Mptr destination 0 value Hvalid')
    as [stored_memory Hstore].
  exists stored_memory.
  eapply assign_loc_value with (chunk := Mptr).
  - reflexivity.
  - apply lean_storev_of_store.
    rewrite Ptrofs.unsigned_zero.
    exact Hstore.
Qed.

(**
  One theorem-shaped package for the concrete CompCert memory facts used to
  construct generated [function_entry1] derivations.
*)
Record lean_function_entry1_memory_laws (ge: genv) : Prop := {
  function_entry_allocator_total:
    forall (m: mem) (size: Z),
    exists (allocated_memory: mem) (allocated_block: block),
      Mem.alloc m 0 size = (allocated_memory, allocated_block);

  function_entry_allocated_stores_available:
    forall (m: mem) (vars: list (ident * type))
           (e': env) (m': mem),
    alloc_variables ge empty_env m vars e' m' ->
    by_value_local_stores_available (genv_cenv ge) e' m';

  function_entry_assignment_preserves_stores_available:
    forall (e: env) (m m': mem)
           (assigned_ty: type) (assigned_chunk: memory_chunk)
           (assigned_block: block) (assigned_offset: ptrofs)
           (assigned_value: val),
    access_mode assigned_ty = By_value assigned_chunk ->
    by_value_local_stores_available (genv_cenv ge) e m ->
    assign_loc (genv_cenv ge) assigned_ty
      m assigned_block assigned_offset Full assigned_value m' ->
    by_value_local_stores_available (genv_cenv ge) e m'
}.

Theorem lean_function_entry1_memory_laws_checked:
  Archi.ptr64 = true ->
  forall ge, lean_function_entry1_memory_laws ge.
Proof.
  intros Hptr64 ge.
  constructor.
  - intros.
    eapply lean_local_allocator_total.
  - intros.
    eapply lean_alloc_variables_empty_by_value_local_stores_available;
      eauto.
  - intros.
    eapply lean_by_value_assignment_preserves_local_stores_availability;
      eauto.
Qed.

Print Assumptions lean_function_entry1_memory_laws_checked.
