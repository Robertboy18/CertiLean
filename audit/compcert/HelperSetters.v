(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The store setters of lean.h: their bodies meet the setter outcome

  The generated runtime calls nine store setters of lean.h besides [lean_ctor_set]: the six
  scalar setters [lean_ctor_set_float], [_float32], [_uint8], [_uint16], [_uint32] and
  [_uint64], [lean_ctor_set_usize], [lean_ctor_set_tag] and [lean_closure_set]
  (lean.h:865-974, static inline, asserts off).  Each body is one Clight assignment.  This
  file states the nine as one record ([setter], [lean_setters], which
  audit/bridge/compose/ContractEntry.v uses for [setter_table]) and proves ONE theorem for
  the family, [setter_meets]: for every setter [s] of [lean_setters], the body of [s] in the
  form [SimplLocals.transf_function] gives it ([setter_fn s], computed from the record) meets
  [setter_out s] under [function_entry2]: at every object [Vptr b o], index [i] and value [x]
  of the setter's parameter type ([val_casted]), it returns [Vundef] with no event in exactly
  the memory of the Clight [assign_loc] of [x] at the setter's type, bit field and offset.
  The premises are lean.h's composites ([obj_layout], [closure_layout]) and the callees
  [lean_ctor_obj_cptr] and [lean_to_closure] (their bodies meet [objs_out] and [same_out],
  HelperBodies.v).  Every setter, every choice of identifiers with the stated distinctness,
  every global environment and every debug wrapper [dbg] with [debug_ok].

  The setter outcome asks for [val_casted x (set_vty s)], CompCert's "x is a normalized value
  of type ty".  It covers only the values a call passes, not every value [x]: a Clight call evaluates each argument and casts it to its parameter type
  ([eval_exprlist]), and the result of a cast is normalized at its target type
  ([Cop.cast_val_is_casted]), so every argument list of a call is [val_casted] at
  the parameter types ([eval_exprlist_casted]) and every call of a setter at its prototype
  passes a value with [val_casted] ([setter_call_casted]).  Outside it the body need not fail:
  [Vint (Int.repr 256)] is not normalized at [unsigned char], yet its cast to that type
  succeeds with 0 ([Cop.sem_cast]), so the body has an outcome there that [setter_out] does
  not state.

  [setters_meet_at] is [setter_meets] at a program [p] after SimplLocals ([tp]), for every
  list [l] of its functions that the computable check [export_ok] pairs with [lean_setters]:
  each function of [l] after SimplLocals is at its symbol in [tp] and meets [setter_out] of
  its setter there, given the composites of [p] and the callees of [p] in the form SimplLocals
  gives them.  compose/run.sh's HelperSetters block applies it at ccomp-cert's export of the
  nine (at the pinned flags): its generated CheckSetters.v proves the premises by evaluation
  ([vm_compute], with and without [-g]), so the nine instances are the exported bodies, with
  no premise left.

  [setters_ok] is that check as one boolean on a program [p] before SimplLocals and
  the identifiers of its composites, fields, parameters and functions: it looks up the nine
  setters and the callees [lean_to_ctor], [lean_to_closure] and [lean_ctor_obj_cptr] at their
  symbols, runs [SimplLocals.transf_function] on each and compares the result with its body in
  this file or HelperBodies.v ([fn_beq], a boolean equality of Clight functions, sound by
  [fn_beq_ok]), and checks the composites and the distinctness.  [setters_ok_sound]: at every
  [p] where it is [true], the premises of [setters_meet_at] hold.  [setters_ok_meet]: then, at
  every SimplLocals output [tp] of [p], each of the nine setters of [p] is at its symbol in [tp]
  a function that meets [setter_out].  [setter_body_includes] and [setters_ok_includes]: that
  function runs from its call to its return through its body, with no event and the result
  [Vundef], to the memory of every Clight assignment of a cast value at the setter's l-value
  (the form ContractEntry.v's [setter_table] states with [Access.assign_value], which
  [Access.assign_value_sound] turns into this [assign_loc]).  Every program that passes the
  check; compose/run.sh's CheckSetters.v evaluates it to [true] at ccomp-cert's export of the
  nine ([setters_export_ok], [setters_export_runs]). *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
From compcert Require SimplLocals SimplLocalsproof.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.ClightEq.
Require Bridge.LeanRuntimeContracts.

Local Open Scope string_scope.

(** * The nine setters *)

(** A store setter of lean.h: the call [set_name(o, i, x)] (on the
    arguments [set_args (Vptr b o) i x]) assigns [x] to the l-value of type
    [set_type] and bit field [set_bf] at the byte offset [set_ofs i] from
    [o]; [set_params] are the types of its parameters. *)
Record setter := mk_setter {
  set_name : string; set_params : list type; set_type : type; set_bf : bitfield;
  set_ofs : int -> ptrofs; set_args : val -> int -> val -> list val }.

(** The signature of a setter's prototype. *)
Definition set_sig (s : setter) : signature := signature_of_type (set_params s) Tvoid cc_default.

(** The type of the value parameter: the last parameter. *)
Definition set_vty (s : setter) : type := last (set_params s) Tvoid.

(** A setter [name(lean_object *o, unsigned i, ty v)] whose body assigns [v]
    at the offset [ofs i] at type [ty]. *)
Definition index_setter (name : string) (ty : type) (ofs : int -> ptrofs) : setter :=
  mk_setter name (Tpointer Tvoid noattr :: Tint I32 Unsigned noattr :: ty :: nil) ty Full ofs
    (fun p i x => p :: Vint i :: x :: nil).

(** The scalar setter [lean_ctor_set_T(o, offset, v)]:
    [*((T * )((uint8_t * )(lean_ctor_obj_cptr(o)) + offset)) = v]. *)
Definition scalar_setter (name : string) (ty : type) : setter :=
  index_setter name ty (fun i => Ptrofs.repr (lean_ctor_object_m_objs_offset + Int.unsigned i)).

(** THE NINE STORE SETTERS OF lean.h that the generated runtime calls besides
    [lean_ctor_set]: [lean_ctor_set_float], [_float32], [_uint8], [_uint16],
    [_uint32] and [_uint64] (lean.h:921-949, [scalar_setter] at [double],
    [float] and the unsigned types); [lean_ctor_set_usize] (lean.h:916,
    [*((size_t * )(lean_ctor_obj_cptr(o) + i)) = v], at [field_offset i]);
    [lean_ctor_set_tag] (lean.h:865, [o->m_tag = new_tag], the bit field
    of 8 bits at bit 24 of the 32-bit word at offset 4, of type [int] as
    CompCert types a narrow bit field); and [lean_closure_set] (lean.h:971,
    [lean_to_closure(o)->m_objs[i] = a], a pointer at offset [24 + 8 i]). *)
Definition lean_setters : list setter :=
  scalar_setter "lean_ctor_set_float" (Tfloat F64 noattr)
  :: scalar_setter "lean_ctor_set_float32" (Tfloat F32 noattr)
  :: scalar_setter "lean_ctor_set_uint8" (Tint I8 Unsigned noattr)
  :: scalar_setter "lean_ctor_set_uint16" (Tint I16 Unsigned noattr)
  :: scalar_setter "lean_ctor_set_uint32" (Tint I32 Unsigned noattr)
  :: scalar_setter "lean_ctor_set_uint64" (Tlong Unsigned noattr)
  :: index_setter "lean_ctor_set_usize" (Tlong Unsigned noattr) LeanRuntimeContracts.field_offset
  :: mk_setter "lean_ctor_set_tag" (Tpointer Tvoid noattr :: Tint I8 Unsigned noattr :: nil)
       (Tint I32 Signed noattr) (Bits I32 Unsigned 24 8) (fun _ => Ptrofs.repr 4) (fun p _ x => p :: x :: nil)
  :: index_setter "lean_closure_set" (Tpointer Tvoid noattr)
       (fun i => Ptrofs.repr (lean_closure_object_m_objs_offset + 8 * Int.unsigned i))
  :: nil.

(** The name of a setter of [lean_setters] determines it: the nine names are distinct. *)
Lemma setter_name_inj: forall s s', In s lean_setters -> In s' lean_setters ->
  set_name s = set_name s' -> s = s'.
Proof.
  intros s s' I I' N. unfold lean_setters in I, I'. cbn [In] in I, I'.
  repeat destruct I as [<-|I]; repeat destruct I' as [<-|I']; try contradiction; try reflexivity;
    cbv in N; discriminate N.
Qed.

(** lean.h's [lean_closure_object]: [{ lean_object m_header; void * m_fun; uint16_t m_arity;
    uint16_t m_num_fixed; lean_object * m_objs[0]; }]. *)
Definition clo_members (obj hdr fn ar nf objs: ident) : members :=
  Member_plain hdr (Tstruct obj noattr) :: Member_plain fn (tptr tvoid) :: Member_plain ar tushort ::
  Member_plain nf tushort :: Member_plain objs (tarray (tobj obj) 0) :: nil.

(** [m_objs] of [lean_closure_object] is at [lean_closure_object_m_objs_offset] (24), with a
    [lean_object] of [lean_object_size] bytes. *)
Lemma clo_objs_offset: forall (env: composite_env) obj hdr fn ar nf objs co,
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf ->
  env ! obj = Some co -> co_sizeof co = lean_object_size ->
  field_offset env objs (clo_members obj hdr fn ar nf objs) = OK (lean_closure_object_m_objs_offset, Full).
Proof.
  intros env obj hdr fn ar nf objs co N1 N2 N3 N4 CO SZ.
  assert (A: align 0 (alignof env (Tstruct obj noattr) * 8) = 0).
  { pose proof (alignof_pos env (Tstruct obj noattr)). unfold align. rewrite Z.div_small by lia. lia. }
  assert (S: sizeof env (Tstruct obj noattr) = lean_object_size) by (simpl; rewrite CO; exact SZ).
  unfold field_offset, clo_members. cbn [field_offset_rec name_member].
  destruct (ident_eq objs hdr); [congruence|]. destruct (ident_eq objs fn); [congruence|].
  destruct (ident_eq objs ar); [congruence|]. destruct (ident_eq objs nf); [congruence|].
  destruct (ident_eq objs objs); [|congruence].
  cbv beta iota delta [layout_field next_field bitalignof bitsizeof].
  rewrite A, S. reflexivity.
Qed.

(** [assign_loc] at a type that is not copied does not read the composite environment, and
    two pointer types are assigned alike. *)
Lemma assign_loc_retype: forall ce ce' ty ty' m b ofs bf x m',
  access_mode ty = access_mode ty' -> access_mode ty <> By_copy ->
  (forall sz sg pos width, bf = Bits sz sg pos width -> ty = ty') ->
  assign_loc ce ty m b ofs bf x m' -> assign_loc ce' ty' m b ofs bf x m'.
Proof.
  intros ce ce' ty ty' m b ofs bf x m' A NC TB AL. inv AL.
  - eapply assign_loc_value; [rewrite <- A; eassumption | eassumption].
  - congruence.
  - rewrite <- (TB _ _ _ _ eq_refl). eapply assign_loc_bitfield; eassumption.
Qed.

(** A value of one of the six scalar types converts to its promoted type. *)
Ltac scalar_conv := let VC := fresh "VC" in intros ? ? VC; inv VC; try (eexists; reflexivity);
  match goal with H: Archi.ptr64 = false |- _ =>
    assert (P64: Archi.ptr64 = true) by reflexivity; congruence end.

(** * The value at a call *)

(** A Clight argument list is normalized at its parameter types: each argument is the result of
    a cast to its type ([eval_exprlist], [Cop.cast_val_is_casted]). *)
Lemma eval_exprlist_casted: forall ge e le m al tyl vl,
  eval_exprlist ge e le m al tyl vl -> list_forall2 val_casted vl tyl.
Proof.
  induction 1; constructor; eauto using cast_val_is_casted.
Qed.

(** EVERY CALL OF A SETTER AT ITS PROTOTYPE HAS [val_casted]: the argument list [set_args s p i x]
    of a call whose callee has the parameter types [set_params s] (the prototype's: [step_call]
    evaluates the arguments at the parameter types of the callee expression's type) passes a
    value [x] of the setter's parameter type.  It discharges the [val_casted] premise of
    [setter_out] and of ContractEntry.v's [contract_setter_includes] at every such call. *)
Lemma setter_call_casted: forall ge e le m al s p i x, In s lean_setters ->
  eval_exprlist ge e le m al (set_params s) (set_args s p i x) -> val_casted x (set_vty s).
Proof.
  intros ge e le m al s p i x IN EV. apply eval_exprlist_casted in EV.
  cbn [lean_setters In] in IN.
  destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];
    cbv beta iota delta [set_params set_args set_vty last scalar_setter index_setter] in *;
    repeat match goal with H: list_forall2 _ (_ :: _) (_ :: _) |- _ => inv H end; assumption.
Qed.

Section SETTERS.

Variable ge: genv.
Variable dbg: list (ident * type) -> statement -> statement.
Hypothesis DBG: debug_ok ge dbg.

(** THE SETTER OUTCOME: on [set_args s (Vptr b o) i x] with [x] a value of the setter's
    parameter type, no event, the result [Vundef], and exactly the memory [m'] of the Clight
    assignment of [x] at [set_type s], [set_bf s] and [o + set_ofs s i]. *)
Definition setter_out (s: setter) : contract := fun vargs m t v m' =>
  exists b o i x, vargs = set_args s (Vptr b o) i x /\ val_casted x (set_vty s) /\
  assign_loc (genv_cenv ge) (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m' /\
  t = E0 /\ v = Vundef.

(** The composite [clo] of [ge] is [lean_closure_object] over [obj], a [lean_object] of
    [lean_object_size] bytes. *)
Definition closure_layout (obj clo hdr fn ar nf objs: ident) : Prop :=
  exists co cco, (genv_cenv ge) ! obj = Some co /\ co_sizeof co = lean_object_size /\
  (genv_cenv ge) ! clo = Some cco /\ co_members cco = clo_members obj hdr fn ar nf objs.

(** The internal function at [g] has type [tyf] and its body meets [K]. *)
Definition callee (g: ident) (tyf: type) (K: contract) : Prop :=
  exists b h, Genv.find_symbol ge g = Some b /\ Genv.find_funct_ptr ge b = Some (Internal h) /\
  type_of_function h = tyf /\ body_meets function_entry2 K h ge.

(** The last step of every setter body: the assignment of [x] at an l-value, at the outcome of
    [assign_loc], then the end of a [void] function's body. *)
Lemma assign_loc_return_star: forall f a rhs b ofs bf x k le m m',
  eval_lvalue ge empty_env le m a b ofs bf -> eval_expr ge empty_env le m rhs x ->
  sem_cast x (typeof rhs) (typeof a) m = Some x -> assign_loc ge (typeof a) m b ofs bf x m' ->
  is_call_cont k ->
  star (stepf function_entry2) ge (State f (Sassign a rhs) k empty_env le m) E0 (Returnstate Vundef k m').
Proof.
  intros until m'. intros LV E C AL CC.
  eapply star_left. { eapply step_assign; eauto. }
  apply star_one. apply step_skip_call; auto.
  traceEq.
Qed.

(** [lean_ctor_set_usize] after [SimplLocals]: [*(size_t * )(lean_ctor_obj_cptr(o) + i) = v]. *)
Definition usize_set_fn (o i v t1 obj cptr: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: (v, tulong) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (i, tuint) :: (v, tulong) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sassign (Ederef (Ecast (Ebinop Oadd (Etempvar t1 (tptr (tobj obj))) (Etempvar i tuint)
          (tptr (tobj obj))) (tptr tulong)) tulong)
        (Etempvar v tulong))) |}.

(** [lean_ctor_set_tag] after [SimplLocals]: [o->m_tag = new_tag]. *)
Definition set_tag_fn (o nt obj tag: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (nt, tuchar) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: (nt, tuchar) :: nil)
    (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) tag tint)
      (Etempvar nt tuchar)) |}.

(** [lean_closure_set] after [SimplLocals]: [lean_to_closure(o)->m_objs[i] = a]. *)
Definition closure_set_fn (o i a t1 obj clo objs tc: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: (a, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (Tstruct clo noattr)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (i, tuint) :: (a, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar tc (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sassign (Ederef (Ebinop Oadd
          (Efield (Ederef (Etempvar t1 (tptr (Tstruct clo noattr))) (Tstruct clo noattr))
            objs (tarray (tobj obj) 0))
          (Etempvar i tuint) (tptr (tobj obj))) (tobj obj))
        (Etempvar a (tobj obj)))) |}.

(** THE BODY OF A SETTER, from its record: the tag setter at a bit field, [lean_closure_set]
    and [lean_ctor_set_usize] by name, and otherwise the scalar setter at [set_type s]
    ([set_scalar_fn], HelperBodies.v); [o], [i], [v] are the parameters, [t1] the temporary,
    [obj] and [clo] the composites [lean_object] and [lean_closure_object], [objs] and [tag]
    their fields, [cptr] and [tc] the callees [lean_ctor_obj_cptr] and [lean_to_closure]. *)
Definition setter_fn (s: setter) (o i v t1 obj cptr tc clo objs tag: ident) : function :=
  match set_bf s with
  | Bits _ _ _ _ => set_tag_fn o v obj tag
  | Full =>
    if String.eqb (set_name s) "lean_closure_set" then closure_set_fn o i v t1 obj clo objs tc
    else if String.eqb (set_name s) "lean_ctor_set_usize" then usize_set_fn o i v t1 obj cptr
    else set_scalar_fn dbg o i v t1 obj cptr (set_type s)
  end.

(** A pointer value of a pointer parameter casts to every pointer type unchanged. *)
Lemma ptr_casted: forall x m obj ty, val_casted x (Tpointer Tvoid noattr) ->
  sem_cast x (tobj obj) (Tpointer ty noattr) m = Some x.
Proof.
  intros x m obj ty VC. inv VC; try reflexivity.
  match goal with H: Archi.ptr64 = false |- _ =>
    assert (P64: Archi.ptr64 = true) by reflexivity; congruence end.
Qed.

(** THE GENERIC SETTER THEOREM: for every setter [s] of [lean_setters], its
    body [setter_fn s] meets [setter_out s] under [function_entry2], given lean.h's composites
    and the callees [lean_ctor_obj_cptr] and [lean_to_closure].  One theorem for the nine:
    the six scalar setters by [set_scalar_meets] (HelperBodies.v) at their type,
    [lean_ctor_set_usize] and [lean_closure_set] by their element address, [lean_ctor_set_tag]
    by the bit field [tag_offset] gives; each ends in [assign_loc_return_star]. *)
Theorem setter_meets: forall s, In s lean_setters ->
  forall o i v t1 obj cptr tc clo objs tag rc cs other hdr fn ar nf,
  o <> i -> o <> v -> i <> v -> o <> t1 -> i <> t1 -> v <> t1 ->
  tag <> rc -> tag <> cs -> tag <> other -> obj_layout ge obj rc cs other tag ->
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf -> closure_layout obj clo hdr fn ar nf objs ->
  callee cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default) objs_out ->
  callee tc (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default) same_out ->
  body_meets function_entry2 (setter_out s) (setter_fn s o i v t1 obj cptr tc clo objs tag) ge.
Proof.
  intros s IN o i v t1 obj cptr tc clo objs tag rc cs other hdr fn ar nf D1 D2 D3 D4 D5 D6
    T1 T2 T3 OL O1 O2 O3 O4 CL (bp & hp & SP & FP & TP & BP) (bc & hc & SC & FC & TC & BC).
  (* The six scalar setters: [set_scalar_meets] at the setter's type. *)
  assert (SCALAR: forall name ty chunk, access_mode ty = By_value chunk ->
    (forall x m, val_casted x ty -> exists x', sem_cast x ty (typeconv ty) m = Some x') ->
    body_meets function_entry2 (setter_out (scalar_setter name ty))
      (set_scalar_fn dbg o i v t1 obj cptr ty) ge).
  { intros name ty chunk A TC'.
    eapply meets_weaken with (K := set_scalar_out ty chunk); [| eapply set_scalar_meets; eauto].
    intros vargs m t r m' (b & ofs & n & x & E & VC & AL & -> & ->).
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last
      scalar_setter index_setter] in E, VC, AL.
    subst vargs. destruct (TC' x m VC) as (x' & C').
    exists b, ofs, n, x, x'. split; [reflexivity|]. split; [apply cast_val_casted; exact VC|].
    split; [exact C'|]. split; [|split; reflexivity].
    inv AL; try congruence;
      match goal with Hm: access_mode _ = By_value _ |- _ => rewrite A in Hm; inv Hm end; assumption. }
  cbn [lean_setters In] in IN.
  destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]].
  1-6: eapply SCALAR; [reflexivity | scalar_conv].
  - (* lean_ctor_set_usize *)
    change (setter_fn _ o i v t1 obj cptr tc clo objs tag) with (usize_set_fn o i v t1 obj cptr).
    intros vargs m t r m' k (bb & ofs & n & x & E & VC & AL & -> & ->) CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last index_setter]
      in E, VC, AL.
    subst vargs.
    assert (C: sem_cast x tulong tulong m = Some x) by (apply cast_val_casted; exact VC).
    eapply star_left. { entry_with (entry2 ge). }
    eapply star_trans. { apply DBG. intros id tv [H|[H|[H|[]]]]; inv H;
      (eexists _, _; split; [tmp | try reflexivity]). exact C. }
    eapply star_left. { apply step_seq. }
    eapply star_trans.
    { eapply (call_star ge) with (K := objs_out) (t := E0) (m' := m)
        (v := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)));
        [exact SP | exact FP | symmetry; exact TP | reflexivity | ev | exact BP | ].
      exists bb, ofs. repeat split; auto. }
    eapply star_left. { apply step_skip_seq. }
    eapply assign_loc_return_star; [ | ev | exact C | | exact CC].
    { apply eval_Ederef. ev. }
    { match goal with |- assign_loc _ _ _ _ ?a _ _ _ =>
        replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
          (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
      rewrite elem_addr. exact AL. }
    all: traceEq.
  - (* lean_ctor_set_tag *)
    change (setter_fn _ o i v t1 obj cptr tc clo objs tag) with (set_tag_fn o v obj tag).
    intros vargs m t r m' k (bb & ofs & n & x & E & VC & AL & -> & ->) CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last] in E, VC, AL.
    subst vargs. destruct OL as (co & CO & MS).
    assert (C: sem_cast x tuchar tint m = Some x) by (inv VC; reflexivity).
    eapply star_left. { entry_with (entry2 ge). }
    eapply star_trans. { apply DBG. intros id tv [H|[H|[]]]; inv H;
      (eexists _, _; split; [tmp | try reflexivity]). exact C. }
    eapply assign_loc_return_star; [ | ev | exact C | exact AL | exact CC].
    { eapply eval_Efield_struct.
      - eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. tmp. }
        apply deref_loc_copy. reflexivity.
      - reflexivity.
      - exact CO.
      - rewrite MS. apply tag_offset; assumption. }
    all: traceEq.
  - (* lean_closure_set *)
    change (setter_fn _ o i v t1 obj cptr tc clo objs tag) with (closure_set_fn o i v t1 obj clo objs tc).
    intros vargs m t r m' k (bb & ofs & n & x & E & VC & AL & -> & ->) CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last index_setter]
      in E, VC, AL.
    subst vargs. destruct CL as (co & cco & CO & SZ & CCO & MS).
    assert (C: forall ty, sem_cast x (tobj obj) (Tpointer ty noattr) m = Some x)
      by (intros; apply ptr_casted; exact VC).
    eapply star_left. { entry_with (entry2 ge). }
    eapply star_trans. { apply DBG. intros id tv [H|[H|[H|[]]]]; inv H;
      (eexists _, _; split; [tmp | try reflexivity]). apply C. }
    eapply star_left. { apply step_seq. }
    eapply star_trans.
    { eapply (call_star ge) with (K := same_out) (t := E0) (m' := m) (v := Vptr bb ofs);
        [exact SC | exact FC | symmetry; exact TC | reflexivity | ev | exact BC | ].
      exists bb, ofs. repeat split; auto. }
    eapply star_left. { apply step_skip_seq. }
    eapply assign_loc_return_star; [ | ev | apply C | | exact CC].
    { apply eval_Ederef. eapply eval_Ebinop.
      - eapply eval_Elvalue.
        + eapply eval_Efield_struct.
          * eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. apply PTree.gss. }
            apply deref_loc_copy. reflexivity.
          * reflexivity.
          * exact CCO.
          * rewrite MS. eapply clo_objs_offset; eauto.
        + apply deref_loc_reference. reflexivity.
      - ev.
      - reflexivity. }
    { match goal with |- assign_loc _ _ _ _ ?a _ _ _ =>
        replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_closure_object_m_objs_offset))
          (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
      rewrite elem_addr. eapply (assign_loc_retype _ _ (Tpointer Tvoid noattr));
        [reflexivity | discriminate | intros; discriminate | exact AL]. }
    all: traceEq.
Qed.

End SETTERS.

(** ** At an export *)

(** [f] is the internal function at the symbol [id] of [ge]. *)
Definition at_sym (ge: genv) (id: ident) (f: function) : Prop :=
  exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some (Internal f).

(** SimplLocals keeps each internal function at its symbol, in the form [transf_function]
    gives it (SimplLocalsproof's [symbols_preserved] and [function_ptr_translated]). *)
Lemma at_simpl: forall p tp, SimplLocals.transf_program p = OK tp -> forall id f f',
  at_sym (globalenv p) id f -> SimplLocals.transf_function f = OK f' -> at_sym (globalenv tp) id f'.
Proof.
  intros p tp T id f f' (b & S & F) E.
  pose proof (SimplLocalsproof.match_transf_program _ _ T) as M.
  destruct (SimplLocalsproof.function_ptr_translated _ _ M _ _ F) as (tf & F' & TF).
  assert (TF0: SimplLocals.transf_fundef (Internal f) = OK (Internal f')) by (cbn; rewrite E; reflexivity).
  exists b. rewrite (SimplLocalsproof.symbols_preserved _ _ M). split; [exact S|].
  rewrite TF0 in TF. injection TF as <-. exact F'.
Qed.

Lemma forall2_in: forall (A B: Type) (P Q: A -> B -> Prop) l l', Forall2 P l l' ->
  (forall a b, In a l -> P a b -> Q a b) -> Forall2 Q l l'.
Proof.
  intros A B P Q l l' F. induction F as [|x y l l' Pxy F IHF]; intros HQ; constructor.
  - apply HQ; [left; reflexivity | exact Pxy].
  - apply IHF. intros a b IN. apply HQ. right. exact IN.
Qed.

(** The check at a program [p], for the setter [s] and an entry [(id, f, i, v)] of [p]: [f] is
    at [id] in [p], SimplLocals makes it [setter_fn dbg s] at the identifiers given, with [i]
    and [v] its index and value parameters ([i] is unused by [lean_ctor_set_tag]), and the
    parameters and the temporary are distinct.  Computable at a closed [p]. *)
Definition export_ok (p: program) (dbg: list (ident * type) -> statement -> statement)
  (o t1 obj cptr tc clo objs tag: ident) (s: setter) (e: ident * function * ident * ident) : Prop :=
  let '(id, f, i, v) := e in
  at_sym (globalenv p) id f /\
  SimplLocals.transf_function f = OK (setter_fn dbg s o i v t1 obj cptr tc clo objs tag) /\
  o <> i /\ o <> v /\ i <> v /\ o <> t1 /\ i <> t1 /\ v <> t1.

(** THE SETTERS OF A PROGRAM: for every program [p] with SimplLocals output [tp], every debug
    wrapper with [debug_ok] in [tp], and every list [l] of entries of [p] that [export_ok]
    pairs with [lean_setters]: each function of [l] after SimplLocals is at its symbol in [tp]
    and meets [setter_out] of its setter under [function_entry2] in [globalenv tp].  The
    premises are [p]'s composites (lean.h's [lean_object], [lean_ctor_object] and
    [lean_closure_object]) and its callees [lean_to_ctor], [lean_to_closure] and
    [lean_ctor_obj_cptr] in the form SimplLocals gives them ([to_ctor_fn] and [obj_cptr_fn],
    HelperBodies.v, whose theorems give the callee premises of [setter_meets]); all are
    computable at a closed [p]. *)
Theorem setters_meet_at: forall p tp, SimplLocals.transf_program p = OK tp ->
  forall dbg, debug_ok (globalenv tp) dbg ->
  forall o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt f1 f2 f3 l,
  tag <> rc -> tag <> cs -> tag <> other -> obj_layout (globalenv p) obj rc cs other tag ->
  objs <> chdr -> ctor_layout (globalenv p) obj cobj chdr objs ->
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf ->
  closure_layout (globalenv p) obj clo hdr fn ar nf objs -> po <> pt ->
  at_sym (globalenv p) tctor f1 -> SimplLocals.transf_function f1 = OK (to_ctor_fn dbg po obj cobj) ->
  at_sym (globalenv p) tc f2 -> SimplLocals.transf_function f2 = OK (to_ctor_fn dbg po obj clo) ->
  at_sym (globalenv p) cptr f3 ->
  SimplLocals.transf_function f3 = OK (obj_cptr_fn dbg po pt obj cobj objs tctor) ->
  Forall2 (export_ok p dbg o t1 obj cptr tc clo objs tag) lean_setters l ->
  Forall2 (fun s e => let '(id, f, _, _) := e in exists f',
      at_sym (globalenv tp) id f' /\ SimplLocals.transf_function f = OK f' /\
      body_meets function_entry2 (setter_out (globalenv tp) s) f' (globalenv tp)) lean_setters l.
Proof.
  intros p tp T dbg DBG o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor
    po pt f1 f2 f3 l T1 T2 T3 OL C0 CTL O1 O2 O3 O4 CLL P0 A1 E1 A2 E2 A3 E3 EX.
  assert (CE: genv_cenv (globalenv tp) = genv_cenv (globalenv p)).
  { exact (SimplLocalsproof.comp_env_preserved _ _ (SimplLocalsproof.match_transf_program _ _ T)). }
  assert (OL': obj_layout (globalenv tp) obj rc cs other tag) by (unfold obj_layout in *; rewrite CE; exact OL).
  assert (CTL': ctor_layout (globalenv tp) obj cobj chdr objs) by (unfold ctor_layout in *; rewrite CE; exact CTL).
  assert (CLL': closure_layout (globalenv tp) obj clo hdr fn ar nf objs)
    by (unfold closure_layout in *; rewrite CE; exact CLL).
  destruct (at_simpl p tp T _ _ _ A1 E1) as (b1 & S1 & F1).
  destruct (at_simpl p tp T _ _ _ A2 E2) as (b2 & S2 & F2).
  destruct (at_simpl p tp T _ _ _ A3 E3) as (b3 & S3 & F3).
  assert (CP: callee (globalenv tp) cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default) objs_out).
  { exists b3, (obj_cptr_fn dbg po pt obj cobj objs tctor). split; [exact S3|]. split; [exact F3|].
    split; [reflexivity|].
    exact (obj_cptr_meets _ _ DBG po pt obj cobj chdr objs tctor b1 _ P0 C0 CTL' S1 F1 eq_refl
      (to_ctor_meets _ _ DBG po obj cobj)). }
  assert (TC: callee (globalenv tp) tc (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default) same_out).
  { exists b2, (to_ctor_fn dbg po obj clo). split; [exact S2|]. split; [exact F2|]. split; [reflexivity|].
    exact (to_ctor_meets _ _ DBG po obj clo). }
  apply (forall2_in _ _ _ _ _ _ EX).
  intros s [[[id f] i] v] IN EO. cbv beta iota delta [export_ok] in EO. cbv beta iota.
  destruct EO as (AS & E & N1 & N2 & N3 & N4 & N5 & N6).
  eexists. split; [exact (at_simpl p tp T _ _ _ AS E)|]. split; [exact E|].
  exact (setter_meets (globalenv tp) dbg DBG s IN o i v t1 obj cptr tc clo objs tag rc cs other hdr fn ar nf
    N1 N2 N3 N4 N5 N6 T1 T2 T3 OL' O1 O2 O3 O4 CLL' CP TC).
Qed.

(** ** The bodies run *)

(** THE RUN THROUGH A SETTER'S BODY: at every object [Vptr b ofs], index [n] and value [x] of the
    parameter type, every memory [m] whose Clight assignment of [x] at the setter's l-value is
    [m'], and every call continuation [k], [f] runs from its call to its return with no event
    and the result [Vundef] in [m']. *)
Definition setter_runs (ge: genv) (s: setter) (f: function) : Prop :=
  forall b ofs n x k m m', val_casted x (set_vty s) ->
  assign_loc (genv_cenv ge) (set_type s) m b (Ptrofs.add ofs (set_ofs s n)) (set_bf s) x m' ->
  is_call_cont k ->
  star (stepf function_entry2) ge (Callstate (Internal f) (set_args s (Vptr b ofs) n x) k m) E0
    (Returnstate Vundef k m').

(** A body that meets [setter_out s] runs ([setter_runs]): every setter, every function and
    every global environment. *)
Theorem setter_body_includes: forall ge s f,
  body_meets function_entry2 (setter_out ge s) f ge -> setter_runs ge s f.
Proof.
  intros ge s f B b ofs n x k m m' VC AL CC. unfold body_meets in B. eapply B; [|exact CC].
  unfold setter_out. exists b, ofs, n, x. split; [reflexivity|]. split; [exact VC|]. split; [exact AL|].
  split; reflexivity.
Qed.

(** ** The check as a boolean *)

(** Equality of Clight expressions and of a parameter or variable is decidable ([dec_b],
    [dec_b_ok], [unop_eq], [binop_eq] and [member_eq] are audit/bridge/rocq/ClightEq.v's). *)
Definition expr_eq: forall (a b: expr), {a = b} + {a <> b}.
Proof.
  decide equality; auto using Int.eq_dec, Int64.eq_dec, Floats.Float.eq_dec, Floats.Float32.eq_dec, ident_eq,
    type_eq, unop_eq, binop_eq.
Defined.

Definition idty_eq: forall (x y: ident * type), {x = y} + {x <> y}.
Proof. decide equality; auto using ident_eq, type_eq. Defined.

(** A boolean equality of Clight statements: [true] only at equal statements ([stmt_beq_ok]);
    [false] at a [switch], label or [goto], which no setter or callee body has. *)
Fixpoint stmt_beq (s t: statement) : bool :=
  match s, t with
  | Sskip, Sskip => true
  | Sassign a1 a2, Sassign b1 b2 => dec_b expr_eq a1 b1 && dec_b expr_eq a2 b2
  | Sset i a, Sset j b => dec_b ident_eq i j && dec_b expr_eq a b
  | Scall o a al, Scall o' b bl =>
      dec_b (@option_eq _ ident_eq) o o' && dec_b expr_eq a b && dec_b (@list_eq_dec _ expr_eq) al bl
  | Sbuiltin o ef tl al, Sbuiltin o' ef' tl' bl =>
      dec_b (@option_eq _ ident_eq) o o' && dec_b external_function_eq ef ef' &&
      dec_b typelist_eq tl tl' && dec_b (@list_eq_dec _ expr_eq) al bl
  | Ssequence s1 s2, Ssequence t1 t2 => stmt_beq s1 t1 && stmt_beq s2 t2
  | Sifthenelse a s1 s2, Sifthenelse b t1 t2 => dec_b expr_eq a b && stmt_beq s1 t1 && stmt_beq s2 t2
  | Sloop s1 s2, Sloop t1 t2 => stmt_beq s1 t1 && stmt_beq s2 t2
  | Sbreak, Sbreak => true
  | Scontinue, Scontinue => true
  | Sreturn o, Sreturn o' => dec_b (@option_eq _ expr_eq) o o'
  | _, _ => false
  end.

Ltac beq_inv := repeat match goal with
  | H: (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H: dec_b _ _ _ = true |- _ => apply dec_b_ok in H; subst
  end.

Lemma stmt_beq_ok: forall s t, stmt_beq s t = true -> s = t.
Proof.
  induction s; destruct t; cbn [stmt_beq]; intros H; try discriminate H; beq_inv; f_equal; auto.
Qed.

(** A boolean equality of Clight functions. *)
Definition fn_beq (f g: function) : bool :=
  dec_b type_eq (fn_return f) (fn_return g) && dec_b calling_convention_eq (fn_callconv f) (fn_callconv g) &&
  dec_b (@list_eq_dec _ idty_eq) (fn_params f) (fn_params g) &&
  dec_b (@list_eq_dec _ idty_eq) (fn_vars f) (fn_vars g) &&
  dec_b (@list_eq_dec _ idty_eq) (fn_temps f) (fn_temps g) && stmt_beq (fn_body f) (fn_body g).

Lemma fn_beq_ok: forall f g, fn_beq f g = true -> f = g.
Proof.
  intros [r c ps vs ts b] [r' c' ps' vs' ts' b'] H. unfold fn_beq in H.
  cbn [fn_return fn_callconv fn_params fn_vars fn_temps fn_body] in H. beq_inv.
  match goal with H: stmt_beq _ _ = true |- _ => apply stmt_beq_ok in H; subst end. reflexivity.
Qed.

(** The internal function at the symbol [id] of [p]. *)
Definition fn_at (p: program) (id: ident) : option function :=
  match Genv.find_symbol (globalenv p) id with
  | Some b => match Genv.find_funct_ptr (globalenv p) b with Some (Internal f) => Some f | _ => None end
  | None => None
  end.

Lemma fn_at_ok: forall p id f, fn_at p id = Some f -> at_sym (globalenv p) id f.
Proof.
  intros p id f. unfold fn_at.
  destruct (Genv.find_symbol (globalenv p) id) as [b|] eqn:S; [|intros E'; discriminate E'].
  destruct (Genv.find_funct_ptr (globalenv p) b) as [[h|]|] eqn:F; try (intros E'; discriminate E').
  intros E. injection E as <-. exists b. split; assumption.
Qed.

(** SimplLocals makes the function at [id] of [p] the function [g]. *)
Definition simpl_is (p: program) (id: ident) (g: function) : bool :=
  match fn_at p id with
  | Some f => match SimplLocals.transf_function f with OK f' => fn_beq f' g | Error _ => false end
  | None => false
  end.

Lemma simpl_is_ok: forall p id g, simpl_is p id g = true ->
  exists f, at_sym (globalenv p) id f /\ SimplLocals.transf_function f = OK g.
Proof.
  intros p id g. unfold simpl_is.
  destruct (fn_at p id) as [f|] eqn:A; [|intros E'; discriminate E'].
  destruct (SimplLocals.transf_function f) as [f'|] eqn:T; [|intros E'; discriminate E'].
  intros E. apply fn_beq_ok in E. subst f'. exists f. split; [apply fn_at_ok; exact A | exact T].
Qed.

Definition neb (x y: ident) : bool := negb (Pos.eqb x y).

Lemma neb_ok: forall x y, neb x y = true -> x <> y.
Proof. unfold neb. intros x y H E. subst y. rewrite Pos.eqb_refl in H. discriminate H. Qed.

(** The composites of [p]: [obj_layout], [ctor_layout] and [closure_layout] as booleans. *)
Definition obj_layout_ok (p: program) (obj rc cs other tag: ident) : bool :=
  match (prog_comp_env p) ! obj with
  | Some co => dec_b (@list_eq_dec _ member_eq) (co_members co) (obj_members rc cs other tag)
  | None => false
  end.

Lemma obj_layout_ok_sound: forall p obj rc cs other tag,
  obj_layout_ok p obj rc cs other tag = true -> obj_layout (globalenv p) obj rc cs other tag.
Proof.
  intros p obj rc cs other tag. unfold obj_layout_ok, obj_layout.
  change (genv_cenv (globalenv p)) with (prog_comp_env p).
  destruct ((prog_comp_env p) ! obj) as [co|]; [|intros E'; discriminate E'].
  intros E. apply dec_b_ok in E. exists co. split; [reflexivity | exact E].
Qed.

Definition ctor_layout_ok (p: program) (obj cobj hdr objs: ident) : bool :=
  match (prog_comp_env p) ! obj, (prog_comp_env p) ! cobj with
  | Some co, Some cco => dec_b zeq (co_sizeof co) lean_object_size &&
      dec_b (@list_eq_dec _ member_eq) (co_members cco)
        (Member_plain hdr (Tstruct obj noattr) :: Member_plain objs (tarray (tobj obj) 0) :: nil)
  | _, _ => false
  end.

Lemma ctor_layout_ok_sound: forall p obj cobj hdr objs,
  ctor_layout_ok p obj cobj hdr objs = true -> ctor_layout (globalenv p) obj cobj hdr objs.
Proof.
  intros p obj cobj hdr objs. unfold ctor_layout_ok, ctor_layout.
  change (genv_cenv (globalenv p)) with (prog_comp_env p).
  destruct ((prog_comp_env p) ! obj) as [co|]; [|intros E; discriminate E].
  destruct ((prog_comp_env p) ! cobj) as [cco|]; [|intros E; discriminate E].
  intros E. apply andb_prop in E as [S M]. apply dec_b_ok in S. apply dec_b_ok in M.
  exists co, cco. auto.
Qed.

Definition closure_layout_ok (p: program) (obj clo hdr fn ar nf objs: ident) : bool :=
  match (prog_comp_env p) ! obj, (prog_comp_env p) ! clo with
  | Some co, Some cco => dec_b zeq (co_sizeof co) lean_object_size &&
      dec_b (@list_eq_dec _ member_eq) (co_members cco) (clo_members obj hdr fn ar nf objs)
  | _, _ => false
  end.

Lemma closure_layout_ok_sound: forall p obj clo hdr fn ar nf objs,
  closure_layout_ok p obj clo hdr fn ar nf objs = true ->
  closure_layout (globalenv p) obj clo hdr fn ar nf objs.
Proof.
  intros p obj clo hdr fn ar nf objs. unfold closure_layout_ok, closure_layout.
  change (genv_cenv (globalenv p)) with (prog_comp_env p).
  destruct ((prog_comp_env p) ! obj) as [co|]; [|intros E; discriminate E].
  destruct ((prog_comp_env p) ! clo) as [cco|]; [|intros E; discriminate E].
  intros E. apply andb_prop in E as [S M]. apply dec_b_ok in S. apply dec_b_ok in M.
  exists co, cco. auto.
Qed.

(** An entry [(id, i, v)]: the setter at the symbol [id], with its index and value parameters. *)
Definition entry_ids (e: ident * function * ident * ident) : ident * ident * ident :=
  let '(id, _, i, v) := e in (id, i, v).

(** [export_ok] at each pair of [ss] and [l], as a boolean, at SimplLocals' debug wrapper. *)
Fixpoint entries_ok (p: program) (o t1 obj cptr tc clo objs tag: ident) (ss: list setter)
    (l: list (ident * ident * ident)) : bool :=
  match ss, l with
  | nil, nil => true
  | s :: ss', (id, i, v) :: l' =>
      simpl_is p id (setter_fn SimplLocals.add_debug_params s o i v t1 obj cptr tc clo objs tag) &&
      neb o i && neb o v && neb i v && neb o t1 && neb i t1 && neb v t1 &&
      entries_ok p o t1 obj cptr tc clo objs tag ss' l'
  | _, _ => false
  end.

Lemma entries_ok_sound: forall p o t1 obj cptr tc clo objs tag ss l,
  entries_ok p o t1 obj cptr tc clo objs tag ss l = true ->
  exists l', Forall2 (export_ok p SimplLocals.add_debug_params o t1 obj cptr tc clo objs tag) ss l' /\
    map entry_ids l' = l.
Proof.
  intros p o t1 obj cptr tc clo objs tag ss. induction ss as [|s ss IH]; intros [|[[id i] v] l] E;
    cbn [entries_ok] in E; try discriminate E.
  - exists nil. split; [constructor | reflexivity].
  - apply andb_prop in E as [E R]. apply andb_prop in E as [E N6]. apply andb_prop in E as [E N5].
    apply andb_prop in E as [E N4]. apply andb_prop in E as [E N3]. apply andb_prop in E as [E N2].
    apply andb_prop in E as [S N1].
    destruct (simpl_is_ok _ _ _ S) as (f & A & T).
    destruct (IH l R) as (l' & F & M).
    exists ((id, f, i, v) :: l'). split.
    + constructor; [|exact F]. cbv beta iota delta [export_ok].
      split; [exact A|]. split; [exact T|].
      repeat split; apply neb_ok; assumption.
    + cbn [map]. rewrite M. reflexivity.
Qed.

(** THE CHECK: at a program [p] (before SimplLocals) and the identifiers of [setters_meet_at]
    (the parameters [o] and the temporary [t1] of the setters; the composites [obj], [cobj],
    [clo] and their fields; the callees [cptr], [tc], [tctor] and their parameter [po] and
    temporary [pt]), and the list [l] of the nine setters' symbols with their index and value
    parameters, in the order of [lean_setters]: the identifiers are distinct as
    [setters_meet_at] asks, [p]'s composites are lean.h's, and SimplLocals makes the function
    at each symbol its body of this file or HelperBodies.v, at [SimplLocals.add_debug_params].
    Computable at a closed [p] (by [vm_compute] in both cases of [Compopts.debug]). *)
Definition setters_ok (p: program)
    (o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt: ident)
    (l: list (ident * ident * ident)) : bool :=
  neb tag rc && neb tag cs && neb tag other && obj_layout_ok p obj rc cs other tag &&
  neb objs chdr && ctor_layout_ok p obj cobj chdr objs &&
  neb objs hdr && neb objs fn && neb objs ar && neb objs nf &&
  closure_layout_ok p obj clo hdr fn ar nf objs && neb po pt &&
  simpl_is p tctor (to_ctor_fn SimplLocals.add_debug_params po obj cobj) &&
  simpl_is p tc (to_ctor_fn SimplLocals.add_debug_params po obj clo) &&
  simpl_is p cptr (obj_cptr_fn SimplLocals.add_debug_params po pt obj cobj objs tctor) &&
  entries_ok p o t1 obj cptr tc clo objs tag lean_setters l.

(** THE SOUNDNESS OF THE CHECK: at every program [p] and identifiers where [setters_ok] is
    [true], the premises of [setters_meet_at] hold at [p], at SimplLocals' debug wrapper, with
    the functions at the callees' symbols and an [export_ok] list whose entries are [l]. *)
Theorem setters_ok_sound: forall p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc
    tctor po pt l,
  setters_ok p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l = true ->
  (tag <> rc /\ tag <> cs /\ tag <> other /\ obj_layout (globalenv p) obj rc cs other tag /\
   objs <> chdr /\ ctor_layout (globalenv p) obj cobj chdr objs /\
   objs <> hdr /\ objs <> fn /\ objs <> ar /\ objs <> nf /\
   closure_layout (globalenv p) obj clo hdr fn ar nf objs /\ po <> pt) /\
  exists f1 f2 f3 l',
    at_sym (globalenv p) tctor f1 /\
    SimplLocals.transf_function f1 = OK (to_ctor_fn SimplLocals.add_debug_params po obj cobj) /\
    at_sym (globalenv p) tc f2 /\
    SimplLocals.transf_function f2 = OK (to_ctor_fn SimplLocals.add_debug_params po obj clo) /\
    at_sym (globalenv p) cptr f3 /\
    SimplLocals.transf_function f3 = OK (obj_cptr_fn SimplLocals.add_debug_params po pt obj cobj objs tctor) /\
    Forall2 (export_ok p SimplLocals.add_debug_params o t1 obj cptr tc clo objs tag) lean_setters l' /\
    map entry_ids l' = l.
Proof.
  intros p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l E.
  unfold setters_ok in E.
  apply andb_prop in E as [E EN]. apply andb_prop in E as [E C3]. apply andb_prop in E as [E C2].
  apply andb_prop in E as [E C1]. apply andb_prop in E as [E N12]. apply andb_prop in E as [E CL].
  apply andb_prop in E as [E N10]. apply andb_prop in E as [E N9]. apply andb_prop in E as [E N8].
  apply andb_prop in E as [E N7]. apply andb_prop in E as [E CT]. apply andb_prop in E as [E N5].
  apply andb_prop in E as [E OL]. apply andb_prop in E as [E N3]. apply andb_prop in E as [N1 N2].
  destruct (simpl_is_ok _ _ _ C1) as (f1 & A1 & E1).
  destruct (simpl_is_ok _ _ _ C2) as (f2 & A2 & E2).
  destruct (simpl_is_ok _ _ _ C3) as (f3 & A3 & E3).
  destruct (entries_ok_sound _ _ _ _ _ _ _ _ _ _ _ EN) as (l' & F & M).
  split.
  - split; [apply neb_ok; exact N1|]. split; [apply neb_ok; exact N2|].
    split; [apply neb_ok; exact N3|]. split; [apply obj_layout_ok_sound; exact OL|].
    split; [apply neb_ok; exact N5|]. split; [apply ctor_layout_ok_sound; exact CT|].
    split; [apply neb_ok; exact N7|]. split; [apply neb_ok; exact N8|].
    split; [apply neb_ok; exact N9|]. split; [apply neb_ok; exact N10|].
    split; [apply closure_layout_ok_sound; exact CL|]. apply neb_ok; exact N12.
  - exists f1, f2, f3, l'.
    exact (conj A1 (conj E1 (conj A2 (conj E2 (conj A3 (conj E3 (conj F M))))))).
Qed.

Lemma forall2_map: forall (A B C: Type) (P: A -> B -> Prop) (Q: A -> C -> Prop) (g: B -> C) l l',
  Forall2 P l l' -> (forall a b, P a b -> Q a (g b)) -> Forall2 Q l (map g l').
Proof. intros A B C P Q g l l' F H. induction F; constructor; auto. Qed.

(** THE SETTERS OF EVERY PROGRAM THAT PASSES THE CHECK: at every program [p] with [setters_ok]
    [true], every SimplLocals output [tp] of [p] (and the debug wrapper of SimplLocals, whose
    [debug_ok] is HelperExports.v's [debug_ok_simpl] at every global environment), each of the
    nine setters of [l] is at its symbol in [tp] a function that meets [setter_out] of its
    setter under [function_entry2].  [setters_meet_at] at [setters_ok_sound]. *)
Theorem setters_ok_meet: forall p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc
    tctor po pt l,
  setters_ok p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l = true ->
  SimplLocals.transf_program p = OK tp -> debug_ok (globalenv tp) SimplLocals.add_debug_params ->
  Forall2 (fun s e => let '(id, _, _) := e in exists f',
      at_sym (globalenv tp) id f' /\ body_meets function_entry2 (setter_out (globalenv tp) s) f' (globalenv tp))
    lean_setters l.
Proof.
  intros p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l C T DBG.
  destruct (setters_ok_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) as
    ((N1 & N2 & N3 & OL & N5 & CT & N7 & N8 & N9 & N10 & CL & N12) &
     f1 & f2 & f3 & l' & A1 & E1 & A2 & E2 & A3 & E3 & F & <-).
  pose proof (setters_meet_at p tp T _ DBG o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc
    tctor po pt f1 f2 f3 l' N1 N2 N3 OL N5 CT N7 N8 N9 N10 CL N12 A1 E1 A2 E2 A3 E3 F) as R.
  apply (forall2_map _ _ _ _ _ entry_ids _ _ R).
  intros s [[[id f] i] v] P. cbv beta iota delta [entry_ids] in P |- *.
  destruct P as (f' & A & _ & B). exists f'. split; assumption.
Qed.

(** THE RUNS OF THE SETTERS OF EVERY PROGRAM THAT PASSES THE CHECK: as [setters_ok_meet], and
    each of the nine runs through its body ([setter_runs], by [setter_body_includes]). *)
Theorem setters_ok_includes: forall p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr
    tc tctor po pt l,
  setters_ok p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l = true ->
  SimplLocals.transf_program p = OK tp -> debug_ok (globalenv tp) SimplLocals.add_debug_params ->
  Forall2 (fun s e => let '(id, _, _) := e in exists f',
      at_sym (globalenv tp) id f' /\ setter_runs (globalenv tp) s f') lean_setters l.
Proof.
  intros p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l C T DBG.
  apply (forall2_in _ _ _ _ _ _ (setters_ok_meet p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf
    objs cptr tc tctor po pt l C T DBG)).
  intros s [[id i] v] _ P. cbv beta iota in P |- *.
  destruct P as (f' & A & B). exists f'. split; [exact A | apply setter_body_includes; exact B].
Qed.
