(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's global definitions and programs
    ([AST.init_data], [AST.globvar], [AST.globdef], [Ctypes.member],
    [Ctypes.composite_definition] and [Ctypes.program]) and the imported Lean
    model [LeanCodegen.CompCert.V318.Clight.InitData], [GlobVar], [GlobDef],
    [Member], [CompositeDefinition] and [ProgramInput] (the overview is in
    README.md, "What it checks").

    - Members, struct-or-union tags and composite definitions are in bijection
      ([member_of_to], [member_to_of], [composite_of_to], [composite_to_of]).
    - An initializer [InitData.addressOf name offset] has an [Int] offset, which
      becomes [Ptrofs.repr offset].  [init_data_of_lean] is injective on the
      initializers whose offset is in [0, Ptrofs.modulus) ([offset_in_range],
      [init_data_of_lean_injective]); two [addressOf] initializers have the
      same image exactly when their names are equal and their offsets are
      congruent modulo [Ptrofs.modulus] ([init_data_of_lean_addressOf_eq]).
      Every CompCert initializer is the image of one with its offset in range
      ([init_data_of_lean_surjective]).
    - Global variables and global definitions: injective on the definitions
      whose initializers are in range; the image is every global variable and
      every function definition in the image of [fundef_of_lean]
      ([rocq/Function.v]).
    - A Lean [ProgramInput] becomes the [res Clight.program] of
      [Ctypes.make_program] applied to the translated fields
      ([program_of_lean]); [make_program] also checks the composite
      definitions and builds the composite environment.  Two inputs in range
      with the same program [p] are equal ([program_of_lean_injective]); every
      [p] whose function definitions are in the image of [fundef_of_lean] is
      [program_of_lean u = OK p] for some input [u] in range
      ([program_of_lean_surjective]).  The last step uses
      [Classical_Prop.proof_irrelevance] for the field [prog_comp_env_eq],
      which follows from [Classical_Prop.classic]. *)
From Stdlib Require Import ZArith NArith Lia Classical_Prop.
From compcert Require Import Coqlib Errors Integers Floats AST Ctypes Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function.

Local Abbreviation LPair := Bridge.ImportStep.Prod_inst3.
Local Abbreviation LList := Bridge.ImportStep.List_inst1.
Local Abbreviation LIdent := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Ident.
Local Abbreviation LCType := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType.
Local Abbreviation LInitData := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData.
Local Abbreviation LGlobVar := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobVar.
Local Abbreviation LGlobDef := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef.
Local Abbreviation LStructOrUnion := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_StructOrUnion.
Local Abbreviation LMember := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Member.
Local Abbreviation LCompositeDefinition :=
  Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CompositeDefinition.
Local Abbreviation LProgramInput := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput.

(** [list_of_lean f] is injective on the lists whose elements satisfy [P]
    when [f] is injective on [P]. *)
Lemma list_of_lean_injective_on {A B} (P : A -> Prop) (f : A -> B)
    (h : forall a b, P a -> P b -> f a = f b -> a = b) l1 l2 :
  Forall P (list_of_lean (fun a => a) l1) -> Forall P (list_of_lean (fun a => a) l2) ->
  list_of_lean f l1 = list_of_lean f l2 -> l1 = l2.
Proof.
  revert l2. induction l1 as [|x xs IH]; intros [|y ys]; cbn; intros h1 h2 e;
    try discriminate e; try reflexivity.
  inversion h1 as [|? ? hx hxs]; subst. inversion h2 as [|? ? hy hys]; subst.
  injection e as e1 e2. f_equal; [exact (h _ _ hx hy e1) | exact (IH _ hxs hys e2)].
Qed.

Lemma list_to_lean_forall {A B} (P : B -> Prop) (f : A -> B) (h : forall a, P (f a)) l :
  Forall P (list_of_lean (fun b => b) (list_to_lean f l)).
Proof. induction l; cbn; constructor; auto. Qed.

(** * Initializers *)

Definition init_data_to_lean (d : init_data) : LInitData :=
  match d with
  | Init_int8 i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int8 (uint32_to_lean i)
  | Init_int16 i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int16 (uint32_to_lean i)
  | Init_int32 i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int32 (uint32_to_lean i)
  | Init_int64 i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int64 (uint64_to_lean i)
  | Init_float32 f =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_float32 (uint32_to_lean (Float32.to_bits f))
  | Init_float64 f =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_float64 (uint64_to_lean (Float.to_bits f))
  | Init_space n => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_space (Z_to_lean n)
  | Init_addrof x o =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_addressOf (positive_to_lean x)
        (Z_to_lean (Ptrofs.unsigned o))
  end.

(** The translation of the exporter ([to_init_data],
    [audit/compcert/LeanClightRepresentation.v]): integers through their
    unsigned value, floats through their bits, offsets through [Ptrofs.repr]. *)
Definition init_data_of_lean (d : LInitData) : init_data :=
  match d with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int8 b => Init_int8 (uint32_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int16 b => Init_int16 (uint32_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int32 b => Init_int32 (uint32_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_int64 b => Init_int64 (uint64_of_lean b)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_float32 b =>
      Init_float32 (Float32.of_bits (uint32_of_lean b))
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_float64 b =>
      Init_float64 (Float.of_bits (uint64_of_lean b))
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_space n => Init_space (Z_of_lean n)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_addressOf x o =>
      Init_addrof (positive_of_lean x) (Ptrofs.repr (Z_of_lean o))
  end.

(** The offset of an [addressOf] initializer is in [0, Ptrofs.modulus)
    ([Ptrofs.modulus] is [2^64] on x86_64); the other initializers have no
    offset. *)
Definition offset_in_range (d : LInitData) : Prop :=
  match d with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_addressOf _ o =>
      (0 <= Z_of_lean o < Ptrofs.modulus)%Z
  | _ => True
  end.

Lemma ptrofs_modulus_eq : Ptrofs.modulus = (2 ^ 64)%Z.
Proof. reflexivity. Qed.

Lemma init_data_of_to d : init_data_of_lean (init_data_to_lean d) = d.
Proof.
  destruct d; cbn [init_data_to_lean init_data_of_lean];
    rewrite ?uint32_of_to, ?uint64_of_to, ?Float.of_to_bits, ?Float32.of_to_bits, ?Z_of_to,
      ?positive_of_to, ?Ptrofs.repr_unsigned; reflexivity.
Qed.

Lemma init_data_to_lean_in_range d : offset_in_range (init_data_to_lean d).
Proof. destruct d; cbn; trivial. rewrite Z_of_to. apply Ptrofs.unsigned_range. Qed.

Lemma init_data_to_of d : offset_in_range d -> init_data_to_lean (init_data_of_lean d) = d.
Proof.
  destruct d as [b|b|b|b|b|b|n|x o]; cbn [offset_in_range init_data_of_lean init_data_to_lean];
    intro h;
    rewrite ?Float.to_of_bits, ?Float32.to_of_bits, ?uint32_to_of, ?uint64_to_of, ?Z_to_of,
      ?positive_to_of; try reflexivity.
  rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
  rewrite Z_to_of. reflexivity.
Qed.

Lemma init_data_of_lean_injective d1 d2 :
  offset_in_range d1 -> offset_in_range d2 -> init_data_of_lean d1 = init_data_of_lean d2 -> d1 = d2.
Proof.
  intros h1 h2 e. rewrite <- (init_data_to_of d1 h1), <- (init_data_to_of d2 h2), e. reflexivity.
Qed.

Lemma init_data_of_lean_surjective d : exists u, offset_in_range u /\ init_data_of_lean u = d.
Proof.
  exists (init_data_to_lean d). split; [apply init_data_to_lean_in_range | apply init_data_of_to].
Qed.

(** Outside the range: two [addressOf] initializers have the same image
    exactly when their names are equal and their offsets are congruent modulo
    [Ptrofs.modulus]. *)
Lemma init_data_of_lean_addressOf_eq x1 o1 x2 o2 :
  init_data_of_lean (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_addressOf x1 o1) =
    init_data_of_lean (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_InitData_addressOf x2 o2) <->
  x1 = x2 /\ (Z_of_lean o1 mod Ptrofs.modulus = Z_of_lean o2 mod Ptrofs.modulus)%Z.
Proof.
  cbn [init_data_of_lean]. split.
  - intro e. injection e as e1 e2. split; [exact (positive_of_lean_injective _ _ e1)|].
    change (Ptrofs.unsigned (Ptrofs.repr (Z_of_lean o1)) = Ptrofs.unsigned (Ptrofs.repr (Z_of_lean o2)))
      in e2.
    rewrite !Ptrofs.unsigned_repr_eq in e2. exact e2.
  - intros [<- e]. f_equal.
    rewrite <- (Ptrofs.repr_unsigned (Ptrofs.repr (Z_of_lean o1))), Ptrofs.unsigned_repr_eq, e,
      <- Ptrofs.unsigned_repr_eq, Ptrofs.repr_unsigned.
    reflexivity.
Qed.

(** The initializers of a list are in range. *)
Definition offsets_in_range (l : LList LInitData) : Prop :=
  Forall offset_in_range (list_of_lean (fun d => d) l).

(** * Global variables and global definitions *)

Definition globvar_of_lean (v : LGlobVar LCType) : globvar type :=
  mkglobvar (type_of_lean (Bridge.ImportStep.info _ v))
    (list_of_lean init_data_of_lean (Bridge.ImportStep.initializers _ v))
    (bool_of_lean (Bridge.ImportStep.readonly _ v)) (bool_of_lean (Bridge.ImportStep.volatile0 _ v)).

Definition globvar_in_range (v : LGlobVar LCType) : Prop :=
  offsets_in_range (Bridge.ImportStep.initializers _ v).

Lemma bool_of_lean_injective b1 b2 : bool_of_lean b1 = bool_of_lean b2 -> b1 = b2.
Proof. intro e. rewrite <- (bool_to_of b1), <- (bool_to_of b2), e. reflexivity. Qed.

Lemma globvar_of_lean_injective v1 v2 :
  globvar_in_range v1 -> globvar_in_range v2 -> globvar_of_lean v1 = globvar_of_lean v2 -> v1 = v2.
Proof.
  unfold globvar_in_range, offsets_in_range. intros h1 h2 e.
  pose proof (f_equal (@gvar_info _) e) as e1. pose proof (f_equal (@gvar_init _) e) as e2.
  pose proof (f_equal (@gvar_readonly _) e) as e3. pose proof (f_equal (@gvar_volatile _) e) as e4.
  unfold globvar_of_lean in e1, e2, e3, e4.
  cbn [gvar_info gvar_init gvar_readonly gvar_volatile] in e1, e2, e3, e4.
  destruct v1, v2.
  cbn [Bridge.ImportStep.info Bridge.ImportStep.initializers Bridge.ImportStep.readonly
       Bridge.ImportStep.volatile0] in e1, e2, e3, e4, h1, h2.
  f_equal.
  - exact (type_of_lean_injective _ _ e1).
  - exact (list_of_lean_injective_on _ _ init_data_of_lean_injective _ _ h1 h2 e2).
  - exact (bool_of_lean_injective _ _ e3).
  - exact (bool_of_lean_injective _ _ e4).
Qed.

Definition globvar_to_lean (v : globvar type) : LGlobVar LCType :=
  Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobVar_mk _ (type_to_lean (gvar_info v))
    (list_to_lean init_data_to_lean (gvar_init v)) (bool_to_lean (gvar_readonly v))
    (bool_to_lean (gvar_volatile v)).

Lemma globvar_to_lean_in_range v : globvar_in_range (globvar_to_lean v).
Proof. apply list_to_lean_forall, init_data_to_lean_in_range. Qed.

Lemma globvar_of_to v : globvar_of_lean (globvar_to_lean v) = v.
Proof.
  destruct v as [i l r o]. unfold globvar_of_lean, globvar_to_lean.
  cbn [Bridge.ImportStep.info Bridge.ImportStep.initializers Bridge.ImportStep.readonly
       Bridge.ImportStep.volatile0 gvar_info gvar_init gvar_readonly gvar_volatile].
  rewrite type_of_to, (list_of_to _ _ init_data_of_to), !bool_of_to. reflexivity.
Qed.

Lemma globvar_of_lean_surjective v : exists u, globvar_in_range u /\ globvar_of_lean u = v.
Proof. exists (globvar_to_lean v). split; [apply globvar_to_lean_in_range | apply globvar_of_to]. Qed.

Definition globdef_of_lean (d : LGlobDef) : globdef fundef type :=
  match d with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_function f => Gfun (fundef_of_lean f)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_variable v => Gvar (globvar_of_lean v)
  end.

Definition globdef_in_range (d : LGlobDef) : Prop :=
  match d with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_function _ => True
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_variable v => globvar_in_range v
  end.

Local Opaque fundef_of_lean globvar_of_lean.
Lemma globdef_of_lean_injective d1 d2 :
  globdef_in_range d1 -> globdef_in_range d2 -> globdef_of_lean d1 = globdef_of_lean d2 -> d1 = d2.
Proof.
  destruct d1 as [f1|v1], d2 as [f2|v2]; cbn [globdef_of_lean globdef_in_range]; intros h1 h2 e;
    try discriminate e; f_equal.
  - apply fundef_of_lean_injective.
    exact (f_equal (fun d => match d with Gfun f => f | Gvar _ => fundef_of_lean f1 end) e).
  - apply (globvar_of_lean_injective _ _ h1 h2).
    exact (f_equal (fun d => match d with Gvar v => v | Gfun _ => globvar_of_lean v1 end) e).
Qed.
Local Transparent fundef_of_lean globvar_of_lean.

(** The function definitions in the image of [fundef_of_lean]
    ([fundef_of_lean_surjective]). *)
Definition fundef_from_lean (f : fundef) : Prop :=
  match f with
  | Internal g => builtins_from_lean (fn_body g)
  | External ef _ _ _ => exists e, ef_of_lean e = ef
  end.

Definition globdef_from_lean (d : globdef fundef type) : Prop :=
  match d with
  | Gfun f => fundef_from_lean f
  | Gvar _ => True
  end.

Lemma globdef_of_lean_surjective d :
  globdef_from_lean d -> exists u, globdef_in_range u /\ globdef_of_lean u = d.
Proof.
  destruct d as [f|v]; cbn [globdef_from_lean]; intro h.
  - destruct (fundef_of_lean_surjective f h) as [u eu].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_function u).
    split; [exact I|]. cbn [globdef_of_lean]. rewrite eu. reflexivity.
  - destruct (globvar_of_lean_surjective v) as (u & hu & eu).
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_GlobDef_variable u).
    split; [exact hu|]. cbn [globdef_of_lean]. rewrite eu. reflexivity.
Qed.

(** A definition of a program: its name and its global definition. *)
Definition entry_of_lean (e : LPair LIdent LGlobDef) : ident * globdef fundef type :=
  (positive_of_lean (Bridge.ImportStep.fst3 _ _ e), globdef_of_lean (Bridge.ImportStep.snd3 _ _ e)).

Definition entry_in_range (e : LPair LIdent LGlobDef) : Prop :=
  globdef_in_range (Bridge.ImportStep.snd3 _ _ e).

Lemma entry_of_lean_injective e1 e2 :
  entry_in_range e1 -> entry_in_range e2 -> entry_of_lean e1 = entry_of_lean e2 -> e1 = e2.
Proof.
  unfold entry_in_range, entry_of_lean. intros h1 h2 e.
  pose proof (f_equal fst e) as q1. pose proof (f_equal snd e) as q2. cbn [fst snd] in q1, q2.
  destruct e1 as [x1 d1], e2 as [x2 d2]. cbn [Bridge.ImportStep.fst3 Bridge.ImportStep.snd3] in *.
  f_equal; [exact (positive_of_lean_injective _ _ q1) | exact (globdef_of_lean_injective _ _ h1 h2 q2)].
Qed.

(** * Members and composite definitions *)

Definition struct_or_union_to_lean (s : struct_or_union) : LStructOrUnion :=
  match s with
  | Struct => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_StructOrUnion_struct
  | Union => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_StructOrUnion_union
  end.
Definition struct_or_union_of_lean (s : LStructOrUnion) : struct_or_union :=
  match s with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_StructOrUnion_struct => Struct
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_StructOrUnion_union => Union
  end.
Lemma struct_or_union_of_to s : struct_or_union_of_lean (struct_or_union_to_lean s) = s.
Proof. destruct s; reflexivity. Qed.
Lemma struct_or_union_to_of s : struct_or_union_to_lean (struct_or_union_of_lean s) = s.
Proof. destruct s; reflexivity. Qed.

Definition member_to_lean (m : member) : LMember :=
  match m with
  | Member_plain x t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Member_plain (positive_to_lean x) (type_to_lean t)
  | Member_bitfield x sz sg a w pad =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Member_bitfield (positive_to_lean x)
        (intsize_to_lean sz) (signedness_to_lean sg) (attr_to_lean a) (Z_to_lean w) (bool_to_lean pad)
  end.
Definition member_of_lean (m : LMember) : member :=
  match m with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Member_plain x t =>
      Member_plain (positive_of_lean x) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Member_bitfield x sz sg a w pad =>
      Member_bitfield (positive_of_lean x) (intsize_of_lean sz) (signedness_of_lean sg) (attr_of_lean a)
        (Z_of_lean w) (bool_of_lean pad)
  end.
Lemma member_of_to m : member_of_lean (member_to_lean m) = m.
Proof.
  destruct m; cbn [member_to_lean member_of_lean];
    rewrite ?positive_of_to, ?type_of_to, ?intsize_of_to, ?signedness_of_to, ?attr_of_to, ?Z_of_to,
      ?bool_of_to; reflexivity.
Qed.
Lemma member_to_of m : member_to_lean (member_of_lean m) = m.
Proof.
  destruct m; cbn [member_to_lean member_of_lean];
    rewrite ?positive_to_of, ?type_to_of, ?intsize_to_of, ?signedness_to_of, ?attr_to_of, ?Z_to_of,
      ?bool_to_of; reflexivity.
Qed.

Definition composite_to_lean (c : composite_definition) : LCompositeDefinition :=
  match c with
  | Composite x su ms a =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_mk (positive_to_lean x)
        (struct_or_union_to_lean su) (list_to_lean member_to_lean ms) (attr_to_lean a)
  end.
Definition composite_of_lean (c : LCompositeDefinition) : composite_definition :=
  Composite (positive_of_lean (Bridge.ImportStep.name c))
    (struct_or_union_of_lean (Bridge.ImportStep.kind c))
    (list_of_lean member_of_lean (Bridge.ImportStep.members c)) (attr_of_lean (Bridge.ImportStep.attr c)).
Lemma composite_of_to c : composite_of_lean (composite_to_lean c) = c.
Proof.
  destruct c. unfold composite_of_lean, composite_to_lean.
  cbn [Bridge.ImportStep.name Bridge.ImportStep.kind Bridge.ImportStep.members Bridge.ImportStep.attr].
  rewrite positive_of_to, struct_or_union_of_to, (list_of_to _ _ member_of_to), attr_of_to.
  reflexivity.
Qed.
Lemma composite_to_of c : composite_to_lean (composite_of_lean c) = c.
Proof.
  unfold composite_of_lean, composite_to_lean.
  rewrite positive_to_of, struct_or_union_to_of, (list_to_of _ _ member_to_of), attr_to_of.
  reflexivity.
Qed.
Lemma composite_of_lean_injective c1 c2 : composite_of_lean c1 = composite_of_lean c2 -> c1 = c2.
Proof. intro e. rewrite <- (composite_to_of c1), <- (composite_to_of c2), e. reflexivity. Qed.

(** * Programs *)

(** [Ctypes.make_program] (a [Program Definition]) is a dependent match on
    [build_composite_env types].  The next two lemmas compute such a match: an
    [OK] result comes from the [OK] branch, an [Error] result from the [Error]
    branch. *)
Lemma res_match_ok {A B : Type} (x : res A) (f : forall a, OK a = x -> res B) (b : B) :
  match x as y return (y = x -> res B) with OK a => f a | Error e => fun _ => Error e end eq_refl =
    OK b ->
  exists a (h : OK a = x), f a h = OK b.
Proof. destruct x as [a|e]; intro h; [exists a, eq_refl; exact h | discriminate h]. Qed.

Lemma res_match_error {A B : Type} (x : res A) (f : forall a, OK a = x -> B) (e : errmsg) :
  match x as y return (y = x -> res B) with OK a => fun h => OK (f a h) | Error e => fun _ => Error e end
    eq_refl = Error e ->
  x = Error e.
Proof. destruct x as [a|e']; intro h; [discriminate h | injection h as <-; reflexivity]. Qed.

Lemma make_program_fields {F : Type} types defs public main (p : Ctypes.program F) :
  make_program types defs public main = OK p ->
  prog_types p = types /\ prog_defs p = defs /\ prog_public p = public /\ prog_main p = main /\
  build_composite_env types = OK (prog_comp_env p).
Proof.
  unfold make_program. cbv zeta. intro h. apply res_match_ok in h.
  destruct h as (ce & e & h). injection h as <-. cbn. auto.
Qed.

Lemma make_program_error {F : Type} types (defs : list (ident * globdef (Ctypes.fundef F) type))
    public main e :
  make_program types defs public main = Error e -> build_composite_env types = Error e.
Proof. unfold make_program. cbv zeta. apply res_match_error. Qed.

(** Two programs with the same fields are equal: the field [prog_comp_env_eq]
    is a proof, and [Classical_Prop.proof_irrelevance] identifies them. *)
Lemma program_eq_fields {F : Type} (p q : Ctypes.program F) :
  prog_defs p = prog_defs q -> prog_public p = prog_public q -> prog_main p = prog_main q ->
  prog_types p = prog_types q -> prog_comp_env p = prog_comp_env q -> p = q.
Proof.
  destruct p as [d1 pb1 m1 t1 c1 E1], q as [d2 pb2 m2 t2 c2 E2]; cbn; intros; subst.
  f_equal. apply proof_irrelevance.
Qed.

Lemma make_program_of_program {F : Type} (p : Ctypes.program F) :
  make_program (prog_types p) (prog_defs p) (prog_public p) (prog_main p) = OK p.
Proof.
  destruct (make_program (prog_types p) (prog_defs p) (prog_public p) (prog_main p)) as [q|e] eqn:m.
  - f_equal. apply make_program_fields in m. destruct m as (t & d & pb & mn & E).
    pose proof (prog_comp_env_eq p) as E'. rewrite E' in E. injection E as E.
    apply program_eq_fields; congruence.
  - apply make_program_error in m. rewrite (prog_comp_env_eq p) in m. discriminate m.
Qed.

(** The program of a Lean [ProgramInput]: [Ctypes.make_program] applied to
    the translated composite definitions, definitions, public names and main
    function. *)
Definition program_of_lean (u : LProgramInput) : res program :=
  make_program (list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u))
    (list_of_lean entry_of_lean (Bridge.ImportStep.definitions u))
    (list_of_lean positive_of_lean (Bridge.ImportStep.publicNames u))
    (positive_of_lean (Bridge.ImportStep.main u)).

(** The initializers of every global variable of the input are in range. *)
Definition program_in_range (u : LProgramInput) : Prop :=
  Forall entry_in_range (list_of_lean (fun e => e) (Bridge.ImportStep.definitions u)).

Theorem program_of_lean_injective u1 u2 p :
  program_in_range u1 -> program_in_range u2 ->
  program_of_lean u1 = OK p -> program_of_lean u2 = OK p -> u1 = u2.
Proof.
  unfold program_in_range, program_of_lean. intros h1 h2 m1 m2.
  apply make_program_fields in m1. apply make_program_fields in m2.
  destruct m1 as (t1 & d1 & p1 & n1 & _), m2 as (t2 & d2 & p2 & n2 & _).
  destruct u1, u2.
  cbn [Bridge.ImportStep.compositeTypes Bridge.ImportStep.definitions Bridge.ImportStep.publicNames
       Bridge.ImportStep.main] in *.
  f_equal.
  - apply (list_of_lean_injective _ composite_of_lean_injective). congruence.
  - apply (list_of_lean_injective_on _ _ entry_of_lean_injective _ _ h1 h2). congruence.
  - apply (list_of_lean_injective _ positive_of_lean_injective). congruence.
  - apply positive_of_lean_injective. congruence.
Qed.

(** Every program whose function definitions are in the image of
    [fundef_of_lean] is the program of a Lean input in range. *)
Theorem program_of_lean_surjective (p : program) :
  Forall (fun e => globdef_from_lean (snd e)) (prog_defs p) ->
  exists u, program_in_range u /\ program_of_lean u = OK p.
Proof.
  intro h.
  assert (hd : exists l, Forall entry_in_range (list_of_lean (fun e => e) l) /\
                    list_of_lean entry_of_lean l = prog_defs p).
  { clear -h. induction (prog_defs p) as [|[x d] defs IH]; inversion h as [|? ? hx hdefs]; subst.
    - exists (Bridge.ImportStep.List_nil_inst1 _). split; [constructor | reflexivity].
    - destruct (IH hdefs) as (l & hl & el). destruct (globdef_of_lean_surjective d hx) as (u & hu & eu).
      exists (Bridge.ImportStep.List_cons_inst1 _ (Bridge.ImportStep.Prod_mk_inst3 _ _ (positive_to_lean x) u) l).
      split.
      + cbn. constructor; [exact hu | exact hl].
      + cbn [list_of_lean]. rewrite el.
        unfold entry_of_lean. cbn [Bridge.ImportStep.fst3 Bridge.ImportStep.snd3].
        rewrite positive_of_to, eu. reflexivity. }
  destruct hd as (l & hl & el).
  exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput_mk
    (list_to_lean composite_to_lean (prog_types p)) l
    (list_to_lean positive_to_lean (prog_public p)) (positive_to_lean (prog_main p))).
  split; [exact hl|].
  unfold program_of_lean.
  cbn [Bridge.ImportStep.compositeTypes Bridge.ImportStep.definitions Bridge.ImportStep.publicNames
       Bridge.ImportStep.main].
  rewrite (list_of_to _ _ composite_of_to), el, (list_of_to _ _ positive_of_to), positive_of_to.
  apply make_program_of_program.
Qed.
