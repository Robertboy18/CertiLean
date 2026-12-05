(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Comparing two Clight programs up to names (C4, audit/bridge/frontend/README.md)

    Boolean equalities on CompCert 3.18's Clight syntax ([type_b], [expr_b], [stmt_b],
    [function_b], [globdef_b], [composite_b], [program_b]), a renaming of every identifier of a
    program ([rn_*]), and the normalizations of [classify_function]: identifiers renamed by
    name, then temporaries numbered by their first use, then [Sskip] removed from sequences and
    [Ssequence] reassociated.  [classify] gives, for each global name of one program, how its
    definition compares with the definition of the same name in the other program.  The
    booleans only decide; nothing here is used in a proof of the compiler. *)

From Stdlib Require Import String Ascii List ZArith Bool.
From compcert Require Import Coqlib Maps Errors Integers Floats AST Ctypes Cop Clight.
From Bridge Require Import ClightEq LeanIdent.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope string_scope.

Definition su_eq : forall x y : struct_or_union, {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition init_data_eq : forall x y : init_data, {x = y} + {x <> y}.
Proof.
  decide equality; auto using ident_eq, zeq, Int.eq_dec, Int64.eq_dec, Float.eq_dec,
    Float32.eq_dec, Ptrofs.eq_dec.
Defined.

Definition type_b := dec_b type_eq.
Definition ident_b := Pos.eqb.
Definition ef_b := dec_b external_function_eq.
Definition cc_b := dec_b calling_convention_eq.
Definition attr_b := dec_b attr_eq.

Fixpoint list_b {A} (f : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | a :: r, b :: s => f a b && list_b f r s
  | _, _ => false
  end.

Definition option_b {A} (f : A -> A -> bool) (o1 o2 : option A) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => f a b
  | _, _ => false
  end.

Definition pair_b {A B} (f : A -> A -> bool) (g : B -> B -> bool) (x y : A * B) : bool :=
  f (fst x) (fst y) && g (snd x) (snd y).

Fixpoint expr_b (a b : expr) : bool :=
  match a, b with
  | Econst_int i t, Econst_int j u => dec_b Int.eq_dec i j && type_b t u
  | Econst_float i t, Econst_float j u => dec_b Float.eq_dec i j && type_b t u
  | Econst_single i t, Econst_single j u => dec_b Float32.eq_dec i j && type_b t u
  | Econst_long i t, Econst_long j u => dec_b Int64.eq_dec i j && type_b t u
  | Evar x t, Evar y u => ident_b x y && type_b t u
  | Etempvar x t, Etempvar y u => ident_b x y && type_b t u
  | Ederef e t, Ederef f u => expr_b e f && type_b t u
  | Eaddrof e t, Eaddrof f u => expr_b e f && type_b t u
  | Eunop o e t, Eunop p f u => dec_b unop_eq o p && expr_b e f && type_b t u
  | Ebinop o e1 e2 t, Ebinop p f1 f2 u =>
      dec_b binop_eq o p && expr_b e1 f1 && expr_b e2 f2 && type_b t u
  | Ecast e t, Ecast f u => expr_b e f && type_b t u
  | Efield e x t, Efield f y u => expr_b e f && ident_b x y && type_b t u
  | Esizeof t1 t2, Esizeof u1 u2 => type_b t1 u1 && type_b t2 u2
  | Ealignof t1 t2, Ealignof u1 u2 => type_b t1 u1 && type_b t2 u2
  | _, _ => false
  end.

Fixpoint stmt_b (a b : statement) {struct a} : bool :=
  match a, b with
  | Sskip, Sskip => true
  | Sassign e1 e2, Sassign f1 f2 => expr_b e1 f1 && expr_b e2 f2
  | Sset x e, Sset y f => ident_b x y && expr_b e f
  | Scall o e l, Scall p f m => option_b ident_b o p && expr_b e f && list_b expr_b l m
  | Sbuiltin o ef tl l, Sbuiltin p eg ul m =>
      option_b ident_b o p && ef_b ef eg && list_b type_b tl ul && list_b expr_b l m
  | Ssequence s1 s2, Ssequence t1 t2 => stmt_b s1 t1 && stmt_b s2 t2
  | Sifthenelse e s1 s2, Sifthenelse f t1 t2 => expr_b e f && stmt_b s1 t1 && stmt_b s2 t2
  | Sloop s1 s2, Sloop t1 t2 => stmt_b s1 t1 && stmt_b s2 t2
  | Sbreak, Sbreak => true
  | Scontinue, Scontinue => true
  | Sreturn o, Sreturn p => option_b expr_b o p
  | Sswitch e ls, Sswitch f lt => expr_b e f && lstmt_b ls lt
  | Slabel l s, Slabel m t => ident_b l m && stmt_b s t
  | Sgoto l, Sgoto m => ident_b l m
  | _, _ => false
  end
with lstmt_b (a b : labeled_statements) {struct a} : bool :=
  match a, b with
  | LSnil, LSnil => true
  | LScons z s r, LScons y t q => option_b Z.eqb z y && stmt_b s t && lstmt_b r q
  | _, _ => false
  end.

Definition vars_b := list_b (pair_b ident_b type_b).

Definition function_b (f g : function) : bool :=
  type_b (fn_return f) (fn_return g) && cc_b (fn_callconv f) (fn_callconv g) &&
  vars_b (fn_params f) (fn_params g) && vars_b (fn_vars f) (fn_vars g) &&
  vars_b (fn_temps f) (fn_temps g) && stmt_b (fn_body f) (fn_body g).

Definition fundef_b (f g : fundef) : bool :=
  match f, g with
  | Internal f, Internal g => function_b f g
  | External ef targs tres cc, External eg uargs ures cd =>
      ef_b ef eg && list_b type_b targs uargs && type_b tres ures && cc_b cc cd
  | _, _ => false
  end.

Definition globvar_b (v w : globvar type) : bool :=
  type_b (gvar_info v) (gvar_info w) && list_b (dec_b init_data_eq) (gvar_init v) (gvar_init w) &&
  Bool.eqb (gvar_readonly v) (gvar_readonly w) && Bool.eqb (gvar_volatile v) (gvar_volatile w).

Definition globdef_b (d e : globdef fundef type) : bool :=
  match d, e with
  | Gfun f, Gfun g => fundef_b f g
  | Gvar v, Gvar w => globvar_b v w
  | _, _ => false
  end.

Definition composite_b (c d : composite_definition) : bool :=
  match c, d with
  | Composite i su m a, Composite j sv n b =>
      ident_b i j && dec_b su_eq su sv && list_b (dec_b member_eq) m n && attr_b a b
  end.

Definition defs_b := list_b (pair_b ident_b globdef_b).

(** The boolean equality of two programs: their definitions, public names, [main] and
    composite definitions (the composite environment is a function of the latter). *)
Definition program_b (p q : program) : bool :=
  defs_b (prog_defs p) (prog_defs q) && list_b ident_b (prog_public p) (prog_public q) &&
  ident_b (prog_main p) (prog_main q) && list_b composite_b (prog_types p) (prog_types q).

(** * Renaming *)

Section Rename.
Variable r : ident -> ident.

Fixpoint rn_type (t : type) : type :=
  match t with
  | Tpointer u a => Tpointer (rn_type u) a
  | Tarray u n a => Tarray (rn_type u) n a
  | Tfunction args res cc => Tfunction (map rn_type args) (rn_type res) cc
  | Tstruct id a => Tstruct (r id) a
  | Tunion id a => Tunion (r id) a
  | _ => t
  end.

Fixpoint rn_expr (e : expr) : expr :=
  match e with
  | Econst_int i t => Econst_int i (rn_type t)
  | Econst_float i t => Econst_float i (rn_type t)
  | Econst_single i t => Econst_single i (rn_type t)
  | Econst_long i t => Econst_long i (rn_type t)
  | Evar x t => Evar (r x) (rn_type t)
  | Etempvar x t => Etempvar (r x) (rn_type t)
  | Ederef e t => Ederef (rn_expr e) (rn_type t)
  | Eaddrof e t => Eaddrof (rn_expr e) (rn_type t)
  | Eunop o e t => Eunop o (rn_expr e) (rn_type t)
  | Ebinop o e1 e2 t => Ebinop o (rn_expr e1) (rn_expr e2) (rn_type t)
  | Ecast e t => Ecast (rn_expr e) (rn_type t)
  | Efield e x t => Efield (rn_expr e) (r x) (rn_type t)
  | Esizeof t1 t2 => Esizeof (rn_type t1) (rn_type t2)
  | Ealignof t1 t2 => Ealignof (rn_type t1) (rn_type t2)
  end.

Fixpoint rn_stmt (s : statement) : statement :=
  match s with
  | Sskip => Sskip
  | Sassign e1 e2 => Sassign (rn_expr e1) (rn_expr e2)
  | Sset x e => Sset (r x) (rn_expr e)
  | Scall o e l => Scall (option_map r o) (rn_expr e) (map rn_expr l)
  | Sbuiltin o ef tl l => Sbuiltin (option_map r o) ef (map rn_type tl) (map rn_expr l)
  | Ssequence s1 s2 => Ssequence (rn_stmt s1) (rn_stmt s2)
  | Sifthenelse e s1 s2 => Sifthenelse (rn_expr e) (rn_stmt s1) (rn_stmt s2)
  | Sloop s1 s2 => Sloop (rn_stmt s1) (rn_stmt s2)
  | Sbreak => Sbreak
  | Scontinue => Scontinue
  | Sreturn o => Sreturn (option_map rn_expr o)
  | Sswitch e ls => Sswitch (rn_expr e) (rn_lstmt ls)
  | Slabel l s => Slabel (r l) (rn_stmt s)
  | Sgoto l => Sgoto (r l)
  end
with rn_lstmt (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons z s rest => LScons z (rn_stmt s) (rn_lstmt rest)
  end.

Definition rn_vars (l : list (ident * type)) : list (ident * type) :=
  map (fun x => (r (fst x), rn_type (snd x))) l.

Definition rn_function (f : function) : function :=
  mkfunction (rn_type (fn_return f)) (fn_callconv f) (rn_vars (fn_params f))
    (rn_vars (fn_vars f)) (rn_vars (fn_temps f)) (rn_stmt (fn_body f)).

Definition rn_fundef (f : fundef) : fundef :=
  match f with
  | Internal f => Internal (rn_function f)
  | External ef targs tres cc => External ef (map rn_type targs) (rn_type tres) cc
  end.

Definition rn_init (i : init_data) : init_data :=
  match i with
  | Init_addrof x o => Init_addrof (r x) o
  | _ => i
  end.

Definition rn_globdef (d : globdef fundef type) : globdef fundef type :=
  match d with
  | Gfun f => Gfun (rn_fundef f)
  | Gvar v => Gvar (mkglobvar (rn_type (gvar_info v)) (map rn_init (gvar_init v))
                     (gvar_readonly v) (gvar_volatile v))
  end.

Definition rn_member (m : member) : member :=
  match m with
  | Member_plain x t => Member_plain (r x) (rn_type t)
  | Member_bitfield x sz sg a w p => Member_bitfield (r x) sz sg a w p
  end.

Definition rn_composite (c : composite_definition) : composite_definition :=
  match c with
  | Composite i su m a => Composite (r i) su (map rn_member m) a
  end.

End Rename.

(** A renaming given by a list of pairs; identifiers not in the list are kept. *)
Definition table_map (l : list (ident * ident)) : PTree.t ident :=
  fold_left (fun m x => PTree.set (fst x) (snd x) m) l (PTree.empty ident).

Definition rename_with (m : PTree.t ident) (x : ident) : ident :=
  match PTree.get x m with Some y => y | None => x end.

(** * Temporaries numbered by first use *)

Fixpoint temps_expr (e : expr) (acc : list ident) : list ident :=
  match e with
  | Etempvar x _ => x :: acc
  | Ederef e _ | Eaddrof e _ | Eunop _ e _ | Ecast e _ | Efield e _ _ => temps_expr e acc
  | Ebinop _ e1 e2 _ => temps_expr e2 (temps_expr e1 acc)
  | _ => acc
  end.

Definition temps_exprs (l : list expr) (acc : list ident) : list ident :=
  fold_left (fun a e => temps_expr e a) l acc.

Definition temps_opt (o : option ident) (acc : list ident) : list ident :=
  match o with Some x => x :: acc | None => acc end.

Fixpoint temps_stmt (s : statement) (acc : list ident) : list ident :=
  match s with
  | Sassign e1 e2 => temps_expr e2 (temps_expr e1 acc)
  | Sset x e => temps_expr e (x :: acc)
  | Scall o e l => temps_exprs l (temps_expr e (temps_opt o acc))
  | Sbuiltin o _ _ l => temps_exprs l (temps_opt o acc)
  | Ssequence s1 s2 | Sloop s1 s2 => temps_stmt s2 (temps_stmt s1 acc)
  | Sifthenelse e s1 s2 => temps_stmt s2 (temps_stmt s1 (temps_expr e acc))
  | Sreturn (Some e) => temps_expr e acc
  | Sswitch e ls => temps_lstmt ls (temps_expr e acc)
  | Slabel _ s => temps_stmt s acc
  | _ => acc
  end
with temps_lstmt (ls : labeled_statements) (acc : list ident) : list ident :=
  match ls with
  | LSnil => acc
  | LScons _ s rest => temps_lstmt rest (temps_stmt s acc)
  end.

Definition dedup (l : list ident) : list ident :=
  rev (fold_left (fun acc x => if existsb (Pos.eqb x) acc then acc else x :: acc) l []).

(** The temporaries of [f] in order of first use in the body, then the unused ones in the
    order of [fn_temps], mapped to [xI 1], [xI 2], ... (odd: the identifiers of the source
    names, [lean_source_ident], are even). *)
Definition temp_order (f : function) : list ident :=
  let declared := map fst (fn_temps f) in
  let used := filter (fun x => existsb (Pos.eqb x) declared) (rev (temps_stmt (fn_body f) [])) in
  dedup (used ++ declared).

Fixpoint number_from (k : positive) (l : list ident) : list (ident * ident) :=
  match l with
  | [] => []
  | x :: rest => (x, xI k) :: number_from (Pos.succ k) rest
  end.

Definition sort_vars (l : list (ident * type)) : list (ident * type) :=
  let fix insert (x : ident * type) (l : list (ident * type)) :=
    match l with
    | [] => [x]
    | y :: rest => if Pos.ltb (fst x) (fst y) then x :: l else y :: insert x rest
    end in
  fold_right insert [] l.

Definition canon_temps (f : function) : function :=
  let m := table_map (number_from xH (temp_order f)) in
  let g := rn_function (rename_with m) f in
  mkfunction (fn_return g) (fn_callconv g) (fn_params g) (fn_vars g) (sort_vars (fn_temps g))
    (fn_body g).

(** * [Sskip] and the association of sequences *)

Fixpoint build_seq (l : list statement) : statement :=
  match l with
  | [] => Sskip
  | [x] => x
  | x :: rest => Ssequence x (build_seq rest)
  end.

(** The statements of a sequence without [Sskip], flattened, each normalized inside. *)
Fixpoint norm_list (s : statement) : list statement :=
  match s with
  | Sskip => []
  | Ssequence s1 s2 => norm_list s1 ++ norm_list s2
  | Sifthenelse e s1 s2 => [Sifthenelse e (build_seq (norm_list s1)) (build_seq (norm_list s2))]
  | Sloop s1 s2 => [Sloop (build_seq (norm_list s1)) (build_seq (norm_list s2))]
  | Sswitch e ls => [Sswitch e (norm_lseq ls)]
  | Slabel l s => [Slabel l (build_seq (norm_list s))]
  | _ => [s]
  end
with norm_lseq (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons z s rest => LScons z (build_seq (norm_list s)) (norm_lseq rest)
  end.

Definition norm_seq (s : statement) : statement := build_seq (norm_list s).

Definition norm_function (f : function) : function :=
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f) (fn_temps f)
    (norm_seq (fn_body f)).

(** * Classification of the definitions of one name *)

Definition fundef_kind (d : globdef fundef type) : string :=
  match d with
  | Gfun (Internal _) => "internal"
  | Gfun (External (EF_external _ _) _ _ _) => "external"
  | Gfun (External (EF_runtime _ _) _ _ _) => "runtime"
  | Gfun (External (EF_builtin _ _) _ _ _) => "builtin"
  | Gfun (External _ _ _ _) => "other-external"
  | Gvar _ => "variable"
  end.

(** [d] is the renamed definition of the first program, [e] the definition of the second. *)
Definition classify_def (d e : globdef fundef type) : string :=
  match d, e with
  | Gfun (Internal f), Gfun (Internal g) =>
      if function_b f g then "equal"
      else if function_b (canon_temps f) (canon_temps g) then "temporaries"
      else if function_b (norm_function (canon_temps f)) (norm_function (canon_temps g))
      then "temporaries+skip"
      else if type_b (fn_return f) (fn_return g) && cc_b (fn_callconv f) (fn_callconv g) &&
              vars_b (fn_params f) (fn_params g)
      then if vars_b (fn_vars f) (fn_vars g) then "body" else "vars+body"
      else "signature"
  | Gfun (External ef targs tres cc), Gfun (External eg uargs ures cd) =>
      if fundef_b (External ef targs tres cc) (External eg uargs ures cd) then "equal"
      else if list_b type_b targs uargs && type_b tres ures && cc_b cc cd then "external-function"
      else "external-signature"
  | Gvar v, Gvar w =>
      if globvar_b v w then "equal"
      else if type_b (gvar_info v) (gvar_info w) then "initializer" else "variable-type"
  | _, _ => String.append "kind:" (String.append (fundef_kind d) (String.append "/" (fundef_kind e)))
  end.

Definition defs := list (ident * globdef fundef type).

Definition present {A} (m : PTree.t A) (i : ident) : bool :=
  match PTree.get i m with Some _ => true | None => false end.

(** For each definition of [p] (renamed by [r]): its identifier in [p], its identifier after
    renaming, its kind and its class ("only-first" when [q] has no definition of that
    identifier). *)
Definition classify (r : ident -> ident) (p q : defs) : list (ident * ident * string * string) :=
  let qm := PTree_Properties.of_list q in
  map (fun x =>
         let i := r (fst x) in
         let d := rn_globdef r (snd x) in
         (fst x, i, fundef_kind d,
          match PTree.get i qm with
          | Some e => classify_def d e
          | None => "only-first"
          end))
      p.

(** The definitions of [q] whose identifier no definition of [p] has after renaming. *)
Definition only_second (r : ident -> ident) (p q : defs) : list (ident * string) :=
  let pm := PTree_Properties.of_list (map (fun x => (r (fst x), tt)) p) in
  map (fun x => (fst x, fundef_kind (snd x))) (filter (fun x => negb (present pm (fst x))) q).

(** The identifiers that both programs define, in the order of each, and whether the two
    orders agree. *)
Definition common_order (r : ident -> ident) (p q : defs) : bool * list ident * list ident :=
  let pm := PTree_Properties.of_list (map (fun x => (r (fst x), tt)) p) in
  let qm := PTree_Properties.of_list q in
  let a := filter (present qm) (map (fun x => r (fst x)) p) in
  let b := filter (present pm) (map fst q) in
  (list_b ident_b a b, a, b).

Definition composite_id (c : composite_definition) : ident :=
  match c with Composite i _ _ _ => i end.

(** For each composite of [p] (renamed): its identifier after renaming and its class. *)
Definition classify_composites (r : ident -> ident) (p q : list composite_definition)
    : list (ident * string) :=
  map (fun c =>
         let c' := rn_composite r c in
         (composite_id c',
          match find (fun d => ident_b (composite_id d) (composite_id c')) q with
          | Some d => if composite_b c' d then "equal" else "members"
          | None => "only-first"
          end))
      p.

Definition only_second_composites (r : ident -> ident) (p q : list composite_definition)
    : list ident :=
  let ids := map (fun c => r (composite_id c)) p in
  filter (fun i => negb (existsb (ident_b i) ids)) (map composite_id q).

(** The public names of [p] (renamed) that [q] lacks, and those of [q] that [p] lacks. *)
Definition public_diff (r : ident -> ident) (p q : list ident) : list ident * list ident :=
  let p' := map r p in
  (filter (fun i => negb (existsb (ident_b i) q)) p', filter (fun i => negb (existsb (ident_b i) p')) q).

(** The renaming of an exported program: each named identifier to Lean's identifier of its
    name; the temporaries ([_t'n]) keep their numbers. *)
Definition export_renaming (names : list (ident * string)) : ident -> ident :=
  rename_with (table_map (map (fun x => (fst x, lean_source_ident (snd x))) names)).
