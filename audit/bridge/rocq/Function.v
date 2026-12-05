(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's Clight functions ([Clight.function]
    and [Clight.fundef]) and the imported Lean model
    [LeanCodegen.CompCert.V318.Clight.Function] and [Fundef] (the overview is
    in README.md, "What it checks").

    As for statements ([rocq/Stmt.v]), the translation goes from Lean to
    CompCert and is injective ([function_of_lean_injective],
    [fundef_of_lean_injective]); a CompCert function or function definition is
    in its image when its external functions are
    ([function_of_lean_surjective], [fundef_of_lean_surjective]). *)
From Stdlib Require Import ZArith NArith Lia.
From compcert Require Import Coqlib AST Ctypes Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt.

Local Abbreviation LPair := Bridge.ImportStep.Prod_inst3.
Local Abbreviation LIdent := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Ident.
Local Abbreviation LCType := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType.
Local Abbreviation LFunction := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Function.
Local Abbreviation LFundef := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef.

Lemma type_of_lean_injective t1 t2 : type_of_lean t1 = type_of_lean t2 -> t1 = t2.
Proof. intro e. rewrite <- (type_to_of t1), <- (type_to_of t2), e. reflexivity. Qed.
Lemma cc_of_lean_injective c1 c2 : cc_of_lean c1 = cc_of_lean c2 -> c1 = c2.
Proof. intro e. rewrite <- (cc_to_of c1), <- (cc_to_of c2), e. reflexivity. Qed.

(** A parameter or a variable: its name and its type. *)
Definition binding_to_lean (b : ident * type) : LPair LIdent LCType :=
  Bridge.ImportStep.Prod_mk_inst3 _ _ (positive_to_lean (fst b)) (type_to_lean (snd b)).
Definition binding_of_lean (b : LPair LIdent LCType) : ident * type :=
  (positive_of_lean (Bridge.ImportStep.fst3 _ _ b), type_of_lean (Bridge.ImportStep.snd3 _ _ b)).

Lemma binding_of_to b : binding_of_lean (binding_to_lean b) = b.
Proof.
  destruct b as [x t]. unfold binding_of_lean, binding_to_lean. cbn.
  rewrite positive_of_to, type_of_to. reflexivity.
Qed.
Lemma binding_to_of b : binding_to_lean (binding_of_lean b) = b.
Proof.
  unfold binding_of_lean, binding_to_lean. cbn [fst snd].
  rewrite positive_to_of, type_to_of. reflexivity.
Qed.
Lemma binding_of_lean_injective b1 b2 : binding_of_lean b1 = binding_of_lean b2 -> b1 = b2.
Proof. intro e. rewrite <- (binding_to_of b1), <- (binding_to_of b2), e. reflexivity. Qed.

(** [Function] versus [Clight.function], field by field. *)
Definition function_of_lean (f : LFunction) : function :=
  mkfunction (type_of_lean (Bridge.ImportStep.returnType f))
    (cc_of_lean (Bridge.ImportStep.callingConvention0 f))
    (list_of_lean binding_of_lean (Bridge.ImportStep.parameters f))
    (list_of_lean binding_of_lean (Bridge.ImportStep.variables f))
    (list_of_lean binding_of_lean (Bridge.ImportStep.temporaries f))
    (stmt_of_lean (Bridge.ImportStep.body f)).

Lemma function_of_lean_injective f1 f2 : function_of_lean f1 = function_of_lean f2 -> f1 = f2.
Proof.
  intro e.
  pose proof (f_equal fn_return e) as e1. pose proof (f_equal fn_callconv e) as e2.
  pose proof (f_equal fn_params e) as e3. pose proof (f_equal fn_vars e) as e4.
  pose proof (f_equal fn_temps e) as e5. pose proof (f_equal fn_body e) as e6.
  unfold function_of_lean in e1, e2, e3, e4, e5, e6.
  cbn [fn_return fn_callconv fn_params fn_vars fn_temps fn_body] in e1, e2, e3, e4, e5, e6.
  destruct f1, f2.
  cbn [Bridge.ImportStep.returnType Bridge.ImportStep.callingConvention0 Bridge.ImportStep.parameters
       Bridge.ImportStep.variables Bridge.ImportStep.temporaries Bridge.ImportStep.body]
    in e1, e2, e3, e4, e5, e6.
  f_equal.
  - exact (type_of_lean_injective _ _ e1).
  - exact (cc_of_lean_injective _ _ e2).
  - exact (list_of_lean_injective _ binding_of_lean_injective _ _ e3).
  - exact (list_of_lean_injective _ binding_of_lean_injective _ _ e4).
  - exact (list_of_lean_injective _ binding_of_lean_injective _ _ e5).
  - exact (stmt_of_lean_injective _ _ e6).
Qed.

(** Every CompCert function whose body satisfies [builtins_from_lean] is the
    translation of a Lean function. *)
Lemma function_of_lean_surjective f :
  builtins_from_lean (fn_body f) -> exists u, function_of_lean u = f.
Proof.
  intro h. destruct (stmt_of_lean_surjective _ h) as [b eb].
  exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Function_mk
    (type_to_lean (fn_return f)) (cc_to_lean (fn_callconv f))
    (list_to_lean binding_to_lean (fn_params f)) (list_to_lean binding_to_lean (fn_vars f))
    (list_to_lean binding_to_lean (fn_temps f)) b).
  unfold function_of_lean.
  cbn [Bridge.ImportStep.returnType Bridge.ImportStep.callingConvention0 Bridge.ImportStep.parameters
       Bridge.ImportStep.variables Bridge.ImportStep.temporaries Bridge.ImportStep.body].
  rewrite type_of_to, cc_of_to, !(list_of_to _ _ binding_of_to), eb.
  destruct f. reflexivity.
Qed.

(** [Fundef] versus [Clight.fundef]: an internal function or an external one
    with its argument types, result type and calling convention. *)
Definition fundef_of_lean (f : LFundef) : fundef :=
  match f with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef_internal g =>
      Internal (function_of_lean g)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef_external ef args res cc =>
      External (ef_of_lean ef) (typelist_of_lean args) (type_of_lean res) (cc_of_lean cc)
  end.

Local Opaque function_of_lean cc_of_lean.
Lemma fundef_of_lean_injective f1 f2 : fundef_of_lean f1 = fundef_of_lean f2 -> f1 = f2.
Proof.
  destruct f1 as [g1|ef1 a1 r1 c1], f2 as [g2|ef2 a2 r2 c2]; cbn [fundef_of_lean]; intro e;
    try discriminate e.
  - f_equal. apply function_of_lean_injective.
    exact (f_equal (fun d => match d with Internal g => g | External _ _ _ _ => function_of_lean g1 end) e).
  - pose proof (f_equal (fun d => match d with External ef _ _ _ => Some ef | Internal _ => None end) e) as h1.
    pose proof (f_equal (fun d => match d with External _ a _ _ => a | Internal _ => nil end) e) as h2.
    pose proof (f_equal (fun d => match d with External _ _ r _ => r | Internal _ => Tvoid end) e) as h3.
    pose proof (f_equal (fun d => match d with External _ _ _ c => c | Internal _ => cc_default end) e) as h4.
    cbn beta iota in h1, h2, h3, h4. injection h1 as h1.
    f_equal.
    + exact (ef_of_lean_injective _ _ h1).
    + exact (typelist_of_lean_injective _ _ h2).
    + exact (type_of_lean_injective _ _ h3).
    + exact (cc_of_lean_injective _ _ h4).
Qed.
Local Transparent function_of_lean cc_of_lean.

(** Every CompCert function definition whose external functions are
    translations of Lean ones is the translation of a Lean function
    definition. *)
Lemma fundef_of_lean_surjective f :
  match f with
  | Internal g => builtins_from_lean (fn_body g)
  | External ef _ _ _ => exists e, ef_of_lean e = ef
  end -> exists u, fundef_of_lean u = f.
Proof.
  destruct f as [g|ef args res cc]; intro h.
  - destruct (function_of_lean_surjective _ h) as [u eu].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef_internal u).
    cbn [fundef_of_lean]. rewrite eu. reflexivity.
  - destruct h as [e <-].
    exists (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Fundef_external e
      (typelist_to_lean args) (type_to_lean res) (cc_to_lean cc)).
    cbn [fundef_of_lean]. rewrite typelist_of_to, type_of_to, cc_of_to. reflexivity.
Qed.
