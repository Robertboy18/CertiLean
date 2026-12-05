(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* CompCert's initial state at the program of LeanCodegen.EndToEnd.ExitSeven
   (`main : IO UInt32 := pure 7`) with the `int (void)` entry, as written by
   audit/bridge/entry/EntryRocqFile.lean: the assembled program of
   `ExitSeven.executable` with the lowering of
   `EntryPointClight.zeroParameterMain` (LeanCodegen/EmitC/ZeroParameterMain.lean),
   the function `lean_codegen_entry`, appended at a fresh identifier after the
   definitions and as `prog_main`
   (`LeanCodegenTest.Program.ZeroParameterMain.entryProgram`).  Its body is
   the emitted `main`'s with `argc = 0`, `argv` the null pointer of type `char **` and the call
   `lean_run_main(&run_main, argc, argv)` replaced by the direct internal call
   `run_main(argc, argv)`; Lean's kernel proves that agreement for every entry
   program (`EntryPointClight.mainDefinition_body_agree`).  The emitted C
   functions `run_main` and `main` stay in the program unchanged.

   - [entry_prog_main]: [prog_main] is the identifier of [lean_codegen_entry].
   - [entry_main_function]: it is bound to the block of the last definition, which holds an
     internal function with no parameters, of type [int (void)] with the
     default calling convention.
   - [entry_initial_state]: [Genv.init_mem] succeeds and
     [Clight.semantics1] of the program has the initial state that calls
     [lean_codegen_entry] with no arguments from [Kstop].
   - [entry_not_argc_argv]: the premise of [no_initial_state_of_argc_argv]
     (audit/bridge/rocq/Initial.v) fails here: the function at [prog_main]
     has no type [int (int, targv)].
   - [entry_generated_main], [entry_run_main]: the emitted `main` (type
     [int (int, char ** argv)]) and `run_main` (two parameters [int] and
     [char **]) are internal functions of the program.

   This file does not show that the program terminates.  Genv.init_mem
   cannot be computed by vm_compute (Genv.store_zeros is defined by
   well-founded recursion), so [entry_init_mem] applies
   [init_mem_of_globals_init_b] of audit/bridge/rocq/ClightEq.v
   (Genv.init_mem_exists with both of its premises decided by the boolean
   [globals_init_b]) at this program.  Identifiers are LeanCodegen's: [lean_source_ident] of
   audit/bridge/rocq/LeanIdent.v is LP64ClightContext.sourceIdentifier
   (LeanCodegen/ToClight/LP64.lean) (entry/run.sh copies LeanIdent.v and
   ClightEq.v here). *)
From Coq Require Import String List ZArith Ascii Bool.
From compcert Require Import Coqlib Maps AST Integers Globalenvs Ctypes Clight Smallstep.
Require LeanCodegenEntryBackend.
Require Import LeanIdent ClightEq DefinitionsCheck.
Local Open Scope string_scope.

Definition entry_program : Clight.program :=
  LeanCodegenEntryBackend.leancodegen_source_program.

Notation entry_genv :=
  (Genv.globalenv (Ctypes.program_of_program entry_program)) (only parsing).

(* The C type [char **] of [argv]. *)
Definition argv_type : type := Tpointer (Tpointer (Tint I8 Signed noattr) noattr) noattr.

(* The type of the emitted C entry `int main(int argc, char ** argv)`. *)
Definition generated_main_type : type :=
  Tfunction (type_int32s :: argv_type :: nil) type_int32s cc_default.

Lemma entry_prog_main :
  Ctypes.prog_main entry_program = lean_source_ident "lean_codegen_entry".
Proof. vm_compute. reflexivity. Qed.

(* prog_main is bound to the block of the last definition, which holds lean_codegen_entry. *)
Lemma entry_main_function :
  exists b f,
    Genv.find_symbol entry_genv (Ctypes.prog_main entry_program) = Some b /\
    Genv.find_funct_ptr entry_genv b = Some (Internal f) /\
    fn_params f = nil /\
    type_of_fundef (Internal f) = Tfunction nil type_int32s cc_default.
Proof.
  destruct (Genv.find_symbol entry_genv (Ctypes.prog_main entry_program)) as [b|] eqn:Hb;
    [| vm_compute in Hb; discriminate].
  pose proof Hb as Hb'. vm_compute in Hb'. injection Hb' as <-.
  match type of Hb with
  | _ = Some ?b =>
      destruct (Genv.find_funct_ptr entry_genv b) as [[f|]|] eqn:Hf;
        [| vm_compute in Hf; discriminate | vm_compute in Hf; discriminate]
  end.
  eexists. exists f. split; [exact Hb|]. split; [exact Hf|].
  pose proof Hf as Hf'. vm_compute in Hf'. injection Hf' as <-.
  split; vm_compute; reflexivity.
Qed.

(* The premises of Genv.init_mem_exists at this program, decided by
   ClightEq.globals_init_b (aligned initializers, and address-of symbols among
   the program's definitions). *)
Lemma entry_globals_init :
  globals_init_b (AST.prog_defs (Ctypes.program_of_program entry_program)) = true.
Proof. vm_compute. reflexivity. Qed.

(* A corollary of [entry_globals_init]: audit/bridge/rocq/DefinitionsCheck.v's
   [definitions_check_iff] (the two checks agree at every Clight program). *)
Lemma entry_definitions_check :
  definitions_check entry_genv
    (AST.prog_defs (Ctypes.program_of_program entry_program)) = true.
Proof. exact (proj2 (definitions_check_iff entry_program) entry_globals_init). Qed.

Theorem entry_init_mem :
  exists m0, Genv.init_mem (Ctypes.program_of_program entry_program) = Some m0.
Proof.
  exact (init_mem_of_globals_init_b (Ctypes.program_of_program entry_program) entry_globals_init).
Qed.

(* CompCert's initial state: the call of lean_codegen_entry, with no
   arguments, from Kstop in the memory of Genv.init_mem. *)
Theorem entry_initial_state :
  exists m0 b f,
    Genv.init_mem (Ctypes.program_of_program entry_program) = Some m0 /\
    Genv.find_funct_ptr entry_genv b = Some (Internal f) /\
    fn_params f = nil /\
    Smallstep.initial_state (Clight.semantics1 entry_program)
      (Callstate (Internal f) nil Kstop m0).
Proof.
  destruct entry_init_mem as [m0 Hm0].
  destruct entry_main_function as (b & f & Hsymbol & Hfunction & Hparams & Htype).
  exists m0, b, f. split; [exact Hm0|]. split; [exact Hfunction|]. split; [exact Hparams|].
  exact (initial_state_intro entry_program b (Internal f) m0
    Hm0 Hsymbol Hfunction Htype).
Qed.

(* The premise of no_initial_state_of_argc_argv (audit/bridge/rocq/Initial.v)
   fails at this program: the internal function at prog_main has no type
   int (int, targv), for any targv and calling convention. *)
Theorem entry_not_argc_argv :
  forall f targv cc,
    (prog_defmap entry_program) ! (Ctypes.prog_main entry_program) = Some (Gfun (Internal f)) ->
    type_of_function f <> Tfunction (type_int32s :: targv :: nil) type_int32s cc.
Proof.
  intros f targv cc D Ht.
  destruct (proj1 (Genv.find_def_symbol _ _ _) D) as (b & Hb & Hd).
  destruct entry_main_function as (b' & f' & Hsymbol & Hfunction & _ & Htype).
  rewrite Hsymbol in Hb. injection Hb as <-.
  rewrite (proj1 (Genv.find_funct_ptr_iff _ _ _) Hfunction) in Hd.
  injection Hd as <-.
  cbn [type_of_fundef] in Htype. rewrite Htype in Ht. discriminate Ht.
Qed.

(* The emitted `main` is an internal function of type int (int, char ** argv). *)
Lemma entry_generated_main :
  exists b f,
    Genv.find_symbol entry_genv (lean_source_ident "main") = Some b /\
    Genv.find_funct_ptr entry_genv b = Some (Internal f) /\
    type_of_function f = generated_main_type.
Proof.
  destruct (Genv.find_symbol entry_genv (lean_source_ident "main")) as [b|] eqn:Hb;
    [| vm_compute in Hb; discriminate].
  pose proof Hb as Hb'. vm_compute in Hb'. injection Hb' as <-.
  match type of Hb with
  | _ = Some ?b =>
      destruct (Genv.find_funct_ptr entry_genv b) as [[f|]|] eqn:Hf;
        [| vm_compute in Hf; discriminate | vm_compute in Hf; discriminate]
  end.
  eexists. exists f. split; [exact Hb|]. split; [exact Hf|].
  pose proof Hf as Hf'. vm_compute in Hf'. injection Hf' as <-.
  vm_compute. reflexivity.
Qed.

(* The emitted `run_main`, which lean_codegen_entry calls directly, is an
   internal function with the parameters int and char ** and the default
   calling convention. *)
Lemma entry_run_main :
  exists b f result,
    Genv.find_symbol entry_genv (lean_source_ident "run_main") = Some b /\
    Genv.find_funct_ptr entry_genv b = Some (Internal f) /\
    type_of_function f = Tfunction (type_int32s :: argv_type :: nil) result cc_default.
Proof.
  destruct (Genv.find_symbol entry_genv (lean_source_ident "run_main")) as [b|] eqn:Hb;
    [| vm_compute in Hb; discriminate].
  pose proof Hb as Hb'. vm_compute in Hb'. injection Hb' as <-.
  match type of Hb with
  | _ = Some ?b =>
      destruct (Genv.find_funct_ptr entry_genv b) as [[f|]|] eqn:Hf;
        [| vm_compute in Hf; discriminate | vm_compute in Hf; discriminate]
  end.
  eexists. exists f. eexists. split; [exact Hb|]. split; [exact Hf|].
  pose proof Hf as Hf'. vm_compute in Hf'. injection Hf' as <-.
  vm_compute. reflexivity.
Qed.

Print Assumptions entry_initial_state.
Print Assumptions entry_not_argc_argv.
Print Assumptions entry_generated_main.
Print Assumptions entry_run_main.
