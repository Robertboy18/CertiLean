(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Explicit compiler-option boundary for CompCert 3.18.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Compopts.

(**
  CompCert intentionally presents driver-controlled switches as opaque
  functions in Rocq. Extraction maps them to mutable fields in [Clflags].
  This proposition records the values selected by the pinned x86_64-linux
  driver's initial configuration.

  A concrete invocation must supply this evidence from its extracted-driver
  configuration. The semantic compiler theorems themselves remain valid for
  every configuration and do not depend on this record.
*)
Record lean_default_compiler_configuration : Prop := {
  lean_optim_for_size:
    Compopts.optim_for_size tt = false;
  lean_propagate_float_constants:
    Compopts.propagate_float_constants tt = true;
  lean_generate_float_constants:
    Compopts.generate_float_constants tt = true;
  lean_va_strict:
    Compopts.va_strict tt = false;
  lean_optim_tailcalls:
    Compopts.optim_tailcalls tt = true;
  lean_optim_constprop:
    Compopts.optim_constprop tt = true;
  lean_optim_CSE:
    Compopts.optim_CSE tt = true;
  lean_optim_redundancy:
    Compopts.optim_redundancy tt = true;
  lean_thumb:
    Compopts.thumb tt = false;
  lean_debug:
    Compopts.debug tt = false
}.

(**
  A single checked package exposes all option equations without adding any
  global assumption to the Rocq environment.
*)
Theorem lean_default_compiler_configuration_values:
  lean_default_compiler_configuration ->
  Compopts.optim_for_size tt = false /\
  Compopts.propagate_float_constants tt = true /\
  Compopts.generate_float_constants tt = true /\
  Compopts.va_strict tt = false /\
  Compopts.optim_tailcalls tt = true /\
  Compopts.optim_constprop tt = true /\
  Compopts.optim_CSE tt = true /\
  Compopts.optim_redundancy tt = true /\
  Compopts.thumb tt = false /\
  Compopts.debug tt = false.
Proof.
  intros configuration.
  destruct configuration.
  repeat split; assumption.
Qed.

(**
  The pinned driver accepts [-fno-cse -fno-redundancy]. This configuration
  records that concrete invocation while retaining the other initial
  x86_64-linux option values.
*)
Record lean_no_cse_redundancy_configuration : Prop := {
  lean_no_cse_optim_for_size:
    Compopts.optim_for_size tt = false;
  lean_no_cse_propagate_float_constants:
    Compopts.propagate_float_constants tt = true;
  lean_no_cse_generate_float_constants:
    Compopts.generate_float_constants tt = true;
  lean_no_cse_va_strict:
    Compopts.va_strict tt = false;
  lean_no_cse_optim_tailcalls:
    Compopts.optim_tailcalls tt = true;
  lean_no_cse_optim_constprop:
    Compopts.optim_constprop tt = true;
  lean_no_cse_optim_CSE:
    Compopts.optim_CSE tt = false;
  lean_no_cse_optim_redundancy:
    Compopts.optim_redundancy tt = false;
  lean_no_cse_thumb:
    Compopts.thumb tt = false;
  lean_no_cse_debug:
    Compopts.debug tt = false
}.

Theorem lean_no_cse_redundancy_configuration_values:
  lean_no_cse_redundancy_configuration ->
  Compopts.optim_for_size tt = false /\
  Compopts.propagate_float_constants tt = true /\
  Compopts.generate_float_constants tt = true /\
  Compopts.va_strict tt = false /\
  Compopts.optim_tailcalls tt = true /\
  Compopts.optim_constprop tt = true /\
  Compopts.optim_CSE tt = false /\
  Compopts.optim_redundancy tt = false /\
  Compopts.thumb tt = false /\
  Compopts.debug tt = false.
Proof.
  intros configuration.
  destruct configuration.
  repeat split; assumption.
Qed.
