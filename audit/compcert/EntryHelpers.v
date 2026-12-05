(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The disjointness premise of the helper contracts at the entry's initializers

  [EntryCompose.entry_inits], the three module initializers of the entry
  program, are disjoint from the helper names
  ([helpers_disjoint_initializers] of LeanRuntimeHelpers.v), and so the
  helper contracts are satisfiable together with the other contracts at
  them.  Compiled by audit/bridge/compose/run.sh,
  after EntryCompose.v and LeanRuntimeHelpers.v. *)

From Coq Require Import String List.
Require Import Bridge.LeanRuntimeHelpers.
Require Bridge.EntryCompose.

Local Open Scope string_scope.

Lemma entry_initializers:
  Forall (fun n => String.prefix "initialize_" n = true) EntryCompose.entry_inits.
Proof. repeat constructor. Qed.

Definition entry_helpers_disjoint := helpers_disjoint_initializers _ entry_initializers.

Definition entry_helper_contracts_satisfiable :=
  helper_contracts_satisfiable_initializers _ entry_initializers.
