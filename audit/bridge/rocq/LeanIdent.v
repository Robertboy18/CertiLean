(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Lean's Clight identifiers of source names

    [lean_source_ident s] is LeanCodegen's identifier of the name [s]
    ([LP64ClightContext.sourceIdentifier], LeanCodegen/ToClight/LP64.lean): after a leading 1,
    21 bits per character, least significant first, then a final 0 (so every named identifier
    is even).  This is the one copy for the bridge: compose/EntryCompose.v, the front end's
    FrontendCompare.v and entry/EntryInitialState.v use it; compose/run.sh compiles it in its
    first loop and entry/run.sh before EntryInitialState.v. *)

From Stdlib Require Import String Ascii NArith.

Fixpoint lean_append_bits (count : nat) (value : N) (id : positive) : positive :=
  match count with
  | O => id
  | S n => lean_append_bits n (N.div2 value) (if N.even value then xO id else xI id)
  end.

Fixpoint lean_fold_chars (s : string) (id : positive) : positive :=
  match s with
  | EmptyString => id
  | String c rest => lean_fold_chars rest (lean_append_bits 21 (N_of_ascii c) id)
  end.

Definition lean_source_ident (s : string) : positive := xO (lean_fold_chars s xH).
