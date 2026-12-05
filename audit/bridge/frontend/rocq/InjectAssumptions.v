(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** The assumptions of [InjectCall.call_inject] (hence [InjectCall.builtin_inject]) and of the
    two regressions in [InjectCounter], printed once for all of them ([InjectCall.v] and
    [InjectCounter.v] import [Events], so a Print Assumptions there would name CompCert's
    parameters without their module). *)

From Frontend Require InjectCall InjectCounter.

Definition inject_checked :=
  conj InjectCall.call_inject
    (conj InjectCounter.annot_counter (conj InjectCounter.vload_counter InjectCounter.weak_inject_false)).

Print Assumptions inject_checked.
