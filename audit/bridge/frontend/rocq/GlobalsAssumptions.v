(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** The assumptions of [Globals.tags_globals_sim], which uses [Globals.check_rn_sim] and
    [Globals.globals_sim], so they include theirs ([Globals.v] imports [Events], so a Print
    Assumptions there would name CompCert's parameters without their module). *)

From Frontend Require Globals.

Print Assumptions Frontend.Globals.tags_globals_sim.
