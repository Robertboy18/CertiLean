(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** The assumptions of [Temps.rename_sim] (the check of the log allows one Print Assumptions
    per file; [Temps.v] prints those of [Temps.check_sim]). *)

From Frontend Require Temps.

Print Assumptions Frontend.Temps.rename_sim.
