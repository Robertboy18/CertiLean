/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# `by_route`, a test tactic

`by_route r tac` runs `tac` and fails unless `Decide.routeOf` gives the route `r` for the last proof
of `certified_decide` in it, or `none` when there is no such proof. The tests of `certified_decide`
share it.
-/

namespace CertiLean.Tactic.DecideTests

open Lean

/-- Run a tactic, and fail unless `Decide.routeOf` gives this route for it. -/
elab "by_route " route:ident tac:tactic : tactic => do
  let found := ((← Decide.routeOf (Elab.Tactic.evalTactic tac)).map toString).getD "none"
  unless found == route.getId.toString do throwError "the route is {found}"

end CertiLean.Tactic.DecideTests
