/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck

/-!
# The check of a reset block whose body reads several fields of a held object before its reset

The check `checkResetHolder` of such a block and its soundness `checkResetHolder_sound` are in
`CertiLean.Simulation.Concrete.Body.Covered.JoinsCheck` (as `checkResetHolderWith` at
`scalar = false`), which `checkResetPrefixAt` calls when `resetCalls = true`. This module only
imports it and declares nothing.
-/
