/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Config
public import CertiLean.EndToEnd.Recording
public import CertiLean.Impure.Layout
public import CertiLean.ToClight.Call.Ctor

/-!
# Helpers of the recorded call examples

The recorded modules `WrapOf` and `CallChain` share these facts:

* `lp64ObjectSetHeader`: `Config.lp64Facts.header`, the Clight1 slice of Lean 4.37's `lean.h`
  linked under `Config.lp64`, defines the constructor setter `lean_ctor_set`. It is read off the
  header equation `Config.lp64Facts.header_eq`.
* `someLet`: the internalized `let _x.3 := Option.some _x.2` that ends the bodies of `wrap` and
  `leaf`.
* `boxSomeCode boxLet`: the body `let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3`
  of `wrap` and of `leaf`, at the internalized `let` of the box of each.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The LP64 header defines the constructor setter `lean_ctor_set`. -/
theorem lp64ObjectSetHeader :
    Nonempty
      (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
        Config.lp64Facts.header) := by
  obtain ⟨ids, initialization⟩ :=
    Clight1.RuntimeHeader.initializationBoundaryCertificate_of_build _ _ _
      Config.lp64Facts.header_eq
  exact ⟨{ ids, initialization }⟩

open Lean Lean.Compiler.LCNF in
/-- The internalized `let` of `Option.some _x.2`, the last binding of `wrap` and of `leaf`. -/
abbrev someLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := obj
  value := .ctor someInfo #[.fvar (uniqFVarId 2)]

open Lean Lean.Compiler.LCNF in
/-- The impure LCNF body `let _x.2 := box x.1; let _x.3 := Option.some _x.2; return _x.3` of
`wrap` and of `leaf`, at the internalized `let` `boxLet` of the box (of a `UInt32` in `wrap`, of a
`UInt8` in `leaf`). -/
abbrev boxSomeCode (boxLet : LetDecl .impure) : Code .impure :=
  .let boxLet (.let someLet (.return (uniqFVarId 3)))

end CertiLean.EndToEnd
