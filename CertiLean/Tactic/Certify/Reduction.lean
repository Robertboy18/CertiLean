/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Contract.Route.Check
import all CertiLean.EmitC.Mangle
import all CertiLean.EmitC.Ready.Joins
import all CertiLean.EmitC.Ready.Jumps
import all CertiLean.EmitC.Ready.Names
import all CertiLean.EmitC.Ready.Objects
import all CertiLean.EmitC.Ready.Returns
import all CertiLean.EmitC.Surface
import all CertiLean.EndToEnd.Closing.Route.KernelForm
import all CertiLean.EndToEnd.Closing.Route.Names
import all CertiLean.EndToEnd.Config
import all CertiLean.EndToEnd.Evaluation.KernelForm
import all CertiLean.EndToEnd.Evaluation.ObjectTest
import all CertiLean.ToClight.KernelForm
import all CertiLean.ToClight.Ready.Callable
import all CertiLean.ToClight.Ready.Labels
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Lemmas.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Iterate
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.SimpleGroundExpr
import all Lean.Compiler.LCNF.Types
import all Lean.Compiler.NameMangling
import all Lean.Expr
import all Lean.Setup

/-!
# Private reductions for `certilean`

Certifying a recording asks the kernel to evaluate the checker and the lowering to Clight.
Some of the definitions it reaches have hidden bodies, including the emitter's readiness
checks and the operations on names, strings and impure LCNF. Import those bodies here for
the kernel. Both commands and the library root import this list privately. A client
can request it with `import all` on any of those entry points.
-/
