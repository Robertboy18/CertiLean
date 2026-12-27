/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Init
public import Lean.Compiler.LCNF.Basic

/-!
# Structural fuel for LCNF code

`codeFuel` counts the code nodes of an LCNF code tree by structural recursion over every
`Code` constructor. It is defined together with `funDeclFuel`, `casesFuel`, `altsFuel`
and `altFuel`, which count local function and join-point bodies, case splits and their
alternatives. `declValueFuel` extends the count to declaration bodies and gives an
external body zero.

Proof-producing checkers use these counts as their traversal budgets. Unlike the partial
`Code.size`, the definitions are compiled and also reduce in the kernel, so a checker
run with this fuel can be evaluated by the kernel as well.
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

mutual

/--
The number of code nodes of an LCNF code tree, by structural recursion over
every `Code` constructor. Checkers use it as their traversal budget: unlike
the partial `Code.size`, it is both compiled and evaluated by the kernel.
-/
def codeFuel {pu : Purity} : Code pu → Nat
  | .let _ next => codeFuel next + 1
  | .fun declaration next _ => funDeclFuel declaration + codeFuel next + 1
  | .jp declaration next => funDeclFuel declaration + codeFuel next + 1
  | .jmp .. => 1
  | .cases cases => casesFuel cases + 1
  | .return .. => 1
  | .unreach .. => 1
  | .oset _ _ _ next _ => codeFuel next + 1
  | .uset _ _ _ next _ => codeFuel next + 1
  | .sset _ _ _ _ _ next _ => codeFuel next + 1
  | .setTag _ _ next _ => codeFuel next + 1
  | .inc _ _ _ _ next _ => codeFuel next + 1
  | .dec _ _ _ _ _ next _ => codeFuel next + 1
  | .del _ next _ => codeFuel next + 1

/-- The code nodes of a local function or join point body, plus one. -/
def funDeclFuel {pu : Purity} : FunDecl pu → Nat
  | .mk _ _ _ _ value => codeFuel value + 1

/-- The code nodes of every alternative of a case split, plus one. -/
def casesFuel {pu : Purity} : Cases pu → Nat
  | .mk _ _ _ ⟨alternatives⟩ => altsFuel alternatives + 1

/-- The code nodes of a list of case alternatives. -/
def altsFuel {pu : Purity} : List (Alt pu) → Nat
  | [] => 0
  | alternative :: alternatives => altFuel alternative + altsFuel alternatives

/-- The code nodes of one case alternative, plus one. -/
def altFuel {pu : Purity} : Alt pu → Nat
  | .alt _ _ code _ => codeFuel code + 1
  | .ctorAlt _ code _ => codeFuel code + 1
  | .default code => codeFuel code + 1

end

/-- The code nodes of a declaration body; an external body has none. -/
def declValueFuel {pu : Purity} : DeclValue pu → Nat
  | .code code => codeFuel code
  | .extern _ => 0

end CertiLean
