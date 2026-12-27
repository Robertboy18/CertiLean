/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation

/-!
# Declarations of the function table of an evaluation

EmitC emits a partial application `pap g ys` as `lean_alloc_closure` of the C function of `g`,
which it looks up in the function table of the C file: the local declarations, then the
functions of other modules that the C file declares and does not define, such as the boxed
wrapper `Nat.add._boxed` of `Nat.add`. `Evaluation.tableDeclarations evaluation names` gives the
declarations of the entries of that table named by `names`. The counted route states its claims
with the partial applications at the arities `GlobalInfo.ofDecls` of the declaration of the body,
of the other definitions it partially applies (`Evaluation.declarationsAt`) and of the functions
of other modules it partially applies (`Evaluation.tableDeclarations`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF

/-- The declarations with the signatures of the entries of the function table of `evaluation`
named by `names` (`Resolve.FunctionTable.lookup`), in the order of `names`; a name without an
entry gives none. Their value is `.extern` with no entries, since the C file declares these
functions without their bodies; the arities `GlobalInfo.ofDecls` read only the names and the
parameters. -/
def Evaluation.tableDeclarations (evaluation : Evaluation) (names : List Name) :
    List (Decl .impure) :=
  names.filterMap fun name => (evaluation.functions.lookup name).map fun info =>
    { toSignature := info.signature, value := .extern { entries := [] }, inlineAttr? := none }

end CertiLean.EndToEnd
