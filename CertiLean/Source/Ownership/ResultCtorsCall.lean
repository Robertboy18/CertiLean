/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Final
public import CertiLean.Source.Ownership.ResultCtorsModel

/-!
# The ownership contract of a program from that of its annotation

The checker accepts a program annotated with the constructors that the bodies of its functions
return (`resultCtors`, `annotateResults`) where it may reject the program itself; the ownership
contract proved of the closed calls of the annotation is then one of the closed calls of the
program, as every closed call of the program is a closed call of its annotation
(`closedCall_annotateResultCtors_outside`):

* `OwningCall.of_fewerCalls`: the contract of a call holds at primitives with fewer calls.
* `OwningCall.of_annotateResultCtors_model`: the contract at the closed calls of a program with
  distinct names whose primitive calls return values of the constructors that its bodies return
  (`ResultTags`), from the contract at the closed calls of its annotation.
* `OwningCall.of_annotateResultCtors`: the contract at the closed calls of a program with distinct
  names whose primitive calls are of functions outside it, from the contract at the closed calls
  of its annotation, at every condition on the caller state.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

/-- **`OwningCall` at fewer calls**: the contract of `function` on `values` holds at primitives
whose calls of it are calls of primitives at which it holds. -/
theorem OwningCall.of_fewerCalls {primitives primitives₀ primitives' : Primitives}
    {function : Name} {values owned borrowed : List Runtime.Value}
    (h : OwningCall primitives primitives' function values owned borrowed)
    (hcalls : ∀ logical logical' result,
      primitives₀.call function values logical logical' result →
        primitives.call function values logical logical' result) :
    OwningCall primitives₀ primitives' function values owned borrowed :=
  fun logical logical' result hcall =>
    h logical logical' result (hcalls logical logical' result hcall)

/-- **The ownership contract of the closed calls of a program from that of its annotation, under
the result tags of the primitive calls**, for every program whose declarations have distinct
names: the contract of a call of `function` at the closed calls of the declarations annotated
with `resultCtors P`, from caller states that meet `inv`, is the contract at the closed calls of
`P` from those states, when the primitive calls return values of the constructors that
`resultCtors P` names (`ResultTags`). -/
theorem OwningCall.of_annotateResultCtors_model {base primitives primitives' : Primitives}
    (plain : primitives.smallTags = false)
    {P : List (Decl .impure)} (hnodup : (P.map (·.name)).Nodup)
    {prim : CallRel (ghostRC (model primitives))} (hprim : ResultTags prim (resultCtors P))
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {function : Name}
    {values owned borrowed : List Runtime.Value}
    (h : OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave
              function values state state' result }
      primitives' function values owned borrowed) :
    OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall P prim Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed :=
  h.of_fewerCalls fun _ _ _ hcall =>
    ⟨hcall.1, closedCall_annotateResultCtors_model plain hnodup hprim hcall.2⟩

/-- **The ownership contract of the closed calls of a program from that of its annotation**, for
every program whose declarations have distinct names and whose primitive calls are of functions
outside it: the contract of a call of `function` at the closed calls of the declarations
annotated with `resultCtors P`, from caller states that meet `inv`, is the contract at the closed
calls of `P` from those states. -/
theorem OwningCall.of_annotateResultCtors {base primitives primitives' : Primitives}
    (plain : primitives.smallTags = false)
    {P : List (Decl .impure)} (hnodup : (P.map (·.name)).Nodup)
    {prim : CallRel (ghostRC (model primitives))}
    (houtside : ∀ f values state state' result, prim f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    {inv : Name → List Runtime.Value → Runtime.State → Prop} {function : Name}
    {values owned borrowed : List Runtime.Value}
    (h : OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave
              function values state state' result }
      primitives' function values owned borrowed) :
    OwningCall { base with
        call := fun function values state state' result =>
          inv function values state ∧
            closedCall P prim Model.enter Model.leave function values state state' result }
      primitives' function values owned borrowed :=
  h.of_annotateResultCtors_model plain hnodup (resultTags_outside houtside)

end CertiLean.Source.Ownership.Invariant
