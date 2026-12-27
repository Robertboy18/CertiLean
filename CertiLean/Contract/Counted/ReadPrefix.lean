/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Jump.ScalarPrefix

/-!
# The field reads in front of a body

`ContractLine.readPrefixRest code` is the body after the scalar and `usize` field reads of
`ScalarPrefix.readCheck` in front of `code`. `ContractLine.readPrefix_spine`: they are a
`ScalarPrefix` with no join declaration from `code` to that body, at every invariant that each
of them keeps, so `ScalarPrefix.recursive` extends every simulation of the body after them to
one of `code`; `ContractLine.readPrefixRest_returnsReady` carries the return readiness of `code` to
that body. It holds for every body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The body after the field reads of `ScalarPrefix.readCheck` in front of a body. -/
def ContractLine.readPrefixRest : Code .impure → Code .impure
  | code@(.let declaration next) =>
      if ScalarPrefix.readCheck declaration then ContractLine.readPrefixRest next else code
  | code => code

/-- **The field reads in front of a body are a prefix.** For every body `code`, invariant,
primitives, join test and join environment, the field reads of `ScalarPrefix.readCheck` in front of
`code` are a `ScalarPrefix` from `code` to `ContractLine.readPrefixRest code` at the same join
environment, when every such read keeps the invariant (`preserves`). -/
theorem ContractLine.readPrefix_spine {invariant : Runtime.State → Prop}
    {primitives : Runtime.Primitives} {joinReady : JoinEnv → FunDecl .impure → Prop}
    {sourceJoins : JoinEnv}
    (preserves : ∀ declaration : LetDecl .impure, ScalarPrefix.readCheck declaration = true →
      LetPreserves invariant primitives declaration) :
    ∀ code : Code .impure,
      ScalarPrefix invariant primitives joinReady sourceJoins code sourceJoins
        (ContractLine.readPrefixRest code)
  | .let declaration next => by
      simp only [ContractLine.readPrefixRest]
      split
      · rename_i checked
        exact ScalarPrefix.readCheck_sound checked (preserves declaration checked)
          (ContractLine.readPrefix_spine preserves next)
      · exact .done
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset .. | .setTag ..
  | .inc .. | .dec .. | .del .. | .sset .. | .uset .. => .done

/-- The returns of `ContractLine.readPrefixRest code` have the result representation of the
enclosing declaration when those of `code` do: the rest is a subterm after `let` declarations
(`ReturnTypeReadiness.CodeReady.letDecl_next`). For every body. -/
theorem ContractLine.readPrefixRest_returnsReady {context : Direct.Context} {resultType : Expr} :
    ∀ {code : Code .impure}, ReturnTypeReadiness.CodeReady context resultType code →
      ReturnTypeReadiness.CodeReady context resultType (ContractLine.readPrefixRest code)
  | .let declaration next, ready => by
      simp only [ContractLine.readPrefixRest]
      split
      · exact ContractLine.readPrefixRest_returnsReady ready.letDecl_next
      · exact ready
  | .fun .., ready | .jp .., ready | .jmp .., ready | .cases .., ready | .return .., ready
  | .unreach .., ready | .oset .., ready | .setTag .., ready | .inc .., ready | .dec .., ready
  | .del .., ready | .sset .., ready | .uset .., ready => ready

end CertiLean.CompCert.V318.Concrete.Runtime
