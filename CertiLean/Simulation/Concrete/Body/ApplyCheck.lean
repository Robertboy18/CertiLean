/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The check of a closure application

`checkApply` is the check of a `let x := f y₁ … yₙ` that applies the closure `f`, on the `let`
alone, for every program, when the runtime header declares `lean_apply_n` at every fixed arity `n`
(`ApplicationHeaders`):

* `checkApply_facts`: what the step of the application asks, at every position of a body;
* `checkApply_sound`: hence such a `let`, followed by a certified body, is certified by the node
  `BodyReadyWith.apply` of the body validator (`Body/Validate.lean`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The header `runtimeHeader` declares the closure application `lean_apply_n` at every fixed arity
`n` (`1 ≤ n ≤ closureMaxArgs`). -/
abbrev ApplicationHeaders (runtimeHeader : Program.HeaderBoundary) : Prop :=
  ∀ arity : ClosureApplicationHeaderClight.FixedArity,
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)

/-- The check of a `let` of a closure application `f y₁ … yₙ`: `1 ≤ n ≤ closureMaxArgs`, also at
the bound of `directContext`; the `let` has an object type; the closure and its arguments have
object types in `directContext`; and the arguments are variables, or `boxed` holds, which says that
the header has `lean_box`: EmitC passes `lean_box(0)` for an erased argument. -/
def checkApply (boxed : Bool) (directContext : Direct.Context) (declaration : LetDecl .impure) :
    Bool :=
  match declaration.value with
  | .fvar closure arguments =>
      decide (0 < arguments.size) &&
        decide (arguments.size ≤ RuntimeHeaderClight.closureMaxArgs) &&
        decide (arguments.size ≤ directContext.closureMaxArgs) &&
        Direct.isObjectType declaration.type &&
        CallArgumentTypes.check directContext (.fvar closure :: arguments.toList)
          (List.replicate (arguments.size + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) &&
        (arguments.toList.all isVariableArgument || boxed)
  | _ => false

/-- **What a `let` that passes `checkApply` is**: the application of a local `closure` to as many
arguments as a fixed arity of `lean_apply_n` that the header declares, within the bound of the
context, at the type `lean_object *`, with a closure and arguments that the emitter passes as
objects. If an argument is erased, the header has `lean_box`. -/
theorem checkApply_facts {runtimeHeader : Program.HeaderBoundary} {directContext : Direct.Context}
    {boxed : Bool} {declaration : LetDecl .impure} (headers : ApplicationHeaders runtimeHeader)
    (boxHeader :
      boxed = true →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (checked : checkApply boxed directContext declaration = true) :
    ∃ (closure : FVarId) (arguments : Array (Arg .impure))
      (arity : ClosureApplicationHeaderClight.FixedArity),
      Nonempty
          (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader arity) ∧
        declaration.value = .fvar closure arguments ∧
        arguments.size = arity.value ∧
        Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer ∧
        arguments.size ≤ directContext.closureMaxArgs ∧
        CallArgumentTypes directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ∧
        (Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)) := by
  unfold checkApply at checked
  split at checked
  · rename_i closure arguments valueShape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨positive, limit⟩, bounded⟩, objectType⟩, types⟩, variables⟩ := checked
    refine ⟨closure, arguments, ⟨arguments.size, positive, limit⟩, headers _, valueShape, rfl,
      Direct.ofImpureType_of_isObjectType _ objectType, bounded,
      CallArgumentTypes.of_check _ _ types, fun member => ?_⟩
    rcases Bool.or_eq_true _ _ ▸ variables with variables | boxed
    · have isVariable := List.all_eq_true.mp variables _ member
      simp [isVariableArgument] at isVariable
    · exact boxHeader boxed
  · cases checked

/-- `checkApply` is sound: at `applies = true`, a `let` that passes the check, followed by a
certified body, is certified (`BodyReadyWith.apply`), when the header declares `lean_apply_n` at
every fixed arity and, if `boxed` holds, `lean_box`. -/
theorem checkApply_sound
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime} {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails drops applies boxed : Bool} {declaration : LetDecl .impure} {next : Code .impure}
    (allowed : applies = true) (headers : ApplicationHeaders runtimeHeader)
    (boxHeader :
      boxed = true →
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (checked : checkApply boxed callee.directContext declaration = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  obtain ⟨_, _, _, ⟨header⟩, valueShape, size_eq, objectType, bounded, argumentTypes, erasedBox⟩ :=
    checkApply_facts headers boxHeader checked
  exact .apply allowed header valueShape size_eq objectType bounded argumentTypes erasedBox
    nextReady

end CertiLean.CompCert.V318.Concrete.Runtime
