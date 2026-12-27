/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.ExactCall

/-!
# The check of a call of an exact quotient

* `ExactOp.ofName?`: the exact quotient (`Source.Model.ExactOp`) of a name, by the UTF-8 bytes of
  the names; `ExactOp.name_of_ofName?`: it has that name.
* `ExactOp.checkCall listing callee P declaration next`: the `let` calls the name of an exact
  quotient `op`, `listing` (definitions of the program) has a function at the identifier of
  `op.symbol` in the LP64 context, and the `let` passes `checkExternCall` there with the drop mask
  `op.dropped` and a result that emits to `lean_object *`.
* `ExactOp.generatedValueType`: the result of every step of an exact quotient has the generated
  value type of every type that emits to `lean_object *`.
* `ExactOp.checkCall_sound`: at every primitives whose calls are modeled extern steps, a `let`
  that passes the check before a certified body is certified by the constructor `exactCall` of
  `CalleeBodyReadyWith`. General: every program, listing, callee and body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The exact quotient operations supported by the validator. -/
def _root_.CertiLean.Source.Model.ExactOp.all : List Source.Model.ExactOp := [.nat, .int]

/-- The validator's table contains every exact quotient. -/
theorem _root_.CertiLean.Source.Model.ExactOp.mem_all (op : Source.Model.ExactOp) :
    op ∈ Source.Model.ExactOp.all := by
  cases op <;> simp [Source.Model.ExactOp.all]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The exact quotient named `name`, by the UTF-8 bytes of the names. -/
def _root_.CertiLean.Source.Model.ExactOp.ofName? (name : Name) :
    Option Source.Model.ExactOp :=
  Source.Model.ExactOp.all.find? fun op => op.name == name

/-- The check of a `let` of a call of an exact quotient `op`, followed by `next`: the value is
the full application of `op.name` (`ExactOp.ofName?`), `listing` has a function at the
identifier of `op.symbol` in the LP64 context (`functionAt`), and the `let` passes
`checkExternCall` at that function, at the C name `op.symbol`, with the drop mask `op.dropped`
and a result that emits to `lean_object *`. -/
def _root_.CertiLean.Source.Model.ExactOp.checkCall {program : CheckedProgram}
    (listing : Listing program)
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Source.Model.ExactOp.ofName? name with
      | some op =>
          match functionAt listing.definitions
              (LP64ClightContext.sourceIdentifier op.symbol) with
          | some definition =>
              checkExternCall callee P declaration next name arguments
                (LP64ClightContext.sourceIdentifier op.symbol) definition op.symbol op.dropped
                none
          | none => false
      | none => false
  | _ => false

end ByteComparisons

/-- `ExactOp.ofName?` finds an operation of that name. -/
theorem _root_.CertiLean.Source.Model.ExactOp.name_of_ofName? {name : Name}
    {op : Source.Model.ExactOp} (found : Source.Model.ExactOp.ofName? name = some op) :
    op.name = name := by
  unfold Source.Model.ExactOp.ofName? at found
  have named := List.find?_some found
  rw [EmitC.Utf8.Name.bytesBEq_eq] at named
  exact beq_iff_eq.mp named

/-- The result of every step of an exact quotient has the generated value type of every type
that emits to `lean_object *`: the literal evaluation of a natural number and the built result
of an integer are tagged values or the address of a fresh object. -/
theorem _root_.CertiLean.Source.Model.ExactOp.generatedValueType
    {op : Source.Model.ExactOp} {arguments state finalState result} {type : Expr}
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | nat =>
    obtain ⟨_, _, _, _, _, _, _, _, _, evaluation⟩ := step
    cases evaluation with
    | natImmediate => exact .tagged _ _ emission
    | natMPZ => exact .heap _ _ emission
  | int =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step
    · exact .tagged _ _ emission
    · exact .heap _ _ emission

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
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
  {tails drops applies : Bool}

/-- **`ExactOp.checkCall` is sound.** At every primitives whose calls are modeled extern steps
(`externCalls`), a `let` that passes `ExactOp.checkCall` before a certified body is certified by
the constructor `exactCall` of `CalleeBodyReadyWith`: the call is an `ErasedExternCallLet` of the
function of the program at the C name of the operation (`checkExternCall_sound`), it drops the
parameters of `op.dropped`, its name has no call in the primitives (`ExactOp.name_outside`), and
the result of every step of the operation has the type of the `let`
(`ExactOp.generatedValueType`). -/
theorem _root_.CertiLean.Source.Model.ExactOp.checkCall_sound (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : Source.Model.ExactOp.checkCall listing callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) := by
  unfold Source.Model.ExactOp.checkCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i op found
      split at checked
      · rename_i definition defined
        obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
          checkExternCall_sound valueShape
            (listing.member _ op.symbol_mem_tableSymbols _ (mem_of_functionAt defined))
            listing.nodup rfl checked
        have opName : call.name = op.name :=
          named.trans (Source.Model.ExactOp.name_of_ofName? found).symm
        exact .exactCall op call opName symbol notTail outside
          (fun _ _ _ _ called =>
            Source.Model.Prim.not_of_not_mem (opName ▸ (Source.Model.ExactOp.name_outside op).1)
              (externCalls _ _ _ _ _ called))
          dropped variables
          (fun _ _ _ _ step => Source.Model.ExactOp.generatedValueType typed step) nextReady
      · cases checked
    · cases checked
  · cases checked

end

end CertiLean.CompCert.V318.Concrete.Runtime
