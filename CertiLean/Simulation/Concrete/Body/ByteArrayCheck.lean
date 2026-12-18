/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ArrayCheck
import CertiLean.Source.Claim.ByteArrayRead

/-!
# The check of a call of a read of a byte array

* `ByteArrayOp.ofName?`: the read of a byte array (`Source.Model.ByteArrayOp`) of a name, by the
  UTF-8 bytes of the names; `ByteArrayOp.name_of_ofName?`: it has that name.
* `ByteArrayOp.resultScalar`: the scalar result type of a read, `UInt8` for `ByteArray.get`,
  `ByteArray.validateUTF8`, `ByteArray.decEq` and `ByteArray.decidableLT`, none for
  `ByteArray.size` (a tagged number, a `lean_object *`).
* `ByteArrayOp.checkCall program callee P declaration next`: the `let` calls the name of a read
  `op`, `program` defines a function at the identifier of `op.symbol` in the LP64 context, and
  the `let` passes `checkExternCall` there with the drop mask `op.dropped` and the result type
  `op.resultScalar`.
* `ByteArrayOp.generatedValueType`: the result of every step of a read has the generated value
  type of every result type of the read.
* `ByteArrayOp.checkCall_spec`: in a program with distinct definition names, at every primitives
  whose calls are modeled extern steps, a `let` that passes the check is an `ErasedExternCallLet`
  of the name and the C name of a read, not a tail call, of a name that no declaration has and
  that has no call in the primitives, that drops exactly the parameters of the drop mask, with
  variable arguments at the present parameters, and every step of the read returns a value of
  the `let`'s type. General: every program, callee and `let`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The read of a byte array named `name`, by the UTF-8 bytes of the names. -/
def _root_.CertiLean.Source.Model.ByteArrayOp.ofName? (name : Name) :
    Option Source.Model.ByteArrayOp :=
  Source.Model.ByteArrayOp.all.find? fun op => op.name == name

/-- The scalar result type of a read of a byte array: `UInt8` for `ByteArray.get`, for
`ByteArray.validateUTF8` (a `Bool`, a `uint8_t` in C) and for the tests `ByteArray.decEq` and
`ByteArray.decidableLT` (a `Decidable`, a `uint8_t` in C); none for `ByteArray.size`, whose result is
a tagged number. -/
def _root_.CertiLean.Source.Model.ByteArrayOp.resultScalar :
    Source.Model.ByteArrayOp → Option Name
  | .size => none
  | .get => some ``UInt8
  | .validate => some ``UInt8
  | .decEq => some ``UInt8
  | .decLt => some ``UInt8

/-- The check of a `let` of a call of a read of a byte array `op`, followed by `next`: the value
is the full application of `op.name` (`ByteArrayOp.ofName?`), `program` defines a function at the
identifier of `op.symbol` in the LP64 context (`functionAt`), and the `let` passes
`checkExternCall` at that function, at the C name `op.symbol`, with the drop mask `op.dropped`
and the result type `op.resultScalar`. -/
def _root_.CertiLean.Source.Model.ByteArrayOp.checkCall (program : CheckedProgram)
    {runtime : Runtime.Interface} (callee : GeneratedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Source.Model.ByteArrayOp.ofName? name with
      | some op =>
          match functionAt program.input.definitions
              (LP64ClightContext.sourceIdentifier op.symbol) with
          | some definition =>
              checkExternCall callee P declaration next name arguments
                (LP64ClightContext.sourceIdentifier op.symbol) definition op.symbol op.dropped
                op.resultScalar
          | none => false
      | none => false
  | _ => false

end ByteComparisons

/-- `ByteArrayOp.ofName?` finds an operation of that name. -/
theorem _root_.CertiLean.Source.Model.ByteArrayOp.name_of_ofName? {name : Name}
    {op : Source.Model.ByteArrayOp} (found : Source.Model.ByteArrayOp.ofName? name = some op) :
    op.name = name := by
  unfold Source.Model.ByteArrayOp.ofName? at found
  have named := List.find?_some found
  rw [EmitC.Utf8.Name.bytesBEq_eq] at named
  exact beq_iff_eq.mp named

/-- The result of every step of a read of a byte array has the generated value type of every
result type of the read (`ExternResultType op.resultScalar`): a tagged number at a type that
emits to `lean_object *` for `ByteArray.size`, a `UInt8` at `UInt8` for `ByteArray.get`,
`ByteArray.validateUTF8`, `ByteArray.decEq` and `ByteArray.decidableLT`. -/
theorem _root_.CertiLean.Source.Model.ByteArrayOp.generatedValueType
    {op : Source.Model.ByteArrayOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | size =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := step
      exact .tagged _ _ typed
  | get =>
      obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _
  | validate =>
      obtain ⟨_, _, _, _, _, -, -, -, -, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _
  | decEq | decLt =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := step
      have scalar : type = ImpureType.uint8 := typed
      subst scalar
      exact .scalar _

/-- **What `ByteArrayOp.checkCall` establishes.** In a program with distinct definition names, at
every primitives whose calls are modeled extern steps (`externCalls`), a `let` that passes
`ByteArrayOp.checkCall` is an `ErasedExternCallLet` of the function of the program at the C name
of a read `op` (`checkExternCall_sound`) whose name is `op.name` (`ByteArrayOp.name_of_ofName?`),
not a tail call, whose name no declaration of `P` has and has no call in the primitives
(`ByteArrayOp.name_outside`), that drops exactly the parameters of `op.dropped`, with variable
arguments at the present parameters, and the result of every step of `op` has the type of the
`let` (`ByteArrayOp.generatedValueType`). -/
theorem _root_.CertiLean.Source.Model.ByteArrayOp.checkCall_spec {program : CheckedProgram}
    {runtime : Runtime.Interface} {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : Source.Model.ByteArrayOp.checkCall program callee P declaration next = true) :
    ∃ (op : Source.Model.ByteArrayOp)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration),
      call.name = op.name ∧ call.cName = op.symbol ∧
        Direct.isTailCall callee.directContext (.let declaration next) = false ∧
        (∀ d ∈ P, d.name ≠ call.name) ∧
        (∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result) ∧
        call.parameters.map DroppedParameter = op.dropped ∧
        (∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased) ∧
        ∀ arguments state finalState result, op.Step arguments state finalState result →
          GeneratedValueType result declaration.type := by
  unfold Source.Model.ByteArrayOp.checkCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i op found
      split at checked
      · rename_i definition defined
        obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
          checkExternCall_sound valueShape (mem_of_functionAt defined) definitionNamesNodup rfl
            checked
        have opName : call.name = op.name :=
          named.trans (Source.Model.ByteArrayOp.name_of_ofName? found).symm
        exact ⟨op, call, opName, symbol, notTail, outside,
          fun _ _ _ _ called =>
            Source.Model.Prim.not_of_not_mem
              (opName ▸ (Source.Model.ByteArrayOp.name_outside op).1)
              (externCalls _ _ _ _ _ called),
          dropped, variables,
          fun _ _ _ _ step => Source.Model.ByteArrayOp.generatedValueType typed step⟩
      · cases checked
    · cases checked
  · cases checked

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
  {callee : GeneratedCallee program runtime} {counted : Bool}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails drops : Bool}

/-- **`ByteArrayOp.checkCall` is sound.** In a program with distinct definition names, at every
primitives whose calls are modeled extern steps (`externCalls`), a `let` that passes
`ByteArrayOp.checkCall` before a certified body is certified by the constructor `byteArrayCall` of
`CalleeBodyReadyWith`, with the fields of `ByteArrayOp.checkCall_spec`. -/
theorem _root_.CertiLean.Source.Model.ByteArrayOp.checkCall_sound
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : Source.Model.ByteArrayOp.checkCall program callee P declaration next = true)
    (nextReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops next) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops (.let declaration next) :=
  let ⟨op, call, named, symbol, notTail, outside, stuck, dropped, variables, typed⟩ :=
    Source.Model.ByteArrayOp.checkCall_spec definitionNamesNodup externCalls checked
  .byteArrayCall op call named symbol notTail outside stuck dropped variables typed nextReady

end

end CertiLean.CompCert.V318.Concrete.Runtime
