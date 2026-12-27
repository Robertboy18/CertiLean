/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# One check for standard extern calls

The operation fixes the symbol and drop mask. The table supplies the result kind
and proves that every source step produces a value of that kind.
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

open CertiLean.Source.Model (RuntimeTable CallFamily)

/-- Check the actual emitted extern declaration, arguments, and destination type, with the function
that `listing` (definitions of the program) has at the C name. -/
def _root_.CertiLean.Source.Model.CallFamily.checkCall (kind : CallFamily)
    (scalar : kind.Op → Option Name) {program : CheckedProgram} (listing : Listing program)
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match kind.ofName? name with
      | some op =>
          match functionAt listing.definitions
              (LP64ClightContext.sourceIdentifier (kind.symbol op)) with
          | some definition =>
              checkExternCall callee P declaration next name arguments
                (LP64ClightContext.sourceIdentifier (kind.symbol op)) definition (kind.symbol op)
                (kind.dropped op)
                (scalar op)
          | none => false
      | none => false
  | _ => false

/-- Successful checks give the exact call site and rule out shadowing by any
module declaration or primitive step. -/
theorem _root_.CertiLean.Source.Model.CallFamily.checkCall_spec
    (kind : CallFamily) (scalar : kind.Op → Option Name)
    (typedResult : ∀ {gives : Source.Model.ForeignAnswers} {op : kind.Op}
        {arguments state finalState result} {type : Expr},
      ExternResultType (scalar op) type → kind.Step gives op arguments state finalState result →
        GeneratedValueType result type)
    {program : CheckedProgram}
    {runtime : Runtime.Interface} {callee : JoinedCallee program runtime}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives} (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : kind.checkCall scalar listing callee P declaration next = true) :
    ∃ (op : kind.Op)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration),
      call.name = kind.name op ∧ call.cName = kind.symbol op ∧
        Direct.isTailCall callee.directContext (.let declaration next) = false ∧
        (∀ d ∈ P, d.name ≠ call.name) ∧
        (∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result) ∧
        call.parameters.map DroppedParameter = kind.dropped op ∧
        (∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased) ∧
        ∀ gives arguments state finalState result,
          kind.Step gives op arguments state finalState result →
            GeneratedValueType result declaration.type := by
  unfold Source.Model.CallFamily.checkCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i op found
      split at checked
      · rename_i definition defined
        obtain ⟨call, named, symbol, notTail, outside, dropped, variables, typed⟩ :=
          checkExternCall_sound valueShape
            (listing.member _ (kind.symbol_mem_tableSymbols op) _ (mem_of_functionAt defined))
            listing.nodup rfl checked
        have opName : call.name = kind.name op :=
          named.trans (Source.Model.CallFamily.name_of_ofName? found).symm
        exact ⟨op, call, opName, symbol, notTail, outside,
          fun _ _ _ _ called =>
            Source.Model.Prim.not_of_not_mem
              (opName ▸ (kind.name_outside op).1)
              (externCalls _ _ _ _ _ called),
          dropped, variables,
          fun _ _ _ _ _ step => typedResult typed step⟩
      · cases checked
    · cases checked
  · cases checked

/-- Check the actual emitted extern declaration, arguments, and destination type, with the function
that `listing` (definitions of the program) has at the C name. -/
def _root_.CertiLean.Source.Model.RuntimeTable.checkCall (kind : RuntimeTable)
    (scalar : kind.Op → Option Name) {program : CheckedProgram} (listing : Listing program)
    {runtime : Runtime.Interface} (callee : JoinedCallee program runtime)
    (P : List (Decl .impure)) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  Source.Model.CallFamily.checkCall (.fixed kind) scalar listing callee P declaration next

/-- Successful checks give the exact call site and rule out shadowing by any
module declaration or primitive step. -/
theorem _root_.CertiLean.Source.Model.RuntimeTable.checkCall_spec
    (kind : RuntimeTable) (scalar : kind.Op → Option Name)
    (typedResult : ∀ {op : kind.Op} {arguments state finalState result} {type : Expr},
      ExternResultType (scalar op) type → kind.table.Step op arguments state finalState result →
        GeneratedValueType result type)
    {program : CheckedProgram}
    {runtime : Runtime.Interface} {callee : JoinedCallee program runtime}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives} (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : kind.checkCall scalar listing callee P declaration next = true) :
    ∃ (op : kind.Op)
      (call : ErasedExternCallLet program callee.directContext callee.lowered.function declaration),
      call.name = kind.table.name op ∧ call.cName = kind.table.symbol op ∧
        Direct.isTailCall callee.directContext (.let declaration next) = false ∧
        (∀ d ∈ P, d.name ≠ call.name) ∧
        (∀ arguments state finalState result,
          ¬ primitives.call call.name arguments state finalState result) ∧
        call.parameters.map DroppedParameter = kind.table.dropped op ∧
        (∀ argument ∈ presentEntries DroppedParameter call.parameters call.arguments.toList,
          argument ≠ .erased) ∧
        ∀ arguments state finalState result, kind.table.Step op arguments state finalState result →
          GeneratedValueType result declaration.type :=
  let ⟨op, call, named, symbol, notTail, outside, stuck, dropped, variables, typed⟩ :=
    Source.Model.CallFamily.checkCall_spec (.fixed kind) scalar
      (fun typed step => have ⟨_, _, runs, _, _, _, same⟩ := step.beside; same ▸ typedResult typed runs.step) listing
      externCalls checked
  ⟨op, call, named, symbol, notTail, outside, stuck, dropped, variables,
    fun _ _ _ _ step => typed .none _ _ _ _ (.of_own (fun _ => id) step)⟩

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

/-- The certified continuation and a valid external call give a certified body. -/
theorem _root_.CertiLean.Source.Model.CallFamily.checkCall_sound
    (kind : CallFamily) (scalar : kind.Op → Option Name)
    (typedResult : ∀ {gives : Source.Model.ForeignAnswers} {op : kind.Op}
        {arguments state finalState result} {type : Expr},
      ExternResultType (scalar op) type → kind.Step gives op arguments state finalState result →
        GeneratedValueType result type)
    (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : kind.checkCall scalar listing callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) :=
  let ⟨op, call, named, symbol, notTail, outside, stuck, dropped, variables, typed⟩ :=
    Source.Model.CallFamily.checkCall_spec kind scalar typedResult listing externCalls checked
  .runtimeCall ⟨kind, op⟩ call named symbol notTail outside stuck dropped variables typed nextReady

/-- The certified continuation and a valid external call give a certified body. -/
theorem _root_.CertiLean.Source.Model.RuntimeTable.checkCall_sound
    (kind : RuntimeTable) (scalar : kind.Op → Option Name)
    (typedResult : ∀ {op : kind.Op} {arguments state finalState result} {type : Expr},
      ExternResultType (scalar op) type → kind.table.Step op arguments state finalState result →
        GeneratedValueType result type)
    (listing : Listing program)
    {declaration : LetDecl .impure} {next : Code .impure}
    (externCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (checked : kind.checkCall scalar listing callee P declaration next = true)
    (nextReady :
      BodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops applies next) :
    BodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted pointers cells tails drops applies (.let declaration next) :=
  Source.Model.CallFamily.checkCall_sound (.fixed kind) scalar
    (fun typed step => have ⟨_, _, runs, _, _, _, same⟩ := step.beside; same ▸ typedResult typed runs.step) listing
    externCalls checked nextReady

end

end CertiLean.CompCert.V318.Concrete.Runtime
