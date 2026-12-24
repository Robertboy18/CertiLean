/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Counted.Read
import CertiLean.Simulation.Concrete.Closure.Signatures

/-!
# The entry results of the counted signature interfaces, for primitive calls outside the module

The results of `ReadySignaturesAt`, `CountedReadModule` and `ClosureSignaturesAt` that run calls
from the arguments that the C functions take ask `DeclaredNonvoid P primitives.call`: every
primitive call at the name of a declaration of `P` is at declarations without void parameters.
This module states each of them, for every program and module, under the premise `outside` that
no primitive call has the name of a declaration of `P`, which gives `DeclaredNonvoid` by
`DeclaredNonvoid.of_outside`:

* `ReadySignaturesAt.countedCallsRefineEntries_of_countedCallsOn_of_outside`,
  `ReadySignaturesAt.countedBodiesOn_of_outside`, `ReadySignaturesAt.countedCallsRefine_of_outside`
  and `ReadySignaturesAt.countedCallsRefineEntries_of_outside`;
* `CountedReadModule.refineEntriesAbove_of_outside`,
  `CountedReadModule.countedEntryCalls_of_outside`, `CountedReadModule.countedCalls_of_outside`,
  `CountedReadModule.countedCallsRefineAbove_of_outside` and
  `CountedReadModule.callReturnAbove_of_outside`;
* `ClosureSignaturesAt.callsRefine_of_outside`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A call table whose entries are declarations of `P`, each under its own name, has no entry at a
primitive call's name when no declaration of `P` has that name. This gives the `primitive` field of
`ReadySignaturesAt` and of `CountedReadModule` from the field's earlier form (`outside`) and the
tables' own `member` and `name_eq` fields. -/
theorem primitiveSignatures_of_outside {program : CheckedProgram} {runtime : Runtime.Interface}
    {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    {signatures : Name → Option (CallSignature program runtime)}
    (member :
      ∀ {name signature}, signatures name = some signature → signature.callee.declaration ∈ P)
    (name_eq :
      ∀ {name signature}, signatures name = some signature →
        signature.callee.declaration.name = name)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none := by
  intro name arguments state finalState result call
  cases signature_eq : signatures name with
  | none => rfl
  | some signature =>
    exact absurd (name_eq signature_eq)
      (outside name arguments state finalState result call _ (member signature_eq))

namespace ReadySignaturesAt

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}

/-- `ReadySignaturesAt.countedCallsRefineEntries_of_countedCallsOn` when no primitive call has the
name of a declaration of `P` (`outside`). -/
theorem countedCallsRefineEntries_of_countedCallsOn_of_outside
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {headrooms : Nat → Prop} {headroom : Nat} (admitted : headrooms headroom)
    (fits : HeadroomFits headroom)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
        signatures) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom R :=
  readies.countedCallsRefineEntries_of_countedCallsOn (DeclaredNonvoid.of_outside outside)
    admitted fits closed calls

/-- `ReadySignaturesAt.countedBodiesOn` when no primitive call has the name of a declaration of `P`
(`outside`). -/
theorem countedBodiesOn_of_outside
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (headrooms : Nat → Prop)
    (atZero : counted = true → ∀ headroom, headrooms headroom → headroom = 0) :
    CountedBodiesOn program runtime projectionIds primitives P headrooms signatures :=
  readies.countedBodiesOn (DeclaredNonvoid.of_outside outside) headrooms atZero

/-- `ReadySignaturesAt.countedCallsRefine` when no primitive call has the name of a declaration of
`P` (`outside`). -/
theorem countedCallsRefine_of_outside
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefine program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.countedCallsRefine (DeclaredNonvoid.of_outside outside) fits atZero

/-- `ReadySignaturesAt.countedCallsRefineEntries` when no primitive call has the name of a
declaration of `P` (`outside`). -/
theorem countedCallsRefineEntries_of_outside
    (readies :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefineEntries program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  readies.countedCallsRefineEntries (DeclaredNonvoid.of_outside outside) fits atZero

end ReadySignaturesAt

namespace CountedReadModule

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}

/-- `CountedReadModule.refineEntriesAbove` when no primitive call has the name of a declaration of
`P` (`outside`). -/
theorem refineEntriesAbove_of_outside
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {headroom : Nat} {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls :
      ∀ {name : Name} {signature : CallSignature program runtime}
        {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
        R name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          CountedClightCallReturnAt
            (fun reserved allocation memory =>
              above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
            program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) headroom headroom
            (nonvoidEntries signature.callee.declaration.params.toList values) state finalState
            result)
    (fits : HeadroomFits headroom) :
    CountedCallsRefineEntriesAbove above program runtime projectionIds P functions headroom R :=
  module.refineEntriesAbove (DeclaredNonvoid.of_outside outside) closed calls fits

/-- `CountedReadModule.countedEntryCalls` when no primitive call has the name of a declaration of
`P` (`outside`). -/
theorem countedEntryCalls_of_outside
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {name : Name} {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CallSignature program runtime, signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            ∀ headroom, HeadroomFits headroom → (counted = true → headroom = 0) →
              CountedClightCallReturnAt
                (fun reserved allocation memory =>
                  above reserved allocation memory ∧
                    ∀ block, reserved block → memory.validBlock block)
                program runtime projectionIds signature.callee.lowered.function
                (GeneratedValueType · signature.callee.declaration.type) headroom headroom
                (nonvoidEntries signature.callee.declaration.params.toList values) state
                finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) :=
  module.countedEntryCalls (DeclaredNonvoid.of_outside outside) call

/-- `CountedReadModule.countedCalls` when no primitive call has the name of a declaration of `P`
(`outside`). -/
theorem countedCalls_of_outside
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {name : Name} {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ signature : CallSignature program runtime, signatures name = some signature →
        ParametersTyped signature.callee.declaration.params.toList values →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            ∀ headroom, HeadroomFits headroom → (counted = true → headroom = 0) →
              CountedClightCallReturnAt
                (fun reserved allocation memory =>
                  above reserved allocation memory ∧
                    ∀ block, reserved block → memory.validBlock block)
                program runtime projectionIds signature.callee.lowered.function
                (GeneratedValueType · signature.callee.declaration.type) headroom headroom values
                state finalState result) ∧
      ((∃ entry ∈ pointers, entry.1 = name) ∨ (∃ entry ∈ cells, entry.1 = name) →
        finalState = state ∧ result = value name) :=
  module.countedCalls (DeclaredNonvoid.of_outside outside) call

/-- `CountedReadModule.countedCallsRefineAbove` when no primitive call has the name of a
declaration of `P` (`outside`). -/
theorem countedCallsRefineAbove_of_outside
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0) :
    CountedCallsRefineAbove above program runtime projectionIds P functions headroom
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  module.countedCallsRefineAbove (DeclaredNonvoid.of_outside outside) fits atZero

/-- `CountedReadModule.callReturnAbove` when no primitive call has the name of a declaration of `P`
(`outside`). -/
theorem callReturnAbove_of_outside
    (module :
      CountedReadModule above certified program runtime projectionIds P primitives functions
        counted signatures pointers cells value)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells false false callee.code)
    (guarded : counted = true → Runtime.setsGuarded true [] [] callee.code = true)
    (tables :
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory)
    {headroom : Nat} (fits : HeadroomFits headroom) (atZero : counted = true → headroom = 0)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams
          (Runtime.model
            { primitives with
              call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave })
          callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec
        (Runtime.model
          { primitives with
            call := Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave })
        .empty entryState callee.code (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom headroom arguments state
      (Source.Model.leave state bodyState) result :=
  module.callReturnAbove (DeclaredNonvoid.of_outside outside)
    baseContext_eq ready guarded tables fits atZero typed bound execution

end CountedReadModule

namespace ClosureSignaturesAt

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} {signatures : Name → Option (CallSignature program runtime)}
    {closures : Name → Option Clight.Function} {code : Name → Value} {paps : List Name}
    {callees : Name → Option (GeneratedCallee program runtime)}

/-- `ClosureSignaturesAt.callsRefine` when no primitive call has the name of a declaration of `P`
(`outside`). -/
theorem callsRefine_of_outside
    (readies :
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name) :
    CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      ClosureCallsRefine program runtime projectionIds P closures code
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) :=
  readies.callsRefine (DeclaredNonvoid.of_outside outside)

end ClosureSignaturesAt

end CertiLean.CompCert.V318.Concrete.Runtime
