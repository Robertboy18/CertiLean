/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredCall
import CertiLean.Simulation.Concrete.Body.CoveredRead
import CertiLean.Simulation.Concrete.Body.PersistentRead
import CertiLean.Simulation.Concrete.Heap.CoveredReadImage
import CertiLean.Simulation.Concrete.Heap.PersistentReadModule

/-!
# Modules whose bodies pass a read check

The analogue of `CoveredModule.of_checked` (`Body/CoveredCall.lean`) for bodies that begin with
reads of the tables of their call table, borrowed (`checkCoveredReads`) or owned
(`checkPersistentReads`), named by the kind `persistent` of `checkReads`:

* `CoveredReadReady.mono`, `PersistentReadReady.mono`: the bodies at a larger headroom
  (`CoveredRunReady.mono` under the reads).
* `ReadModule.of_checked`: a module whose every body passes `checkReads persistent` on its owned
  parameters within a budget at most the cost of its signature is a `ReadModule persistent above`
  at the tables `module.statics` and `module.cells` of the call table, for every premise `above`
  that passes to later worlds and larger reserved sets and places the tables at every callee, when
  the calls of the read names return their values, no declaration has a read name and, for owned
  reads, the primitives keep the uncounted objects (`checkCoveredReads_sound`,
  `checkPersistentReads_sound`). For all programs, modules and call tables.
* `ReadModule.exists_of_callees`: a module whose declarations have generated callees whose bodies
  pass `checkReads persistent` with the call check of the call table, and at whose direct contexts
  `above` places the tables, has signatures that make it a `ReadModule persistent above`
  (`CountedSignature.exists_of_callees`, `BodyModule.coveredCallsChecked`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

section Mono

variable {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {owned : List FVarId}
    {code : Code .impure}

/-- `CoveredReadReady` at a larger headroom: the reads keep the headroom and the covered rest is
`CoveredRunReady.mono`. -/
theorem CoveredReadReady.mono
    (ready : CoveredReadReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
    ∀ {headroom'}, headroom ≤ headroom' → CoveredReadReady certified program runtime projectionIds
      primitives directContext returnType caller signatures frame finalHeadroom pointers cells
      headroom' owned code := by
  induction ready with
  | covered ready => exact fun more => .covered (ready.mono more)
  | groundRead a b c d e f g h i j k fresh _ ih =>
      exact fun more => .groundRead a b c d e f g h i j k fresh (ih more)
  | onceRead a b c d e f g h i j k l m n o p q r s t fresh _ ih =>
      exact fun more => .onceRead a b c d e f g h i j k l m n o p q r s t fresh (ih more)

/-- `PersistentReadReady` at a larger headroom: the owned reads, the projections, the literals and
the nodes of a covered body keep the headroom or, for `inc` and `call`, add their counts and costs
to it as in `CoveredRunReady.mono`, and the covered rest is `CoveredReadReady.mono`. -/
theorem PersistentReadReady.mono
    (ready : PersistentReadReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
    ∀ {headroom'}, headroom ≤ headroom' → PersistentReadReady certified program runtime
      projectionIds primitives directContext returnType caller signatures frame finalHeadroom
      pointers cells headroom' owned code := by
  induction ready with
  | covered ready => exact fun more => .covered (ready.mono more)
  | groundRead a b c d e f g h i j k fresh _ ih =>
      exact fun more => .groundRead a b c d e f g h i j k fresh (ih more)
  | onceRead a b c d e f g h i j k l m n o p q r s t fresh _ ih =>
      exact fun more => .onceRead a b c d e f g h i j k l m n o p q r s t fresh (ih more)
  | projection a b c d e fresh _ ih =>
      exact fun more => .projection a b c d e fresh (ih more)
  | scalarLiteral a b c d fresh e _ ih =>
      exact fun more => .scalarLiteral a b c d fresh e (ih more)
  | natural a b c d e f g fresh _ ih =>
      exact fun more => .natural a b c d e f g fresh (ih more)
  | boxedScalar a b c d e f g _ ih => exact fun more => .boxedScalar a b c d e f g (ih more)
  | @inc headroom _ _ count _ _ includes header small _ ih =>
      intro headroom' more
      obtain ⟨extra, rfl⟩ : ∃ extra, headroom' = headroom + extra + count :=
        ⟨headroom' - count - headroom, by omega⟩
      exact .inc includes header small (ih (Nat.le_add_right _ _))
  | persistentInc _ ih => exact fun more => .persistentInc (ih more)
  | reference a b c d e f g h i _ ih => exact fun more => .reference a b c d e f g h i (ih more)
  | scalarSet a b c d e f _ ih => exact fun more => .scalarSet a b c d e f (ih more)
  | usizeSet a b c d _ ih => exact fun more => .usizeSet a b c d (ih more)
  | @call headroom _ _ _ _ _ signature _ a notTail b c d e f g h i j _ ih =>
      intro headroom' more
      obtain ⟨extra, rfl⟩ : ∃ extra, headroom' = headroom + extra + signature.cost :=
        ⟨headroom' - signature.cost - headroom, by omega⟩
      exact .call a notTail b c d e f g h i j (ih (Nat.le_add_right _ _))

end Mono

/-- The check of a body of reads of the kind `persistent`: `checkPersistentReads` (owned reads)
when `persistent`, else `checkCoveredReads` (borrowed reads). -/
def checkReads (persistent : Bool) {functions : Name → Option Clight.Function}
    (module : BodyModule program functions) (callee : GeneratedCallee program runtime)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → Nat → List FVarId → Code .impure → Bool :=
  bif persistent then checkPersistentReads module callee call
  else checkCoveredReads module callee call

/-- **A module whose bodies pass the read check of the kind `persistent` is a module of reads of
that kind, for all programs.** At the premises of `CoveredModule.of_checked` with `checkReads
persistent` in place of `checkCoveredBody` at a call table `module`: for every premise `above`
that passes to later worlds (`transport`) and larger reserved sets (`mono`) and places the statics
of `module` with the values `value` and warms its cells at the direct context of every callee
(`tables`), when the cells' values have their IR types (`valueTyped`), the calls of the read names
keep the state and return their values (`reads`, `onceReads`), no declaration of `P` has a read
name (`undeclared`), every declaration of `P` has a signature (`members`) and, for owned reads,
the primitives keep the uncounted objects (`keep`), the module is a `ReadModule persistent above`
at the tables of `module`. Borrowed reads: `checkCoveredReads_sound` at every final headroom,
raised to the cost by `CoveredReadReady.mono`. Owned reads: `checkPersistentReads_sound` at every
call relation and final headroom, raised by `PersistentReadReady.mono`; the bodies have no `del`
(`PersistentReadReady.delFree`). -/
theorem ReadModule.of_checked (persistent : Bool)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function} (module : BodyModule program functions)
    {value : Name → SourceValue}
    (input_eq : program.input = certified.program)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none)
    (distinct : ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (transport : WarmTransport above) (mono : WarmMono above)
    (tables :
      ∀ name signature, signatures name = some signature →
        ∀ reserved allocation memory, above reserved allocation memory →
          (StaticValues.mk module.statics value).PlacedAt signature.callee.directContext
              program.input reserved allocation memory ∧
            (OnceStatics.mk (module.cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              program.input reserved allocation memory)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (reads :
      ∀ entry ∈ module.statics, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ module.cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ module.statics, entry.1 ≠ d.name) ∧
        ∀ entry ∈ module.cells, entry.1 ≠ d.name)
    (members : ∀ d ∈ P, ∃ signature, signatures d.name = some signature)
    (keep : persistent = true → primitives.KeepsUncounted)
    (checked : ∀ name signature, signatures name = some signature →
      ∃ (check : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (fuel budget : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures check ∧
        checkReads persistent module signature.callee check fuel budget
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    ReadModule persistent above projectionIds primitives P signatures module.statics
      module.cells value := by
  have context : ∀ signature : CountedSignature certified program runtime,
      ∃ d : Decl .impure, signature.callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := d.name
        currentParameters := d.params } := fun signature =>
    ⟨_, by rw [signature.callee.context_eq, signature.baseContext_eq]⟩
  cases persistent <;> dsimp only [ReadModule, Bool.cond_true, Bool.cond_false]
  · exact {
      input_eq, declaration_eq, primitive, distinct, transport, mono, tables, valueTyped, reads,
      onceReads, undeclared
      ready := fun name signature signature_eq frame headroom => by
        obtain ⟨check, fuel, budget, within, calls, body⟩ := checked name signature signature_eq
        exact (checkCoveredReads_sound (frame := frame) (finalHeadroom := headroom) includes
          decrementRefinement incrementHeader decrementHeader lets ⟨context signature, literals⟩
          constructors calls signature.callee.returnTypesReady body).mono
          (Nat.add_le_add_left within headroom) }
  · have sound : ∀ name signature, signatures name = some signature →
        ∀ (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
          CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) frame headroom,
        PersistentReadReady certified program runtime projectionIds { primitives with call := call }
          signature.callee.directContext signature.callee.declaration.type
          signature.callee.lowered.function signatures frame headroom module.statics module.cells
          (headroom + signature.cost)
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code := by
      intro name signature signature_eq call frame headroom
      obtain ⟨check, fuel, budget, within, calls, body⟩ := checked name signature signature_eq
      exact (checkPersistentReads_sound (primitives := { primitives with call := call })
        (frame := frame) (finalHeadroom := headroom) calls includes
        ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ incrementHeader
        decrementHeader
        ⟨lets.1, lets.2.1, lets.2.2.1, ⟨lets.2.2.2.1.box, lets.2.2.2.1.unbox⟩, lets.2.2.2.2⟩
        ⟨context signature, literals⟩ constructors input_eq signature.callee.returnTypesReady
        body).mono
        (Nat.add_le_add_left within headroom)
    exact {
      input_eq, declaration_eq, primitive, distinct, transport, mono, tables, valueTyped, reads,
      onceReads, undeclared
      keep := keep rfl
      ready := sound
      delFree := fun d member body value_eq => by
        obtain ⟨signature, signature_eq⟩ := members d member
        obtain rfl := declaration_eq _ signature signature_eq d member rfl
        have code_eq : DeclValue.code body = .code signature.callee.code :=
          value_eq.symm.trans signature.callee.value
        injection code_eq with body_eq
        subst body_eq
        exact (sound _ signature signature_eq primitives.call [] 0).delFree }

/-- **A module whose declarations have generated callees whose bodies pass the read check of the
kind `persistent` has signatures that make it a module of reads of that kind, for all programs.**
At the premises of `CoveredModule.exists_of_callees` with `checkReads persistent` at the call
table `module` in place of `checkCoveredBody`, and with `above` placing the statics of `module`
and warming its cells at the direct context of every callee of `callees`, the signatures of
`CountedSignature.exists_of_callees` make `P` a `ReadModule persistent above` at the tables of
`module` (`ReadModule.of_checked`), when `above` passes to later worlds and larger reserved sets,
the cells' values have their IR types, the calls of the read names keep the state and return
their values, no declaration of `P` has a read name and, for owned reads, the primitives keep the
uncounted objects. -/
theorem ReadModule.exists_of_callees (persistent : Bool)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (callProfile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (costs : Name → Nat) {value : Name → SourceValue}
    (input_eq : program.input = certified.program)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∃ fuel budget, budget ≤ costs d.name ∧
          checkReads persistent module callee (module.coveredCall callProfile P callee costs)
            fuel budget
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true) ∧
        ∀ reserved allocation memory, above reserved allocation memory →
          (StaticValues.mk module.statics value).PlacedAt callee.directContext program.input
              reserved allocation memory ∧
            (OnceStatics.mk (module.cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              program.input reserved allocation memory)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (transport : WarmTransport above) (mono : WarmMono above)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (reads :
      ∀ entry ∈ module.statics, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ module.cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ module.statics, entry.1 ≠ d.name) ∧
        ∀ entry ∈ module.cells, entry.1 ≠ d.name)
    (keep : persistent = true → primitives.KeepsUncounted) :
    ∃ signatures : Name → Option (CountedSignature certified program runtime),
      ReadModule persistent above projectionIds primitives P signatures module.statics
          module.cells value ∧
        ∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function := by
  obtain ⟨signatures, declaration_eq, primitive, distinct, good, covers, members, -⟩ :=
    CountedSignature.exists_of_callees (certified := certified) costs
      (fun callee =>
        (∃ fuel budget, budget ≤ costs callee.declaration.name ∧
          checkReads persistent module callee (module.coveredCall callProfile P callee costs)
            fuel budget
            (CertiLean.Runtime.ownedArguments
              (callee.declaration.params.toList.map (·.borrow))
              (callee.declaration.params.toList.map (·.fvarId))) callee.code = true) ∧
        ∀ reserved allocation memory, above reserved allocation memory →
          (StaticValues.mk module.statics value).PlacedAt callee.directContext program.input
              reserved allocation memory ∧
            (OnceStatics.mk (module.cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              program.input reserved allocation memory)
      (fun d mem => by
        obtain ⟨callee, rfl, base, lookup, checked, placed⟩ := callees d mem
        exact ⟨callee, rfl, base, lookup, checked, placed⟩)
      nodup mapped primitive distinct
  refine ⟨signatures, ReadModule.of_checked persistent module input_eq declaration_eq primitive
    distinct includes decrementRefinement incrementHeader decrementHeader lets literals
    constructors transport mono (fun name signature some_eq => (good name signature some_eq).2.2.2)
    valueTyped reads onceReads undeclared (fun d mem => (members d mem).imp fun _ named => named.1)
    keep ?_, members⟩
  intro name signature some_eq
  obtain ⟨cost_eq, name_eq, ⟨fuel, budget, within, body⟩, -⟩ := good name signature some_eq
  refine ⟨module.coveredCall callProfile P signature.callee costs, fuel, budget, ?_,
    BodyModule.coveredCallsChecked covers declaration_eq fun name signature some_eq =>
      (good name signature some_eq).1, body⟩
  rw [cost_eq, ← name_eq]
  exact within

end CertiLean.CompCert.V318.Concrete.Runtime
