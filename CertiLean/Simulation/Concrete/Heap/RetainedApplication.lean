/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Counted.MemberStep
import CertiLean.Simulation.Concrete.Heap.Int.BuilderCall

/-!
# The call of a numeric module member followed by retained fields

`IntBuilder.continuation temp body` is `body`, preceded by the checked release `dec y` when
`temp = some y`.

`BodyModule.retainedPresentApplication` proves `LocatedRecursiveWith` for
`.let declaration (IntBuilder.continuation temp body)` at the precondition
`IntBuilder.Before temp drops (fields.length + fields.length)`, with the frame, joins, source
result and result relation of the premise `nextRecursive` for the suffix `next`. The `let` is a
call that passes `BodyModule.checkPresentCallAt` with a `CountedLetCall` certificate from
`IntBuilder.Before` to `IntBuilder.After` (`site`), and `Retaining.split?` splits `body` into the
retained fields `fields` and `next`. The other premises: the program is the certified one at
the LP64 target, `primitives` has the decrement and delete of `base`, the calls refine
(`entries`) and the root memory is warm (`rootWarm`), the fields pass `Retaining.check` and `body`
passes `checkAtWith`, the optional release and the holes of `next` are `CalleeBodyReadyWith`, and
the invariant `extra` meets `ties`, `TieKeeps`, `DropsKeeps` and `KeepsLetAssign`. The room
covers two increments per field, one in the builder and one when the field is retained. The proof
composes `BodyModule.countedPresentStep` for the call, `CalleeBodyReadyWith.countedDropStep` for
the optional release, and `BodyModule.retainedFieldsOnDropsWithBase` with
`LocatedRecursiveWith.withCountsOfFit` for the fields.

`BodyModule.retainedApplication` is the same rule at the premise `BodyModule.checkMemberCall`,
which adds to `checkPresentCallAt` that the caller is a declaration of `P` and that the called
name is not the caller's name.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}

    {returnType : Expr} {next : Code .impure}

/-- A checked temporary release is optional between a member call and projection. -/
def IntBuilder.continuation (temp : Option FVarId) (body : Code .impure) : Code .impure :=
  match temp with
  | none => body
  | some y => .dec y 1 true false none body

/-- Compose a numeric member with its checked retention prefix and counted suffix.
Each computed field costs one increment in the builder and one when retained. -/
theorem BodyModule.retainedPresentApplication
    {index : Nat} {temp : Option FVarId} {declaration : LetDecl .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {body : Code .impure} {fields : List (LetDecl .impure × Bool)} {tails : Bool}
    {drops : List FVarId} {ghost : MpzGhost}
    (checkedProgramInput : program.input = certified.program)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}

    (sameDec : primitives.decrement = base.decrement)
    (sameDel : primitives.delete = base.delete)
    (member : module.checkPresentCallAt P callee.directContext callee.lowered.function
      index declaration
      (IntBuilder.continuation temp body) = true)
    (dropReady : ∀ y, temp = some y →
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true (.dec y 1 true false none body))
    (ties : ∀ {allocation : BlockAllocation} {s : Runtime.State} {memory : Memory.State},
      extra allocation s memory → ghost.headed.Ties allocation s.heap memory)
    (tieKeeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        countedBigArguments P name arguments state →
          EntriesRun (ClightCallRunAt (fun allocation state memory =>
            WithCounts 0 extra allocation state memory ∧
            RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
              allocation state memory) program runtime projectionIds) P name function
            resultTyped arguments state finalState result) P functions primitives.call)

    (site : CountedLetCall primitives (countedBigArguments P)
      (some (IntBuilder.Before temp drops (fields.length + fields.length)))
      (some (IntBuilder.After temp declaration.fvarId drops fields.length fields.length)) declaration)
    (parsed : Retaining.split? declaration.fvarId body = some (fields, next))
    (ordered : Retaining.check declaration.fvarId 0 fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      body = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true hole)
    (keeps : DropsKeeps projectionIds extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P base
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
        (some fun s => s.HeapBelowNext ∧ s.DropsBig drops)
        program runtime primitives projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next [] none [WithCounts 0 extra])
    :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (IntBuilder.Before temp drops (fields.length + fields.length)))
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration (IntBuilder.continuation temp body))
      [] none [WithCounts 0 extra] := by
  have adapt : Runtime.DecrementRefinement base → Runtime.DecrementRefinement primitives := by
    intro h
    constructor
    · rw [sameDec]
      exact h.decrement
    · rw [sameDel]
      exact h.delete
  have retained := BodyModule.retainedFieldsOnDropsWithBase (certified := certified)
    checkedProgramInput callee.functionNames compatibility directTarget parsed
    (Nat.zero_add _) ordered checked holes keeps extraLet nextRecursive adapt
  rw [Nat.zero_add] at retained
  have suffix := LocatedRecursiveWith.withCountsOfFit retained
  refine BodyModule.countedPresentStep member tieKeeps rootWarm entries site ?_
  cases temp with
  | none => exact suffix
  | some y =>
    exact CalleeBodyReadyWith.countedDropStep sameDec sameDel (dropReady y rfl)
      checkedProgramInput keeps.preserveTarget (IntBuilder.temporary keeps ties).frees suffix

/-- Specialization when the caller is itself a member of the module. -/
theorem BodyModule.retainedApplication
    {index : Nat} {temp : Option FVarId} {declaration : LetDecl .impure}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {body : Code .impure} {fields : List (LetDecl .impure × Bool)} {tails : Bool}
    {drops : List FVarId} {ghost : MpzGhost}
    (checkedProgramInput : program.input = certified.program)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}

    (sameDec : primitives.decrement = base.decrement)
    (sameDel : primitives.delete = base.delete)
    (member : module.checkMemberCall P callee.toJoinedCallee index declaration
      (IntBuilder.continuation temp body) = true)
    (dropReady : ∀ y, temp = some y →
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true (.dec y 1 true false none body))
    (ties : ∀ {allocation : BlockAllocation} {s : Runtime.State} {memory : Memory.State},
      extra allocation s memory → ghost.headed.Ties allocation s.heap memory)
    (tieKeeps : TieKeeps projectionIds extra)
    (rootWarm : warm reserved rootAllocation rootMemory)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        countedBigArguments P name arguments state →
          EntriesRun (ClightCallRunAt (fun allocation state memory =>
            WithCounts 0 extra allocation state memory ∧
            RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
              allocation state memory) program runtime projectionIds) P name function
            resultTyped arguments state finalState result) P functions primitives.call)

    (site : CountedLetCall primitives (countedBigArguments P)
      (some (IntBuilder.Before temp drops (fields.length + fields.length)))
      (some (IntBuilder.After temp declaration.fvarId drops fields.length fields.length)) declaration)
    (parsed : Retaining.split? declaration.fvarId body = some (fields, next))
    (ordered : Retaining.check declaration.fvarId 0 fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      body = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true hole)
    (keeps : DropsKeeps projectionIds extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P base
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
        (some fun s => s.HeapBelowNext ∧ s.DropsBig drops)
        program runtime primitives projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next [] none [WithCounts 0 extra])
    :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (IntBuilder.Before temp drops (fields.length + fields.length)))
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration (IntBuilder.continuation temp body))
      [] none [WithCounts 0 extra] := by
  unfold BodyModule.checkMemberCall at member
  simp only [Bool.and_eq_true] at member
  exact BodyModule.retainedPresentApplication checkedProgramInput compatibility directTarget
    sameDec sameDel member.1.1 dropReady ties tieKeeps rootWarm entries site parsed ordered
    checked holes keeps extraLet nextRecursive

end CertiLean.CompCert.V318.Concrete.Runtime
