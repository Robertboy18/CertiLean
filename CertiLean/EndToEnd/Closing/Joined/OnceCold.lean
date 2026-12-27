/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Once

/-!
# Bodies with join points and calls after scalar once reads from cold or warm cells

The join route with once reads (`Closing.Input.CalleeEntryReady.joinOncesRefine`) states its claim
from the caller worlds whose once cells are warm. A read of a cold cell runs the initializer and
writes the slot and the cell, so the blocks of the caller that the body keeps are those outside
them. This module states the claim from cold or warm cells for a body whose once reads come first
after its leading join declarations: `input.code = joins.foldr .jp (ScalarColdRead.chain reads
next)`, with join declarations `joins` and a body `next` of join points, steps and calls and no
once read.

* `Closing.Input.CalleeEntryReady.joinOncesColdRefine`: for an input whose `CalleeEntryReady`
  holds, header links, a profile at the runtime with the cold paths of the once reads, a call
  table, the body facts of the join route with once reads, join declarations `joins` and scalar
  once reads `reads` of distinct cells at the head of the body and a body `next` after them such
  that `JoinBodyReady.check` accepts the joins before `next` with the steps and the calls of the
  call table, the Clight function `input.function` refines the
  body over the slots and cells of the reads from every caller world in which they are cold or
  warm (`OnceColdCallRefines`).
* `Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile`: the same at a profile at the header
  of the input, with the header certificates from the profile (the form certify uses).

The reads are `ScalarColdRead.located` from the frame of the blocks they keep
(`ScalarColdRead.keptBlocks`) to that of the caller under the join environment of `joins`, the
joins are `LocatedRecursiveWith.joinPoints` before them, and the call is
`CalleeEntryReady.joinStepsCallReturn` with that head. Compiler IR → C refinement under the premises
`OnceStatics.ColdOrWarm` of the caller world and `OnceInitRefines` of each initializer, for every
declaration, profile, call table, list of leading joins, list of reads and value of the cells of
its IR types.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing.Input

variable {input : Input}

/--
**A body with join points and calls after scalar once reads refines under its closed calls from
every caller world whose cells are cold or warm (compiler IR → C refinement under the premises
`OnceStatics.ColdOrWarm` of the caller world and `OnceInitRefines` of each initializer).**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`), a profile `profile` at the runtime with the cold paths
`onceColdDispatcher input.program` with the top-half primitives with the partial applications at
the arities of the declaration, and a call table `module` over the lookup of `links`: if the body
has the facts `JoinStepsBody` with the `let`s of `joinOnceCheck profile module` and the arities
`lineArity input.directContext`, it is `joins.foldr .jp (ScalarColdRead.chain reads next)` for
join declarations `joins` and scalar once reads `reads` (`ScalarColdRead`) pairwise of distinct
cells (`ScalarColdRead.Apart`), none of whose names is a name of `links` (`unlinked`), the joins
before the body `next` after the reads, `joins.foldr .jp next`, pass `JoinBodyReady.check` with
no leaf and the `let`s of `JoinLetStep.check` and `joinCallCheck profile module`
(`nextChecked`), and the header of the input has the certificates of the specialized boxing
helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), then for all source values
`value` whose value at the name of each read has the IR type of its `let` and whose initializer
returns a word related to it (`OnceInitRefines`), the Clight function `input.function` refines the
body over the table of the slots and cells of the reads whose stored values are `value`, from
every cold or warm caller world (`OnceColdCallRefines`). The calls of `next` step by
`JoinCallStep.stepRecursive` at the frame of the blocks the reads keep, whose closed calls refine
over the lookup of `links` (`CalleeEntryReady.callsRefine_warmLinks`); the reads are
`ScalarColdRead.located` at the caller's frame under the join environment of `joins`, which
`LocatedRecursiveWith.joinPoints` declares; the call is `CalleeEntryReady.joinStepsCallReturn`
at the blocks `ScalarColdRead.keptBlocks`, which contain `OnceStatics.OutsideCells` of the table.
A once read inside a join point, after a `let` or after a call has no claim here.
-/
theorem CalleeEntryReady.joinOncesColdRefine (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program (onceColdDispatcher input.program) dispatcherIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (body :
      input.JoinStepsBody (input.joinOnceCheck profile module) (lineArity input.directContext))
    {joins : List (FunDecl .impure)} {reads : List (ScalarColdRead input)} {next : Code .impure}
    (shape : input.code = joins.foldr .jp (ScalarColdRead.chain reads next))
    (apart : reads.Pairwise ScalarColdRead.Apart)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (nextChecked :
      JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
        (fun declaration =>
          JoinLetStep.check declaration || input.joinCallCheck profile module declaration)
        [] (joins.foldr .jp next) = true)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initRefines :
      ∀ read ∈ reads, OnceInitRefines input.program read.initFunction (value read.name)) :
    OnceColdCallRefines input.program ⟨reads.map ScalarColdRead.entry, value⟩ input.function
      input.declaration input.code := by
  have refined := ready.callsRefine_warmLinks linked (onceColdDispatcher input.program)
    dispatcherIds (cells := reads.map ScalarColdRead.entry) value
    (by rw [List.all_map]; exact unlinked)
  have notExtern :
      ∀ name, ((OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored name).isSome =
          true → ∀ info cName,
        Direct.requireFunction input.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName := by
    intro other stored otherInfo cName otherRequired
    obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
    obtain ⟨read, -, same⟩ := List.mem_map.mp member
    have named : read.name = other := congrArg Prod.fst same
    subst named
    obtain ⟨info, required, callMode, -⟩ := (of_onceReadCheck read.checked).info
    have : otherInfo = info := Except.ok.inj (otherRequired.symm.trans required)
    subst this
    rw [callMode]
    exact fun mode => nomatch mode
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory cells argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid coldOrWarm filled related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
      finalRelation, resultRelated, resultTyped⟩ :=
    ready.joinStepsCallReturn body
      (extraStep := fun declaration => ∃ name arguments,
        declaration.value = .fap name arguments ∧ name ≠ input.directContext.currentFunction)
      (fun declaration accepted => by
        rcases Bool.or_eq_true_iff.mp accepted with call | read
        · exact (JoinCallStep.check_sound call).fap
        · obtain ⟨index, -, read⟩ := List.any_eq_true.mp read
          obtain ⟨target, _, _, valueShape, _, notCurrent, -⟩ :=
            BodyModule.checkOnceReadAt_elim read
          exact ⟨target.name, #[], valueShape,
            fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩)
      (fun _ step => .inl step)
      (contextCoversGlobals_of_functionArity rfl)
      (runtime := onceColdDispatcher input.program) (projectionIds := dispatcherIds)
      (primitives := (Source.Model.prims.withWarmCells
        (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
          [input.declaration])
      (kept := ScalarColdRead.keptBlocks reads reserved)
      (fun _ _ _ _ evaluation => evaluation)
      ((dataRuntimeIncludes_dispatcher input.program).lift _).scalarBoxing
      ((dataRuntimeIncludes_dispatcher input.program).lift _).constructor scalarBoxHeader
      setterHeader
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation } rfl
      (nextStep := JoinCallStep input.program
        ((Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [input.declaration])).withWarmCells
            (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored)
        input.directContext input.function (fun name => links.lookup name) [input.declaration])
      (fun _ accepted => (JoinCallStep.check_sound accepted).withWarmCells notExtern)
      (fun _ _ _ _ call preserves =>
        JoinCallStep.stepRecursive (fun _ _ _ _ _ closed => closed) refined call preserves)
      nextChecked
      (by
        intro _ rootAllocation rootExtension _ framed
        generalize (some ⟨input.declaration.params.toList, input.code⟩ : Option LexicalRoot) =
          root at framed ⊢
        rw [shape]
        exact LocatedRecursiveWith.joinPoints <| LocatedRecursiveWith.intro
          fun premises located sourceTyped _ entryExtension preserved sourceExecution =>
          (ScalarColdRead.located rfl filled reads reserved
            (fun _ member => List.mem_map_of_mem member) valueTyped initRefines apart
            (coldOrWarm.transport rootExtension (Memory.State.PreservesReservedBlocks.refl _ _))
            (LocatedRecursiveWith.intro
              fun premises located sourceTyped _ entryExtension preserved sourceExecution =>
              framed.elim premises located sourceTyped trivial entryExtension preserved
                sourceExecution)).elim
            premises located sourceTyped trivial entryExtension preserved sourceExecution)
      typed bound execution relation reservedValid related casted caller callerLocals
      callerTemps continuation temporary
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension,
    kept.mono fun _ outsideCells => ScalarColdRead.keptBlocks_of_outsideCells outsideCells,
    finalRelation, resultRelated, resultTyped⟩

/-- `CalleeEntryReady.joinOncesColdRefine` at a profile at the header of the input, with the
header certificates of the specialized boxing helpers and of `lean_ctor_set` from the profile: the
form certify uses, whose kernel decides that the profile has both. -/
theorem CalleeEntryReady.joinOncesColdRefine_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (profile :
      BodyProfile input.program (onceColdDispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (fun name => links.lookup name))
    (body :
      input.JoinStepsBody (input.joinOnceCheck profile module) (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true)
    {joins : List (FunDecl .impure)} {reads : List (ScalarColdRead input)} {next : Code .impure}
    (shape : input.code = joins.foldr .jp (ScalarColdRead.chain reads next))
    (apart : reads.Pairwise ScalarColdRead.Apart)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (nextChecked :
      JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
        (fun declaration =>
          JoinLetStep.check declaration || input.joinCallCheck profile module declaration)
        [] (joins.foldr .jp next) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initRefines :
      ∀ read ∈ reads, OnceInitRefines input.program read.initFunction (value read.name)) :
    OnceColdCallRefines input.program ⟨reads.map ScalarColdRead.entry, value⟩ input.function
      input.declaration input.code :=
  ready.joinOncesColdRefine linked profile module body shape apart unlinked nextChecked
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down) value valueTyped initRefines

end Closing.Input

end CertiLean.EndToEnd
