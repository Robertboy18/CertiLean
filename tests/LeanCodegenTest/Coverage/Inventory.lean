/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Coverage
import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegen.Simulation.Concrete.Body.Callee
import LeanCodegen.Simulation.Concrete.Body.Counted
import LeanCodegen.Simulation.Concrete.Body.ObjTag
import LeanCodegen.Simulation.Concrete.Body.Shaped
import LeanCodegen.Simulation.Concrete.Call.Header
import LeanCodegen.Simulation.Concrete.Call.Module
import LeanCodegen.Simulation.Concrete.Closure.LetRecursive
import LeanCodegen.Simulation.Concrete.Cases.ObjTag
import LeanCodegen.Simulation.Concrete.Data.Decrement
import LeanCodegen.Simulation.Concrete.Data.ProjLetFact
import LeanCodegen.Simulation.Concrete.Data.RefCount
import LeanCodegen.Simulation.Concrete.Data.Release
import LeanCodegen.Simulation.Concrete.Data.ScalarSet
import LeanCodegen.Simulation.Concrete.Data.ScalarSetInternal
import LeanCodegen.Simulation.Concrete.Heap.Boundary
import LeanCodegen.Simulation.Concrete.Heap.CallFloor
import LeanCodegen.Simulation.Concrete.Heap.DecrementCall
import LeanCodegen.Simulation.Concrete.Heap.ModuleBoundary
import LeanCodegen.Simulation.Concrete.Heap.ScalarSet
import LeanCodegen.Simulation.Concrete.Heap.Unbox
import LeanCodegen.Simulation.Concrete.Jump.Bodies
import LeanCodegen.Simulation.Concrete.Jump.Framed
import LeanCodegen.Simulation.Concrete.Jump.Recursive
import LeanCodegen.Simulation.Concrete.Let.BigNat
import LeanCodegen.Simulation.Concrete.Let.String
import LeanCodegen.Simulation.Concrete.SelfTail.Let
import LeanCodegen.Simulation.Let.ClosureApplication
import LeanCodegen.Runtime.Concrete.ClosureApply
import LeanCodegen.Source.Answer
import LeanCodegen.Source.Choose
import LeanCodegen.Source.Classify
import LeanCodegen.Source.ColorCode
import LeanCodegen.Source.GetOr0
import LeanCodegen.Source.Identity
import LeanCodegen.Source.IsSome
import LeanCodegen.Source.Mixed
import LeanCodegen.Source.Pick

/-!
# The coverage inventory of impure LCNF

The rows below state, for each of the constructors of Lean 4.35's impure LCNF syntax that the
environment lists (`Coverage.impureConstructors`: 14 of `LetValue`, 13 of `Code`), the general
results that cover it, the claim level they reach and the open obligation. Every cited
declaration is a `` ``name `` literal, so this module does not elaborate once one is renamed or
deleted, and `Coverage.run` fails when Lean adds, removes or reorders an impure constructor.

The inventory gate (`Coverage.gate`) requires of every row a validator node (a `CalleeBodyReadyWith`
constructor in `ready`), a framed step and an ownership rule, except the requirements that
`exemptions` lists with their reasons. The gate fails when a row meets an exempted requirement,
so an exemption goes as soon as its requirement is met; the `#guard_msgs` below pins the number of
exemptions. A requirement is met when the cited names exist, not by what they state
(`Coverage.Row.meets`).
-/

namespace LeanCodegenTest.Coverage

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Tactic.Coverage
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd

/-- The `certify_codegen` fragments whose bodies are chains of literal and erased `let`s. -/
def literalFragments : List Name :=
  [``Fragment.straightLine, ``Fragment.casesLine, ``ObjectFragment.tag, ``ObjectFragment.field]

/-- The rows of `LetValue`. -/
def letValueRows : List Row := [
  { construct := ``LetValue.lit
    ready := [``CalleeBodyReady.natural, ``CalleeBodyReady.scalarLiteral]
    framed := [``LocatedRecursiveWith.naturalLet, ``LocatedRecursiveWith.scalarLet]
    located := [``LocatedRecursiveWith.naturalLet,
      ``LocatedRecursiveWith.scalarLet,
      ``CstrNaturalLetEdge.ofLocatedEntry,
      ``StringLetEdge.ofLocatedEntry]
    fragments := literalFragments
    examples := [``Source.Answer.answer_clight]
    obligation := "String literals and natural literals from `UInt32.size` on have located \
      edges (allocation by `lean_mk_string`, `lean_cstr_to_nat`) but no recursive step, no \
      `CalleeBodyReady` constructor and no fragment." },
  { construct := ``LetValue.erased
    ready := [``CalleeBodyReady.erased]
    framed := [``LocatedEntryRelation.framedErasedLetRecursive]
    located := [``LocatedRecursiveWith.boxedScalarLet]
    fragments := literalFragments
    obligation := "The object type of the destination and the literal runtime are premises of \
      the constructor, not derived from the checked program." },
  { construct := ``LetValue.fvar
    located := [``ClosureApplicationLetExecution.steps,
      ``ClosureBlockRelation.exists_applyExclusiveCall]
    obligation := "Closure application: only the Clight steps of the statement given the \
      execution of the `lean_apply_n` call, and `lean_apply_n` (every fixed arity `n`) on an \
      exclusive closure that it saturates; under- and over-application, shared closures and \
      `lean_apply_m` are open." },
  { construct := ``LetValue.ctor
    ready := [``CalleeBodyReady.constructor, ``CalleeBodyReady.constructorSetters,
      ``CalleeBodyReady.scalarConstructor]
    framed := [``LocatedEntryRelation.referenceConstructorLetFramedRecursive,
      ``LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive,
      ``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive,
      ``LocatedRecursiveWith.boxedScalarLet]
    located := [``LocatedEntryRelation.referenceConstructorLetRecursive]
    obligation := "A constructor with no runtime field has a framed step at every index below \
      `2 ^ 31`, whose C code is `lean_box(index)` (`CalleeBodyReady.scalarConstructor`, \
      `LocatedRecursiveWith.boxedScalarLet`); it has no step on the straight-line and data routes. \
      Layout, allocation and setter premises are not derived from the checked program; in \
      callee bodies a constructor let is followed by no setters or by its front setter chain \
      (`CalleeBodyReady.constructorSetters`); no fragment." },
  { construct := ``LetValue.oproj
    ready := [``CalleeBodyReady.projection, ``CountedRunReady.projection]
    framed := [``LocatedRecursiveWith.projectionLet]
    located := [``LocatedRecursiveWith.projectionLet,
      ``LocatedEntryRelation.projectionLetFactRecursive]
    fragments := [``ObjectFragment.field]
    examples := [``Source.GetOr0.getOr0_clight]
    obligation := "Field validity is a premise, not derived from a heap invariant; the step is \
      stated at the projection identifiers of the generated-main inline header." },
  { construct := ``LetValue.uproj
    obligation := "No step: the load of a `size_t` field at its offset is open." },
  { construct := ``LetValue.sproj
    obligation := "No step: the load of a scalar field at its offset (each width, byte order, \
      alignment) is open." },
  { construct := ``LetValue.fap
    ready := [``CalleeBodyReady.call, ``CalleeBodyReady.externCall, ``ShapedBodyReady.call,
      ``ShapedBodyReady.externCall, ``CountedCallRunReady.call]
    framed := [``LocatedRecursiveWith.callLet, ``LocatedRecursiveWith.externCallLet]
    located := [``LocatedRecursiveWith.callLet,
      ``LocatedEntryRelation.countedCalleeLetRecursive,
      ``LocatedEntryRelation.countedCalleeLetRecursive_countsAtLeast,
      ``CountedModule.countedCallRuns, ``CountedModule.heapBoundary_of_closedCall,
      ``LocatedRecursiveWith.externCallLet,
      ``LocatedRecursiveWith.selfTailLet,
      ``callsRefine_closeCalls, ``bodiesRefine_of_moduleCallees, ``Header.callsRefine_prim]
    obligation := s!"Erased arguments in `CalleeBodyReady`, functions of other modules, externs \
      outside `Source.primNames` (the `Nat` externs and the {Source.rowNames.length} integer and \
      `Bool` externs of the header rows, `UInt8.decEq` among them, `Source.rowOf?`), and self tail \
      calls in `CalleeBodyReady` are open; the calls of the header-table externs run on Clight \
      (`Header.callsRefine_prim`), and the line route (since hdr 99f43f46) and the module route \
      (since hdr 5759656d) link them into the generated program (`Header.HeaderLink`, \
      `LineCalleeReady.callRefines_linked`, `moduleCallRefines_linked`), at level (1) only; the \
      counted call `let` of a counted callee (`CountedCallRunReady.call`, \
      `countedCalleeLetRecursive`, `LeanCodegen/Simulation/Concrete/Heap/CallLet.lean:578`) runs \
      in the closed-call semantics \
      of the module; the closed calls of a counted module, whose declarations may call each \
      other, are counted call runs that keep the caller's `HeapBoundary` \
      (`CountedModule.countedCallRuns`, `CountedModule.heapBoundary_of_closedCall`); the call \
      route of `certify` states level (3), without `f.codegen.refines`, for a generated body \
      whose calls are of functions of the C file that it certifies first \
      (`Tactic.Codegen.certifyCalls`, `LeanCodegen/Tactic/Codegen/CallRoute.lean:516`); no \
      `certify_codegen` fragment." },
  { construct := ``LetValue.pap
    ready := [``CalleeBodyReadyAt.pap]
    framed := [``LocatedEntryRelation.countedPapLetRecursive]
    located := [``LocatedEntryRelation.papLetRecursive]
    obligation := "Only in counted bodies: the constructor `CalleeBodyReadyAt.pap` asks \
      `counted = true`, and the validator's `pap` node gives it (`BodyProfile.checkPap_sound`, \
      `LeanCodegen/Simulation/Concrete/Body/Validate.lean:1258`) for a `let` at an object type \
      whose arguments are variables or erased (EmitC stores `lean_box(0)` for an erased one, with \
      the header of `lean_box` in the profile), of a function whose emitted C function checks \
      (`papSourceCheck`), with more parameters than arguments and fewer than `2 ^ 16`, at the \
      arity that the profile's partial applications give it (on the counted route of `certify`, \
      the arities of the definitions of the C file, `Counted.papReason?`). Its step is the \
      counted `countedPapLetRecursive` \
      (`LeanCodegen/Simulation/Concrete/Heap/CountedPap.lean:128`), which writes the fresh \
      closure's count `1`, in the counted simulation of a certified body \
      (`CalleeBodyReadyAt.countedReturnRecursive`, \
      `LeanCodegen/Simulation/Concrete/Heap/CountedSteps.lean:746`), which gives \
      `EntryCountedRefines` at headroom 0 (`CalleeEntryReady.entryCountedRefines`, \
      `LeanCodegen/EndToEnd/Closing/Counted.lean:262`): level (1) under the entry premise \
      `CountsReady 0`; the generated callee of a body that creates partial applications has the \
      partial-application readiness of its Clight model \
      (`Closing.Input.partialApplicationsReadyAt`). On the compiler's body of `addTo`, whose \
      closure captures an object parameter, `addTo_checkPap` evaluates `checkPap` in the kernel, \
      `addTo_bodyReady` applies `checkPap_sound` to it, and `addTo_clightRun` \
      (`tests/LeanCodegenTest/Codegen/CountedPap.lean:206`) runs the Clight function of `addTo` \
      on every heap argument from the source run `addTo_sourceRun` (`:184`); `lengthAdder` \
      partially applies `addLength._boxed` to an erased argument. Open: partial applications \
      outside counted bodies, or of a function that is not a definition of the C file \
      (`addBoxed`, of `Nat.add._boxed`, ends in G); the closure invariant of the uncounted step \
      `papLetRecursive` is not preserved through continuations and calls." },
  { construct := ``LetValue.reset
    rejectedBy := [``LetReady]
    obligation := "Rejected by readiness (`LetReady`): `expandResetReuse` removes it before the \
      emitter in Lean 4.35; a phase-invariant check of the recorded program is open." },
  { construct := ``LetValue.reuse
    rejectedBy := [``LetReady]
    obligation := "Rejected by readiness (`LetReady`), as `reset`." },
  { construct := ``LetValue.box
    ready := [``CalleeBodyReady.box, ``ShapedBodyReady.box]
    framed := [``LocatedEntryRelation.boxLetFramedRecursive]
    located := [``LocatedEntryRelation.boxLetRecursive]
    obligation := "The boxing steps of the primitive set are a contract (`BoxingRefinement`), \
      on a little-endian target; no fragment." },
  { construct := ``LetValue.unbox
    ready := [``CalleeBodyReady.unboxUInt32, ``CountedCallRunReady.unbox]
    framed := [``LocatedRecursiveWith.unboxUInt32Let]
    located := [``LocatedRecursiveWith.unboxUInt32Let,
      ``LocatedEntryRelation.countedUnboxUInt32LetRecursive]
    fragments := [``ObjectFragment.field]
    examples := [``Source.GetOr0.getOr0_clight]
    obligation := "Only `UInt32`: unboxing to `UInt8`, `UInt16`, `UInt64`, `USize`, `Float` and \
      `Float32` is open. The counted step runs in counted call runs (`EndToEnd.FieldOf` as a \
      counted module, `fieldOf_countedModule`, `tests/LeanCodegenTest/Heap/FieldOf.lean:221`)." },
  { construct := ``LetValue.isShared
    obligation := "No step: `lean_is_exclusive` and its relation to ownership are open." }]

/-- The rows of `Code`. -/
def codeRows : List Row := [
  { construct := ``Code.let
    framed := [``CalleeBodyReady.framedLocatedRecursive, ``ModuleCallee.ofReady]
    fragments := [``Fragment.straightLine, ``Fragment.casesLine, ``ObjectFragment.tag,
      ``ObjectFragment.field]
    obligation := "Covered as its value is (the `LetValue` table)." },
  { construct := ``Code.jp
    framed := [``FramedLocatedRecursiveOn.joinPoint,
      ``FramedLocatedRecursiveUnder.joinPoint_of_body]
    located := [``LocatedEntryRelation.joinPointRecursive]
    obligation := "No `CalleeBodyReady` constructor (`CalleeBodyReady.emitJoinPoints_eq`: a \
      certified body emits no join point); the join environment and its invariant are premises. \
      The framed step at every Clight tail and lexical root (`FramedLocatedRecursiveOn`, \
      `LeanCodegen/Simulation/Concrete/Call/Framed.lean:122`) gives the framed body of `joinLit` \
      (`framedBodyCertificate`, `tests/LeanCodegenTest/Body/ShapedJoin.lean:371`), with the jump \
      environment from the emitted origins of any number of joins on the emission spine \
      (`EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine`, \
      `LeanCodegen/Simulation/Concrete/Jump/Spine.lean:1204`, under `CodeJoinsOnSpine`, checked \
      by `CodeJoinsOnSpine.check`, `:553`); the join bodies are not a circular premise: under \
      every source join environment that extends a syntactic one they grow by one fresh \
      declaration proved at the smaller environment (`FramedJoinBodies.insert`, \
      `LeanCodegen/Simulation/Concrete/Jump/Bodies.lean:286`), which gives the body of `joinLit` \
      (`underRecursive`, `tests/LeanCodegenTest/Body/JoinBodies.lean:131`); `certify` does not \
      use it (`GeneratedCallee.joinPoints`)." },
  { construct := ``Code.jmp
    framed := [``JumpStructuralEnvironment.framedJumpRecursiveOnAt,
      ``FramedLocatedRecursiveUnder.jump]
    located := [``JumpStructuralEnvironment.jumpRecursive]
    obligation := "No `CalleeBodyReady` constructor; the jump environment, the argument setup \
      and the continuation simulation are premises, also of the framed step at every Clight \
      tail and lexical root (`framedJumpRecursiveOnAt`, \
      `LeanCodegen/Simulation/Concrete/Jump/Framed.lean:145`). The \
      structural jump environment is built from the emitted origins of the spine joins \
      (`JumpStructuralEnvironment.ofSpineJoinOrigins`, \
      `LeanCodegen/Simulation/Concrete/Jump/Spine.lean:1301`), which \
      `EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine` (`:1204`) gives from the function \
      section certificate for any number of joins on the emission spine (`CodeJoinsOnSpine`, \
      `:421`, with its Bool check `CodeJoinsOnSpine.check`, `:553`) when the entry is not boxed \
      and no parameter is `void`; boxed entries, `void` parameters and joins outside the spine \
      are open." },
  { construct := ``Code.cases
    ready := [``CalleeBodyReady.scalarIf, ``CalleeBodyReady.scalarSwitch,
      ``ShapedBodyReady.objectTagIf, ``ShapedBodyReady.objectTagSwitch]
    framed := [``LocatedRecursiveWith.scalarIf, ``LocatedEntryRelation.framedScalarSwitchRecursive]
    located := [``LocatedRecursiveWith.scalarIf,
      ``LocatedEntryRelation.scalarSwitchSimulation,
      ``LocatedEntryRelation.objectTagIfSimulation,
      ``LocatedEntryRelation.framedObjectTagIfRecursive,
      ``LocatedEntryRelation.framedObjectTagSwitchRecursive]
    fragments := [``Fragment.casesLine, ``ObjectFragment.tag, ``ObjectFragment.field]
    examples := [``Source.Choose.choose_clight, ``Source.Classify.classify_clight,
      ``Source.ColorCode.colorCode_clight, ``Source.Mixed.mixed_clight,
      ``Source.Pick.pick_clight, ``Source.IsSome.isSome_clight, ``Source.GetOr0.getOr0_clight]
    obligation := "`UInt16`/`UInt32` enum discriminants are open; the object-tag `if` and \
      `switch` (`ShapedBodyReady.objectTagIf`, `objectTagSwitch`; certify's shaped route takes \
      both since top 76ea6de2) read the heap-shape invariant \
      `HeapInvariant`, which the erased, small-natural, scalar-literal, constructor, `oproj`, \
      `UInt32` `unbox` and `box` lets preserve, and so do module and modeled extern call lets \
      when the closed calls are shaped (`ShapedBodyReady.erased`, `natural`, `scalarLiteral`, \
      `constructor`, `projection`, `unboxUInt32`, `box`, `call`, `externCall`), and so do the persistent \
      `inc` and `dec` (`ShapedBodyReady.persistentInc`, `persistentDec`); join points \
      and nonpersistent reference-counting instructions before an object `cases` are open." },
  { construct := ``Code.return
    ready := [``CalleeBodyReady.return, ``CountedRunReady.return]
    framed := [``LocatedRecursiveWith.returnLocal]
    located := [``LocatedRecursiveWith.returnLocal]
    fragments := [``Fragment.return, ``Fragment.straightLine, ``Fragment.casesLine,
      ``ObjectFragment.tag, ``ObjectFragment.field]
    examples := [``Source.Identity.identity_clight]
    obligation := "None for the step." },
  { construct := ``Code.unreach
    ready := [``CalleeBodyReady.unreachable]
    framed := [``LocatedRecursiveWith.unreachable]
    located := [``LocatedRecursiveWith.unreachable]
    obligation := "The step relates the source result `.unreachable` to the call of the \
      noreturn `lean_internal_panic_unreachable` and claims nothing after the call; that a root \
      never reaches it is open." },
  { construct := ``Code.oset
    located := [``Clight1FVarObjectSetExecution.steps]
    obligation := "Only the setters of a fresh constructor: updating a field of an existing \
      exclusive object (ownership of the replaced field) is open." },
  { construct := ``Code.uset
    ready := [``CalleeBodyReady.constructorSetters]
    framed := [``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive]
    located := [``LocatedEntryRelation.usizeSetInternalRecursive,
      ``LocatedEntryRelation.usizeSetRecursive,
      ``ScalarSetChain.writableRecursive]
    obligation := "The writable-layout premises are not derived; in callee bodies only the front \
      setter chain after a constructor is certified (`CalleeBodyReady.constructorSetters`)." },
  { construct := ``Code.sset
    ready := [``CalleeBodyReady.constructorSetters]
    framed := [``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive]
    located := [``LocatedEntryRelation.scalarSetInternalRecursive,
      ``LocatedEntryRelation.scalarSetRecursive,
      ``ScalarSetChain.writableRecursive]
    obligation := "The writable-layout and type premises are not derived; float setters are \
      external; in callee bodies only the front setter chain after a constructor is certified \
      (`CalleeBodyReady.constructorSetters`)." },
  { construct := ``Code.setTag
    obligation := "No step: the header update of an exclusive object is open." },
  { construct := ``Code.inc
    ready := [``CalleeBodyReady.persistentInc, ``ShapedBodyReady.persistentInc,
      ``CountedBodyReady.inc, ``CountedBodyReady.persistentInc, ``CountedRunReady.inc,
      ``CountedRunReady.persistentInc]
    framed := [``LocatedEntryRelation.persistentIncRecursive,
      ``LocatedEntryRelation.framedIncHeapRecursive]
    located := [``LocatedEntryRelation.countedIncRecursive,
      ``LocatedEntryRelation.exists_incrementStep]
    obligation := "Counted increments only in the run of reference-count instructions before a \
      certified body (`CountedBodyReady.inc`, at a headroom of the counts), whose counted \
      simulation (`CountedBodyReady.countedFramedLocatedRecursive`) takes `CountsReady` headroom \
      and the heap fact at the entry as premises. Certify takes a body whose nonpersistent \
      increments sit anywhere among the nodes of the body validator at counted \
      (`BodyModule.validateAt_sound`, `LeanCodegen/Simulation/Concrete/Body/Validate.lean:1574`, \
      the constructor `CalleeBodyReadyAt.inc`) and states \
      `EntryCountedRefines` at headroom 0 (`CalleeEntryReady.entryCountedRefines`, \
      `LeanCodegen/EndToEnd/Closing/Counted.lean:262`, \
      through `CalleeBodyReadyAt.countedClightCallRun_zero`, \
      `LeanCodegen/Simulation/Concrete/Body/CountedValidate.lean:277`): \
      level 1 under the entry premise `CountsReady 0`, reported with the \
      fragment `counted`, for primitive calls and the calls of header rows over the links of the \
      callee route (`Header.countedCallsRefine_links`). A `CountedBodyReady` body at the zero floor, a run of \
      increments that begins a body certified by `CalleeBodyReady`, is such a body \
      (`CountedBodyReady.calleeBodyReadyAt`, \
      `LeanCodegen/Simulation/Concrete/Body/CountedValidate.lean:204`). Its increments are the step \
      `framedIncRecursive_zero` (`LeanCodegen/Simulation/Concrete/Heap/Run.lean:341`, \
      through `CountedBodyReady.countedFramedLocatedRecursive_zero`, \
      `LeanCodegen/Simulation/Concrete/Body/CountedValidate.lean:67`), whose count premise is \
      `CountsReady 0`, for every count: on a count without room the word enters the drop band \
      (`RefCount.Encodes.isDropStopped_incRefN`), which encodes the source count \
      `RefCount.stuck` that the increment gives (`CountsReady.increment_zero`, \
      `LeanCodegen/Simulation/Concrete/Heap/Tracked.lean:69`). At a module call the entry premises come from the caller: \
      `lower_entryCountedCallRun_of_arguments` \
      (`LeanCodegen/Simulation/Concrete/Body/Counted.lean:517`) takes `CountsReady` at the call \
      and the argument floors (`ParametersAbove`), and `lower_countedCallRun` (`:577`) gives \
      `CountsReady` after the return (`CountedClightCallRun`) when the final heap holds only \
      constructors; `CountedClightCallRun.of_countedReturnRecursive` \
      (`LeanCodegen/Simulation/Concrete/Heap/Run.lean:1191`, from the counted top-level call \
      `CountedClightCallReturn.of_countedReturnRecursive`, `:1141`) gives it for a callee body \
      with a \
      `CountedReturnRecursive` simulation, with no condition on the kinds of the heap objects; \
      counted callees inside the module knot (`lower_refines`) are open, because \
      framed call lets carry no `CountsReady`. A counted run (`CountedRunReady.inc`) has \
      increments after projections and other reference-count instructions, before a return, \
      with the counted call run `lower_countedClightCallRun` on heaps of every object kind and \
      the caller's `HeapBoundary` after it (`lower_countedClightCallRun_heapBoundary`, through \
      `CountedRunReady.returnShaped`; tested on the generated callee of `firstExport`, \
      `mixed_call`, `tests/LeanCodegenTest/Heap/Run.lean:335`); increments after other instructions are open. \
      A step by any \
      `n ≤ LEAN_RC_INC_MAX` for every count and result relation: `exists_incrementStep`. At the \
      source, \
      `Source.EraseRC` treats `inc`, `dec` and `del` as ghost (level (2) of the erasure, \
      `Claim.PartialCorrect.ofEraseRC`, and the existential form, \
      `Claim.ReturnsCorrectly.ofEraseRC`), not composed with these steps." },
  { construct := ``Code.dec
    ready := [``CalleeBodyReady.persistentDec, ``ShapedBodyReady.persistentDec,
      ``CountedBodyReady.dec, ``CountedBodyReady.checkedDec, ``CountedBodyReady.persistentDec,
      ``CountedRunReady.dec, ``CountedRunReady.checkedDec, ``CountedRunReady.decCall,
      ``CountedRunReady.persistentDec]
    framed := [``LocatedEntryRelation.persistentDecRecursive,
      ``LocatedEntryRelation.framedDecHeapRecursive,
      ``LocatedEntryRelation.framedCheckedDecHeapRecursive]
    located := [``LocatedEntryRelation.countedDecRecursive,
      ``LocatedEntryRelation.countedCheckedDecRecursive,
      ``LocatedEntryRelation.decReleasePairRecursive,
      ``LocatedEntryRelation.countedDecCallRecursive]
    obligation := "Counted decrements only as single non-final `lean_dec_ref` and `lean_dec` of \
      a local above its floor, before a certified body (`CountedBodyReady.dec`, \
      `CountedBodyReady.checkedDec`), with the entry premises of `inc`, or in any order with \
      projections and increments before a return (`CountedRunReady.dec`, \
      `CountedRunReady.checkedDec`, and `CountedRunReady.decCall` as a call of the external \
      declarations). Outside callee bodies, \
      the release of a two-field `PairCell`; the release \
      cascade of other objects is open. The converse of the linked deletion loop \
      (`ColdRelease.linked`) takes `LinkReady` as a premise; `LinkReady` over the blocks of the \
      source objects is derived from the heap relation (`AllocationStateRelation.linkReady`, \
      `HeapBoundary.linkReady`, `HeapBoundary.coldRelease_linked`, Heap/Link.lean) when every \
      object is a constructor, `FieldsAllocated` holds and the encoding places the blocks below \
      2^48. At the source it is ghost, as `inc`. The source model of the claims that `certify` \
      generates runs `dec` by the concrete reference decrement: `Source.Model.prims` \
      (`LeanCodegen/Source/Model.lean:684`) sets `decrement` to `ReferenceDecrement` and \
      `delete` to `DeleteObject`, so in `Runtime.model (Source.Model.prims.withPartialApply \
      globals)`, the model of `EntryCountedRefines`, a persistent `dec` \
      (`Source.Model.exec_dec_persistent`) and a `dec` of a heap object whose count stays live \
      (`Source.Model.exec_dec_nonfinal`) have an `Exec` for every continuation that has one \
      (`tests/LeanCodegenTest/Codegen/CountedHeader.lean:76-118`), and so do a checked `dec` of a \
      tagged value and a `dec` that frees at a count of one; code without `dec` and `del` has \
      the runs it has at the empty relations (`Source.Model.exec_model_iff_of_releaseFree`). \
      A concrete body with a persistent `dec` and a `dec` of a shared object returns at that \
      model (`decBody_exec`, `tests/LeanCodegenTest/Codegen/CountedHeader.lean:185`), and every \
      `EntryCountedRefines` for it gives a Clight run from that source run. `certify` takes only \
      persistent `dec` nodes (`CalleeBodyReadyAt.persistentDec`, \
      `LeanCodegen/Simulation/Concrete/Body/Ready.lean:381`); no `certify` input reaches a \
      nonpersistent `dec` yet: the dispatcher has rules for `lean_dec` and `lean_dec_ref` \
      (`RefCountRuntimeLayer.Call.taggedDec`, `RefCountRuntimeLayer.Call.heapDec`), and \
      `LocatedEntryRelation.countedDecCallRecursive` (Heap/DecrementCall.lean) is a counted step \
      of a nonpersistent `dec x 1` through these external calls at every fact whose states are \
      `DecrementKept x` (a tagged value, an uncounted or stuck object, a count above one, or a \
      constructor at a final count whose fields the release keeps alive; \
      `DecrementKept.of_countsAbove`, `DecrementKept.of_pairCell`, \
      `tests/LeanCodegenTest/Codegen/CountedDecrement.lean`), but the body check rejects every \
      nonpersistent `dec` (`BodyModule.checkAt_rc_dec_nonpersistent`): its counted route runs at \
      `fun _ => True`, which is not `DecrementKept x` (a field that reaches count zero, the \
      `lean_del_core` cascade, has no counted step)." },
  { construct := ``Code.del
    obligation := "No step: freeing a reset token is open. At the source it is ghost, as `inc`." }]

/-- The reason of the exemptions from the ownership rule of the constructors in the window. -/
def ownershipOpen : String :=
  "Open: the ownership checker of the final impure LCNF (`Source.Ownership.check`, whose \
    rejections name a `Source.Ownership.Rule`) decides the rules, but no theorem states that its \
    acceptance of a body implies an ownership invariant for the whole body. \
    The invariant `Source.Ownership.Tracks` (`Holds`, the token accounting, with `Values`, \
    the meaning of the checker's records of kinds, field projections, known constructors with \
    their whole layout and scalar slots in the counted state) is preserved by one accepted step \
    of the plain rules (`Holds.check_objectProjection` to `Holds.check_box`, `Values.letScalar` \
    to `Values.box`, `Values.usizeProjection` to `Values.scalarSet` for `Values` at `uproj`, \
    `sproj`, `uset` and `sset`, `Tracks.check_constructor`) and holds at entry for the arguments of an unshared heap image \
    (`Tracks.initial`); calls, join points, reset and reuse are not covered. The reuse switch \
    accepts only the scalar stores and the tags that `ExpandResetReuse` emits, and takes the \
    constructor of every origin, also when the fast arm sets the tag, only from evidence it \
    checks. The lifts \
    `Source.Ownership.Invariant.Entry.lift` to `Entry.lift_fragmentFinal_closeCalls` relate a \
    logical and a counted run of the runtime model from the premise `Entry`, which the checker \
    does not supply; they are not memory safety: the two-arm correspondence \
    of the `isShared` switch is unproved, and so is the case of a reuse cell with a child."

/-- The exemptions of `construct` from each of `requirements`, all for the reason `reason`. -/
def exempt (construct : Name) (requirements : List Requirement) (reason : String) :
    List Exemption :=
  requirements.map fun requirement => { construct, requirement, reason }

/-- The exemptions from the inventory gate, with their reasons. -/
def exemptions : List Exemption :=
  exempt ``LetValue.fvar Requirement.all
      "Not covered yet: closure application." ++
    exempt ``LetValue.pap [.ownership]
      "Open: the ownership checker of the final impure LCNF rejects every partial application \
        (`Source.Ownership.Rule.partialApplication`)." ++
    exempt ``LetValue.reset Requirement.all
      "Removed by `expandResetReuse`, which Lean 4.35 runs before the emitter, so the recorded \
        output has none; readiness rejects it (`LetReady`)." ++
    exempt ``LetValue.reuse Requirement.all
      "Removed by `expandResetReuse`, as `reset`." ++
    exempt ``LetValue.uproj Requirement.all
      "Open: no step for the load of a `size_t` field." ++
    exempt ``LetValue.sproj Requirement.all
      "Open: no step for the load of a scalar field." ++
    exempt ``LetValue.isShared Requirement.all
      "Open: no step for `lean_is_exclusive`." ++
    exempt ``Code.oset Requirement.all
      "Open: only the setters of a fresh constructor have a step, outside the framed \
        certificate." ++
    exempt ``Code.setTag Requirement.all
      "Open: no step for the header update of an exclusive object." ++
    exempt ``Code.del Requirement.all
      "Open: no step for freeing a reset token." ++
    exempt ``Code.let [.validator]
      "A `let` has the validator node of its value (`BodyWitness.value`, `setters`, `call`, \
        `pap` or `read`): the requirement of the `LetValue` rows." ++
    exempt ``Code.jp [.validator]
      "Open: a certified body emits no join point (`CalleeBodyReady.emitJoinPoints_eq`, \
        `GeneratedCallee.joinPoints`)." ++
    exempt ``Code.jmp [.validator]
      "Open: a certified body emits no join point, as `jp`." ++
    ([``LetValue.lit, ``LetValue.erased, ``LetValue.ctor, ``LetValue.oproj, ``LetValue.fap,
        ``LetValue.box, ``LetValue.unbox, ``Code.let, ``Code.jp, ``Code.jmp, ``Code.cases,
        ``Code.return, ``Code.unreach, ``Code.uset, ``Code.sset, ``Code.inc,
        ``Code.dec].flatMap fun construct => exempt construct [.ownership] ownershipOpen)

/--
The text above the coverage tables, at `functions` `lean.h` functions and `rows` rows
registered by `@[header_row]`, which the `#eval` below counts in the header table.
-/
def preamble (functions rows : Nat) : String :=
  s!"# Coverage of impure LCNF

Generated from `tests/LeanCodegenTest/Coverage/Inventory.lean`; do not edit by hand. The rows list every constructor of Lean 4.35's impure LCNF syntax
(`Lean.Compiler.LCNF.LetValue` and `Code` at `.impure`), read from the environment, so a
constructor a new Lean release adds fails the check. Every cited declaration exists: the module
does not elaborate otherwise.

Columns: `CalleeBodyReady` lists the constructors of the body certificates that admit the
construct in a callee body (`CalleeBodyReadyWith`,
`LeanCodegen/Simulation/Concrete/Body/Ready.lean`, whose constructors `inc` and `pap` ask
`counted = true`, whose case `cells = []` is `CalleeBodyReadyAt` and whose case `counted = false`,
`pointers = []`, `cells = []` is `CalleeBodyReady`; `ShapedBodyReady`,
`Body/Shaped.lean`; `CountedBodyReady`, `Body/Counted.lean`);
*Framed step* is the framed recursive lemma it uses; *Other located steps* are general level (1)
results for the construct that are not yet part of `CalleeBodyReady`; *`certify_codegen`
fragment* lists the fragments of `lake exe certify` whose certified bodies may contain the
construct. Claim levels (counted separately): (1) operational refinement
of the impure LCNF by its Clight function on `Concrete.clightModel`; (2) partial correctness
against a specification; (3) total correctness against the Lean definition, which is level (2) for
the Lean definition and termination over a transition system (`Source.Claim`). At Clight, level (3)
holds for functions with a call-free body (`Source.Claim.totalCorrect_of_callFree`), with instances
for the nine `EndToEnd.Examples` functions `identity` to `mixed`, and for the Clight1 bodies of the
{functions} `lean.h` functions registered by `@[header_row]` ({rows} rows; `Tactic.Header.totalCorrect_of_computes`),
and, at Lean's `Float`, for the bodies of `lean_float_add`, `sub`, `mul`, `div`, `negate`, `beq`,
`decLt` and `decLe` (`Tactic.Header.LeanFloat`). `certify_codegen` and `lake exe certify` state it
as `f.codegen.total`, for every runtime interface, for
the certified scalar bodies whose Clight body is call-free and whose parameter and result types are
`Bool`, unsigned integer types, enumerations, `Char` (its code point) or structures with one such
field, with erased parameters passed as `lean_box(0)`
(`Source.Claim.totalCorrect_of_refines_denote`, `Tactic.Codegen.totalTheorem?`; enumeration results
since cert ea90922, through `Tactic.Codegen.enumValue_injective`: `nextShade` in
`tests/LeanCodegenTest/Codegen/Total.lean`), and, since 02d58e02, for such parameters and a `Nat`
result returned tagged, below `2 ^ 63` (`Source.Claim.totalCorrect_of_refines_denote_nat`), whose
Clight body may call the header's `lean_unsigned_to_nat` on its small branch, not the external
`lean_big_usize_to_nat`; on the callee route, for every runtime interface, with `Nat` parameters
passed tagged below `2 ^ 63` beside such parameters and a scalar or tagged `Nat` result, and, since
2c5a7a8a, for such parameters (or none) with the result `lean_box(0)` of a type with one value,
such as `Unit` (`Tactic.Codegen.calleeNatTotalTheorem?`, through
`EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates`, at the tagged
index `0` for a type with one value, from the refinement in the silent runtime interface, whose runs
make no external call: `unitConst` in `tests/LeanCodegenTest/Codegen/Nullary.lean`, `unitOfNat` in
`tests/LeanCodegenTest/Codegen/TotalSingle.lean`); across internal
calls it holds for a function of a set of internal functions closed under calls
(`Source.Claim.totalCorrect_of_externalCallsClosed` with no external function), with one
instance, a body that calls the header function `lean_uint32_add`, whose run
`Runtime.Header.Inline.computes_of_callsReturn` derives from
the theorem of its row (`Tactic.Header.totalCorrect_of_computes_callsClosed`,
`tests/LeanCodegenTest/Source/ClaimCalls.lean`). `certify` states it for a body with calls of
functions of the C file on the call route (`Tactic.Codegen.callsTotal`, each callee certified
first), for every runtime interface, and, since 515ab582, on the module route
(`Tactic.Codegen.moduleTotalTheorem?`, through `Source.Claim.totalCorrect_of_closedBody`), since
s33l3 in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` (at a result
read from the final memory for every `base` with `GeneratedRuntime.ExcludesOn base`), or else in
the runtime interface `EndToEnd.dispatcher` of the program only, not for every runtime interface, with
scalar parameters, and with scalar results or, read from the final memory, `Option` and product
results (`Tactic.Codegen.moduleObjectTotalTheorem?`, whose only external calls are
`lean_alloc_ctor` and `lean_ctor_set` of the generated runtime); it takes no other calls of
external functions and no parameter in memory. Across reference-count calls the level (3) of `keepOpt`
and `firstExport` (`tests/LeanCodegenTest/Source/ClaimExternal.lean`) reads the returned object in
the memory of the call, not in the final memory (`keepOpt_totalCorrect_callMemory`,
`firstExport_totalCorrect_callMemory`). The
per-example corollaries `Source.*_clight` are the existential form `ReturnsCorrectly` (some run
returns the value of the Lean definition), not general theorems.
"

/--
info: coverage: 14 LetValue, 13 Code constructors checked; inventory gate: 33 requirements met, 48 exempted
-/
#guard_msgs in
#eval show Elab.Command.CommandElabM Unit from do
  -- The header table that certify reads (`Tactic.Header.headerRows`, in the environment of this
  -- module, which imports `Tactic.Codegen.Certify`): its distinct C functions and its rows. A C
  -- function has two rows when it is the C function of two Lean constants (`lean_float_decLt` of
  -- `Float.decLt` and of the `Prop` `Float.lt`, which it decides).
  let rows ← LeanCodegen.Tactic.Header.headerRows
  run (preamble (rows.map (·.symbol)).toList.eraseDups.length rows.size)
    [(``LetValue, letValueRows), (``Code, codeRows)] ``CalleeBodyReadyWith exemptions

end LeanCodegenTest.Coverage
