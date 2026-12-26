/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Coverage
import CertiLean.Tactic.Certify.Certify
import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.Simulation.Concrete.Body.Counted
import CertiLean.Simulation.Concrete.Body.ObjTag
import CertiLean.Simulation.Concrete.Body.Scalar.Shaped
import CertiLean.Simulation.Concrete.Body.Shaped
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Simulation.Concrete.Call.Module
import CertiLean.Simulation.Concrete.Closure.LetRecursive
import CertiLean.Simulation.Concrete.Cases.ObjTag
import CertiLean.Simulation.Concrete.Data.Decrement
import CertiLean.Simulation.Concrete.Data.IsSharedLet
import CertiLean.Simulation.Concrete.Data.ProjLetFact
import CertiLean.Simulation.Concrete.Data.RefCount
import CertiLean.Simulation.Concrete.Data.Release
import CertiLean.Simulation.Concrete.Data.ScalarSet
import CertiLean.Simulation.Concrete.Data.ScalarSetInternal
import CertiLean.Simulation.Concrete.Heap.Boundary
import CertiLean.Simulation.Concrete.Heap.Call.Floor
import CertiLean.Simulation.Concrete.Heap.Decrement.Call
import CertiLean.Simulation.Concrete.Heap.Counted.Join
import CertiLean.Simulation.Concrete.Heap.Delete
import CertiLean.Simulation.Concrete.Heap.Module.Boundary
import CertiLean.Simulation.Concrete.Heap.ObjectSet
import CertiLean.Simulation.Concrete.Heap.Reset.Join
import CertiLean.Simulation.Concrete.Heap.ScalarSet
import CertiLean.Simulation.Concrete.Heap.SetTag
import CertiLean.Simulation.Concrete.Heap.Unbox
import CertiLean.Simulation.Concrete.Jump.Bodies
import CertiLean.Simulation.Concrete.Jump.Framed
import CertiLean.Simulation.Concrete.Jump.Recursive
import CertiLean.EndToEnd.Concrete.Let.BigNatStep
import CertiLean.EndToEnd.Concrete.Let.LiteralRooted
import CertiLean.Simulation.Concrete.SelfTail.Let
import CertiLean.Simulation.Concrete.SelfTail.BufferedLet
import CertiLean.Simulation.Let.ClosureApplication
import CertiLean.Runtime.Concrete.ClosureApply
import CertiLeanExamples.Source.Answer
import CertiLeanExamples.Source.Choose
import CertiLeanExamples.Source.Classify
import CertiLeanExamples.Source.ColorCode
import CertiLeanExamples.Source.GetOr0
import CertiLeanExamples.Source.Identity
import CertiLeanExamples.Source.IsSome
import CertiLeanExamples.Source.Mixed
import CertiLean.Source.Ownership.CasesFitLayout
import CertiLean.Source.Ownership.Enter
import CertiLean.Source.Ownership.EnterJoin
import CertiLean.Source.Ownership.JoinTyped
import CertiLean.Source.Ownership.JumpOwned
import CertiLean.Simulation.Ownership.ResetDelete
import CertiLean.Simulation.Ownership.ResetDeleteLift
import CertiLean.Source.Ownership.ResetReuse
import CertiLean.Simulation.Ownership.ResetReuseTyped
import CertiLeanExamples.Source.Pick

/-!
# The coverage inventory of impure LCNF

The rows below state, for each of the constructors of Lean 4.35's impure LCNF syntax that the
environment lists (`Coverage.impureConstructors`: 14 of `LetValue`, 13 of `Code`), the general
results that cover it, the proof scope they cover and the open obligation. Every cited
declaration is a `` ``name `` literal, so this module does not elaborate once one is renamed or
deleted, and `Coverage.run` fails when Lean adds, removes or reorders an impure constructor.

The inventory gate (`Coverage.gate`) requires of every row a validator node (a `BodyReadyWith`
constructor in `ready`), a framed step and an ownership rule, except the requirements that
`exemptions` lists with their reasons. The gate fails when a row meets an exempted requirement,
so an exemption goes as soon as its requirement is met; the `#guard_msgs` below pins the number of
exemptions. A requirement is met when the cited names exist, not by what they state
(`Coverage.Row.meets`).
-/

namespace CertiLeanTest.Coverage

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Tactic.Coverage
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

/-- The `certilean` fragments whose bodies are chains of literal and erased `let`s. -/
def literalFragments : List Name :=
  [``Fragment.straightLine, ``Fragment.casesLine, ``ObjectFragment.tag, ``ObjectFragment.field]

/-- What the ownership checker's acceptance gives for the constructors in the window and what is
open, the ownership part of the obligation of the `LetValue.fap` row. -/
def ownershipOpen : String :=
  "Open: the ownership checker of the final impure LCNF (`Source.Ownership.check`, whose \
    rejections name a `Source.Ownership.Rule`) decides the rules, but no theorem states that its \
    acceptance of a body implies an ownership invariant for the whole body, except for a \
    chain of `dec` before a `return` or `unreachable` and a tree of `oproj` lets, `let x := ◾` \
    at a type that is not a reference, `let x := c args`, `uproj` and `sproj` lets, `uset`, \
    `sset`, `inc` that is not persistent and `cases` whose leaves are such chains, also with \
    `let x := lit` of a scalar literal, `let x := unbox y`, `let x := box y` and \
    `let x := pap f args` (the `LetValue.pap`, \
    `Code.dec`, `LetValue.oproj`, `LetValue.lit`, `LetValue.erased`, `LetValue.unbox`, \
    `LetValue.box`, `LetValue.ctor`, `LetValue.uproj`, \
    `LetValue.sproj`, `Code.let`, `Code.cases`, `Code.return`, `Code.unreach`, `Code.inc`, \
    `Code.uset` and `Code.sset` rows), and a jump in check mode from `Tracks` to a join point \
    whose body is such a tree, also at the leaves of such a tree (the `Code.jp` and `Code.jmp` \
    rows); of the `LetValue.fap` row \
    the lift takes only a call that both primitive sets evaluate to the same value without a \
    change of state (`ConcreteCall`, `FinalTree.call`): a constant, a borrowed `Array` access \
    (at a reference type with a result that is persistent or descends from the array, \
    `DerivedCall`) or a call at a type that is not a reference, and a call that allocates a new \
    object without \
    children (`AllocatingCall`, `FinalTree.allocatingCall`) or gives a tagged value at a reference \
    type (`FinalTree.taggedCall`), and a call that returns an object of the heap with one more \
    reference and changes nothing else (`SharingCall`, `FinalTree.sharingCall`), and a call \
    whose callee meets the ownership contract `OwningCall` at the borrow flags of the checker \
    and returns, at a reference type, an object, a tagged value (a boxed scalar) only at \
    `tobj`, and at a type that is not a reference a value that is not a heap reference, in a \
    tree without jumps or, when the lift keeps the returned token, before the jumps of a tree \
    with jumps and in the bodies of its join points (`FinalTree.owningCall`: the callee changes \
    counts, \
    frees objects and allocates new objects above the old heap (`State.Grows`), so it may \
    decrement or free what it owns and build a new object from it, `OwningCall.allocate`), not \
    a call that writes fields of existing objects. The contract `OwningCall` of every closed \
    call of a program, with every condition on the results of the calls (as the one of \
    `FinalTree.owningCall`), follows from the bodies of its declarations \
    (`OwningCall.closedTree`, through `OwningStep.ofTree`, at the arguments that meet a \
    precondition) when the primitive calls there meet both \
    and every body run, under every call relation whose calls meet both, is a run under some \
    calls (the same ones, or those that the body makes) under which the body is such a tree \
    without jumps whose field sets store only into objects that it allocated and that the \
    checker accepts from its parameters and whose runs meet the condition; for a program that the \
    checker accepts (`Ownership.check`, \
    `OwningCall.closedChecked`) its acceptance gives the checker's walk over every body \
    (`check_body`), and for one whose bodies a decidable shape check accepts (`finalShape`: \
    projections, constructors, owning calls, calls with a class of functions outside the \
    program (`CallClass`: persistent results, borrowed `Array` accesses, new objects, shared \
    objects, results that are not heap references), scalar `let`s, boxes, partial \
    applications, `inc`, field sets of objects that the body allocated, `cases`, leaves of \
    `dec`s, `OwningCall.closedShaped`, whose precondition need hold only at the calls that the \
    bodies make of the functions with borrow flags and no class) the check gives the trees, \
    when the values of its `let`s meet their premises (`LetPremise`) and the calls with a \
    class theirs (`CallPremise`; the source model's comparisons, externs with a header row and \
    number \
    conversions meet theirs, `ModelClass.premise`, so that under the source model \
    `OwningCall.closedModel` needs no premise on the primitive calls of a program whose witness \
    imports only functions with a class), and the typing facts of their \
    `let`s (`FinalTree.ofShape`, `finalShape_typed`), so that every body run need only fit its \
    `cases`, get no heap reference at a parameter that is not a reference and meet the \
    condition; at arguments that fit the parameters' types (`OwningCall.closedTyped`) it need \
    not show the parameter fact, only that its calls of the program's functions are at such \
    arguments, and a body that applies none of them need not show its calls \
    (`OwningCall.closedLeaf`); a body that a decidable check accepts \
    (`checkedCalls`: each call of a declaration at variables whose types have the parameters' \
    kinds, the variables typed by the kinds of their `let` values, of the results of the \
    functions with borrow flags and of the primitives, `Primitives.FitsKinds`, and each jump at \
    variables of the kinds of the parameters of its join point, the code of each join point \
    checked from its parameters and the typed variables in scope at it) need show neither, \
    nor the condition that every result fits the kind of its function \
    (`bodies_fields`, `KindResults`), only that it fits its `cases` (which holds for a body \
    whose `cases` have only default alternatives or none, `CasesFit.ofEveryAlt`, and for every \
    body that `layoutChecked` accepts at arguments with their layouts, \
    `OwningCall.closedFieldsLayouts`, at the source model \
    `OwningCall.closedFieldsLayoutsModel`), from the caller \
    states in \
    which every object field of the heap is an object (`FieldsObjects`); a closure application \
    and a field read (`oproj`) are typed at `tobj`, so the kind of the result of a closed call \
    holds only from a state of `FieldsObjects` (`closedCall_typed`: `FieldsObjects` before the \
    call gives `FieldsObjects` after it and the result kind), not at every heap. Trees of \
    other bodies are \
    premises, not derived from the checker's acceptance; a callee may return a tagged value \
    at `tobj` \
    (the tree's variables \
    that take tokens hold objects, tagged ones only where the checker's record is not definite), \
    and a callee outside the program (an extern, a function of another module) needs the \
    contract as a premise. \
    The invariant `Source.Ownership.Tracks` (`Holds`, the token accounting, with `Values`, \
    the meaning of the checker's records of kinds, field projections, known constructors with \
    their whole layout and scalar slots in the counted state) is preserved by one accepted step \
    of the plain rules (`Holds.check_objectProjection` to `Holds.check_box`, `Values.letScalar` \
    to `Values.box`, `Values.usizeProjection` to `Values.scalarSet` for `Values` at `uproj`, \
    `sproj`, `uset` and `sset`, `Tracks.check_constructor`) and holds at entry for the arguments of an unshared heap image \
    (`Tracks.initial`) and at the entry state of a join point after an accepted jump \
    (`Tracks.jump_entry`), and by one accepted call whose callee meets the ownership contract \
    `OwningCall`, also a callee that frees or decrements its owned arguments or allocates \
    (`Tracks.check_owningCall`, in a tree `FinalTree.owningCall`, where the lift keeps \
    `Backed`, every alive borrowed variable descending from an owned one or a frame value, in \
    place of the presence of every local); reset and reuse \
    are not covered. The reuse switch \
    accepts only the scalar stores and the tags that `ExpandResetReuse` emits, and takes the \
    constructor of every origin, also when the fast arm sets the tag, only from evidence it \
    checks. The lifts \
    `Source.Ownership.Invariant.Entry.lift` to `Entry.lift_fragmentFinal_closeCalls` relate a \
    logical and a counted run of the runtime model from the premise `Entry`, which the checker \
    does not supply; they are not memory safety: the two-arm correspondence \
    of the `isShared` switch is proved at the entry of the `resetjp` only (the `LetValue.isShared` \
    row), and the case of a reuse cell with a child is open."

/-- The rows of `LetValue`. -/
def letValueRows : List Row := [
  { construct := ``LetValue.lit
    ready := [``BodyReadyWith.natural, ``BodyReadyWith.scalarLiteral]
    framed := [``LocatedRecursiveWith.naturalLet, ``LocatedRecursiveWith.scalarLet]
    located := [``LocatedRecursiveWith.naturalLet,
      ``LocatedRecursiveWith.scalarLet,
      ``CstrNaturalLetEdge.ofDecimalLocatedEntry,
      ``WordNaturalLetEdge.ofLocatedEntry,
      ``LocatedRecursiveWith.wordNaturalLet,
      ``LocatedRecursiveWith.decimalNaturalLet,
      ``LocatedRecursiveWith.decimalNaturalLetOfFinal,
      ``LocatedRecursiveWith.natLiteralLetOfWordBoundary,
      ``StringLetEdge.ofLocatedEntry,
      ``LocatedRecursiveWith.stringLet,
      ``LocatedRecursiveWith.allocatingLiteralLetOfWordBoundary,
      ``LocatedRecursiveWith.allocatingLiteralLetRootedOfWordBoundary,
      ``LocatedEntryRelation.closureScalarLiteralLetRecursive]
    fragments := literalFragments
    examples := [``Source.Answer.answer_clight]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.scalarLiteral_of_evaluation]
    obligation := "String literals have a recursive step over the literal layer \
      (`LocatedRecursiveWith.stringLet`, allocation by `lean_mk_string_unchecked`) at the entry \
      premise `FrameReady`; the call target comes from the header's external literal certificate \
      (`LiteralHeaderClight.ExternalBoundaryCertificate`), and the string \
      global and its address follow from the function's string table lying in the final one. \
      A checked word boundary and its allocator, required only in the word interval, extend this to every natural and string literal \
      (`LocatedRecursiveWith.allocatingLiteralLetOfWordBoundary`); at a root frame whose reserved blocks \
      cover the initial program memory (`Global.ProgramRooted`) and over any runtime that \
      includes the decimal and string layers (and the word allocator when needed), the same step needs no entry premise \
      (`LocatedRecursiveWith.allocatingLiteralLetRootedOfWordBoundary`). \
      Natural literals from `UInt64.size` on have a recursive step over the \
      `lean_cstr_to_nat` layer (`LocatedRecursiveWith.decimalNaturalLet`) at the entry premise \
      `FrameReady` (the initialized program globals beneath the locals); the call target comes \
      from the header's `lean_cstr_to_nat` certificate. The string globals of the function and \
      their addresses follow from the function's string table lying in the final one \
      (`LocatedRecursiveWith.decimalNaturalLetOfFinal`): every identifier of the final table is the \
      name of its literal (`ToClight.lowerTranslationUnit_stringNames`) and the initial memory \
      comes from `FrameReady`; the containment is a premise. Every natural literal has one step \
      at `FrameReady` with that boundary (`LocatedRecursiveWith.natLiteralLetOfWordBoundary`); below \
      `UInt32.size` it is `naturalLetFramed`, below `UInt64.size` it is `wordNaturalLet`, and \
      otherwise it is the decimal step. The string and decimal steps use the external literal \
      certificate of the closing header (`Closing.Input.headerCertificates`); this does not supply \
      the word allocator. The two `EmptyByte` instances retain their all-literal statements, but \
      its function has no automatic variable for a literal let and neither exhibits a located \
      execution. These steps have no `CalleeBodyReady` constructor or fragment. \
      The closure route takes a scalar literal \
      before a closure application or right after one at the inline-closure header \
      (`ClosureBodyReadyOn.scalarLiteral`, \
      `LocatedEntryRelation.closureScalarLiteralLetRecursive`). \
      The ownership checker's acceptance of \
      `let x := lit` at a type that is not a reference gives the counted whole-run lift only for \
      a literal that both primitive sets evaluate without a state change to a value that is not \
      a heap reference (`ScalarLiteral`; every literal but a string or a natural from \
      `smallNatBound` on under the concrete `LiteralEvaluation`, \
      `scalarLiteral_of_evaluation`), inside a tree of the lets, stores, `inc` and `cases` of \
      `FinalTree` whose leaves are `dec` chains before a `return` or `unreachable`, from a state \
      without flag kinds (`Holds.lift_finalTree`, `FinalTree.letScalar`)." },
  { construct := ``LetValue.erased
    ready := [``BodyReadyWith.erased]
    framed := [``LocatedEntryRelation.framedErasedLetRecursive]
    located := [``LocatedRecursiveWith.boxedScalarLet]
    fragments := literalFragments
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "The object type of the destination and the literal runtime are premises of \
      the constructor, not derived from the checked program. The ownership checker's acceptance \
      of `let x := ◾` at a type that is not a reference gives the counted whole-run lift only \
      inside a tree of the lets, stores, `inc` and `cases` of `FinalTree` whose leaves are `dec` \
      chains before a `return` or `unreachable`, from a state without flag kinds \
      (`Holds.lift_finalTree`, `FinalTree.letScalar`)." },
  { construct := ``LetValue.fvar
    ready := [``BodyReadyWith.apply]
    framed := [``LocatedRecursiveWith.applyLet]
    located := [``ClosureApplicationLetExecution.steps,
      ``ClosureBlockRelation.exists_applyExclusiveCall]
    obligation := "Closure application, of a variable to 1 to `closureMaxArgs` arguments, at any \
      position of a counted body (`BodyReadyWith.apply` asks `applies = true`), for every call \
      relation whose calls are runs of the functions that the closures point to: an application \
      that saturates its closure (`MatchedApplyClosure`). Under- and over-application and \
      `lean_apply_m` are open, and the ownership checker has no rule." },
  { construct := ``LetValue.ctor
    ready := [``BodyReadyWith.constructor, ``BodyReadyWith.constructorSetters,
      ``BodyReadyWith.scalarConstructor]
    framed := [``LocatedEntryRelation.referenceConstructorLetFramedRecursive,
      ``LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive,
      ``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive,
      ``LocatedRecursiveWith.boxedScalarLet]
    located := [``LocatedEntryRelation.referenceConstructorLetRecursive]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "A constructor with no runtime field has a framed step at every index below \
      `2 ^ 31`, whose C code is `lean_box(index)` (`BodyReadyWith.scalarConstructor`, \
      `LocatedRecursiveWith.boxedScalarLet`); it has no step on the straight-line and data routes. \
      Layout, allocation and setter premises are not derived from the checked program; in \
      callee bodies a constructor let is followed by no setters or by its front setter chain \
      (`BodyReadyWith.constructorSetters`); no fragment. The ownership checker's acceptance \
      of `let x := c args` gives the counted whole-run lift only inside a tree of `oproj` lets, \
      such lets, `inc` and `cases` whose leaves are `dec` chains before a `return` or \
      `unreachable`, from a state without flag kinds, for a constructor without fields \
      (`FinalTree.scalarConstructor`) or with fields at a reference type whose variable \
      arguments hold objects with tokens (`FinalTree.constructor`), not the reuse \
      constructor." },
  { construct := ``LetValue.oproj
    ready := [``BodyReadyWith.projection, ``CountedRunReady.projection]
    framed := [``LocatedRecursiveWith.projectionLet]
    located := [``LocatedRecursiveWith.projectionLet,
      ``LocatedEntryRelation.projectionLetFactRecursive]
    fragments := [``ObjectFragment.field]
    examples := [``Source.GetOr0.getOr0_clight]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "Field validity is a premise, not derived from a heap invariant; the step is \
      stated at the projection identifiers of the generated-main inline header. The ownership \
      checker's acceptance of an `oproj` let gives the counted whole-run lift only inside a tree \
      of `oproj` lets and `cases` whose leaves are `dec` chains before a `return` or \
      `unreachable`, from a state without flag kinds (`Holds.lift_finalTree`, `FinalTree`)." },
  { construct := ``LetValue.uproj
    ready := [``ScalarShapedReadyWith.usizeProjection]
    framed := [``LocatedRecursiveWith.usizeProjectionLet]
    located := [``LocatedEntryRelation.usizeProjectionLetSimulation]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "The step takes the entry premise `ScalarHeapReady` (the scalar heap relation of \
      the caller memory), so its certificate is `ScalarShapedReady`, whose claim \
      `ScalarShapedCallRefines` keeps that premise, of call-free bodies, of bodies that call \
      ready callees of their module and of bodies that call header functions through their links \
      (`scalarShapedCallRefines_of_validateScalarShaped_linked`); certify takes the route \
      (`Tactic.Certify.Shaped`). \
      The ownership checker's acceptance of `let x := uproj[i] y` at a type that is not a \
      reference gives the counted whole-run lift only inside a tree of `oproj`, `uproj`, \
      `sproj`, `let x := ◾` and constructor lets, `uset`, `sset`, `inc` and `cases` whose \
      leaves are `dec` chains before a `return` or `unreachable`, from a state without flag kinds \
      (`Holds.lift_finalTree`, `FinalTree.usizeProjection`)." },
  { construct := ``LetValue.sproj
    ready := [``ScalarShapedReadyWith.scalarProjection]
    framed := [``LocatedRecursiveWith.scalarProjectionLet]
    located := [``LocatedEntryRelation.scalarProjectionLetSimulation]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "The step takes the entry premise `ScalarHeapReady` (the scalar heap relation of \
      the caller memory) and a little-endian target, so its certificate is `ScalarShapedReady`, \
      whose claim `ScalarShapedCallRefines` keeps that premise, of call-free bodies, of bodies \
      that call ready callees of their module and of bodies that call header functions through \
      their links, and a `cases` on a byte local lowered to an `if` or a `switch` keeps it too \
      (`ScalarShapedReadyWith.scalarIf`, `scalarSwitch`); certify takes the route \
      (`Tactic.Certify.Shaped`). \
      The ownership checker's acceptance of \
      `let x := sproj[i, o] y` at a type that is not a reference gives the counted whole-run \
      lift only inside a tree of the lets, stores, `inc` and `cases` of `FinalTree` whose leaves \
      are `dec` chains before a `return` or `unreachable`, from a state without flag kinds, when \
      both primitive sets have the same byte order \
      (`Holds.lift_finalTree`, `FinalTree.scalarProjection`)." },
  { construct := ``LetValue.fap
    ready := [``BodyReadyWith.call, ``BodyReadyWith.externCall,
      ``ShapedBodyReadyWith.call, ``ShapedBodyReadyWith.externCall, ``CountedCallRunReady.call]
    framed := [``LocatedRecursiveWith.callLet, ``LocatedRecursiveWith.externCallLet]
    located := [``LocatedRecursiveWith.callLet,
      ``LocatedEntryRelation.countedCalleeLetRecursive,
      ``LocatedEntryRelation.countedCalleeLetRecursive_countsAtLeast,
      ``CountedModule.countedCallRuns, ``CountedModule.heapBoundary_of_closedCall,
      ``LocatedRecursiveWith.externCallLet,
      ``LocatedRecursiveWith.selfTailLet, ``LocatedRecursiveWith.selfTailBufferedLet,
      ``callsRefine_closeCalls, ``bodiesRefine_of_moduleCallees, ``Header.callsRefine_prim]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.Tracks.check_owningCall,
      ``Source.Ownership.Invariant.OwningCall.closedTree,
      ``Source.Ownership.Invariant.OwningCall.closedChecked,
      ``Source.Ownership.Invariant.OwningCall.closedShaped]
    obligation := s!"Erased arguments in `CalleeBodyReady`, functions of other modules, externs \
      outside `Source.primNames` (the `Nat` externs and the {Source.rowNames.length} externs of the \
      header rows, `UInt8.decEq` among them, `Source.rowOf?`), and self tail \
      calls in `CalleeBodyReady` are open; the calls of the header-table externs run on Clight \
      (`Header.callsRefine_prim`), and the line route (since hdr 99f43f46) and the module route \
      (since hdr 5759656d) link them into the generated program (`Header.HeaderLink`, \
      `LineCalleeReady.callRefines_linked`, `moduleCallRefines_linked`), by compiler IR → C refinement only; the \
      counted call `let` of a counted callee (`CountedCallRunReady.call`, \
      `countedCalleeLetRecursive`, `CertiLean/Simulation/Concrete/Heap/Call/Let.lean:1032`) runs \
      in the closed-call semantics \
      of the module; the closed calls of a counted module, whose declarations may call each \
      other, are counted call runs that keep the caller's `HeapBoundary` \
      (`CountedModule.countedCallRuns`, `CountedModule.heapBoundary_of_closedCall`); the call \
      route of `certify` states total correctness, without `f.certified.refines`, for a generated body \
      whose calls are of functions of the C file that it certifies first \
      (`Tactic.Certify.certifyCalls`, `CertiLean/Tactic/Certify/Call/Route.lean:782`); no \
      `certilean` fragment. " ++ ownershipOpen },
  { construct := ``LetValue.pap
    ready := [``BodyReadyWith.pap]
    framed := [``LocatedEntryRelation.countedPapLetRecursive]
    located := [``LocatedEntryRelation.papLetRecursive]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.Tracks.check_partialApplication]
    obligation := "Only in counted bodies: the constructor `BodyReadyWith.pap` asks \
      `counted = true`, and the validator's `pap` node gives it (`BodyProfile.checkPap_sound`, \
      `CertiLean/Simulation/Concrete/Body/Validate.lean:1258`) for a `let` at an object type \
      whose arguments are variables or erased (EmitC stores `lean_box(0)` for an erased one, with \
      the header of `lean_box` in the profile), of a function whose emitted C function checks \
      (`papSourceCheck`), with more parameters than arguments and fewer than `2 ^ 16`, at the \
      arity that the profile's partial applications give it (on the counted route of `certify`, \
      the arities of the definitions of the C file and of the functions of other modules that it \
      declares, `Counted.papReason?`, `Counted.tablePapTargets`). Its step is the counted \
      `countedPapLetRecursive` \
      (`CertiLean/Simulation/Concrete/Heap/Counted/Pap.lean:305`), which writes the fresh \
      closure's count `1`, in the counted simulation of a certified body \
      (`CalleeBodyReadyWith.countedReturnRecursive`, \
      `CertiLean/Simulation/Concrete/Heap/Counted/Steps.lean:1066`), which gives \
      `EntryCountedRefines` at headroom 0 (`CalleeEntryReady.entryCountedRefines`, \
      `CertiLean/EndToEnd/Closing/Counted.lean:262`): compiler IR → C refinement under the entry premise \
      `CountsReady 0`; the generated callee of a body that creates partial applications has the \
      partial-application readiness of its Clight model \
      (`Closing.Input.partialApplicationsReadyAt`). On the compiler's body of `addTo`, whose \
      closure captures an object parameter, `addTo_checkPap` evaluates `checkPap` in the kernel, \
      `addTo_bodyReady` applies `checkPap_sound` to it, and `addTo_clightRun` \
      (`tests/CertiLeanTest/Certify/CountedPap.lean:206`) runs the Clight function of `addTo` \
      on every heap argument from the source run `addTo_sourceRun` (`:184`); `lengthAdder` \
      partially applies `addLength._boxed` to an erased argument; `addBoxed` partially applies \
      `Nat.add._boxed`, a function of another module that the C file declares, at the arity of \
      its entry in the function table (`addBoxed_arity`). Open: partial applications outside \
      counted bodies, or of a function that is not in the function table of the C file; the \
      closure invariant of the uncounted step `papLetRecursive` is not preserved through \
      continuations and calls. The ownership checker accepts a partial application only at a \
      reference type and consumes each argument, whose reference `lean_closure_set` moves into \
      the closure; one accepted step keeps `Source.Ownership.Tracks` \
      (`Tracks.check_partialApplication`), and the acceptance gives the counted whole-run lift \
      when both primitive sets apply partially by `closurePartialApply` (`ConcretePap`), inside \
      a tree of the lets, stores, `inc` and `cases` of `FinalTree` whose leaves are `dec` chains \
      before a `return` or `unreachable`, from a state without flag kinds, for arguments among \
      the variables that hold objects (`Holds.lift_finalTree`, `FinalTree.partialApplication`)." },
  { construct := ``LetValue.reset
    rejectedBy := [``LetReady]
    obligation := "Rejected by readiness (`LetReady`): `expandResetReuse` removes it before the \
      emitter in Lean 4.35; a phase-invariant check of the recorded program is open." },
  { construct := ``LetValue.reuse
    rejectedBy := [``LetReady]
    obligation := "Rejected by readiness (`LetReady`), as `reset`." },
  { construct := ``LetValue.box
    ready := [``BodyReadyWith.box, ``ShapedBodyReadyWith.box]
    framed := [``LocatedEntryRelation.boxLetFramedRecursive]
    located := [``LocatedEntryRelation.boxLetRecursive]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.Rel.box]
    obligation := "The boxing steps of the primitive set are a contract (`BoxingRefinement`), \
      on a little-endian target; no fragment. The callee route of `certify` takes the box of a \
      parameter or an earlier local of a scalar type that Lean boxes \
      (`Closing.ProjectedLineReady.box`, with `Closing.Input.boxesCheck`), so a body may box a \
      scalar before its partial applications. The ownership checker's acceptance of \
      `let x := box y` at a reference type gives the counted whole-run lift, at every boxed \
      type (a tagged value, or a new cell with count one in both states), only when both \
      primitive sets box by the concrete `BoxEvaluation` (`ConcreteBox`, `Rel.box`), inside a \
      tree of the lets, stores, `inc` and `cases` of `FinalTree` whose leaves are `dec` chains \
      before a `return` or `unreachable`, from a state without flag kinds \
      (`Holds.lift_finalTree`, `FinalTree.box`); the box does not join the variables whose \
      `dec` the leaves take." },
  { construct := ``LetValue.unbox
    ready := [``BodyReadyWith.unboxUInt32, ``BodyReadyWith.unboxNarrow,
      ``ShapedBodyReadyWith.unboxUInt32, ``ShapedBodyReadyWith.unboxNarrow,
      ``CountedCallRunReady.unbox, ``CountedCallRunReady.unboxNarrow,
      ``CoveredRunReady.unbox, ``CoveredRunReady.unboxNarrow]
    framed := [``LocatedRecursiveWith.unboxLet]
    located := [``LocatedRecursiveWith.unboxLet,
      ``LocatedEntryRelation.countedUnboxLetRecursive,
      ``LocatedEntryRelation.unboxLetSimulation,
      ``LocatedEntryRelation.closureUnboxLetRecursive]
    fragments := [``ObjectFragment.field]
    examples := [``Source.GetOr0.getOr0_clight]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.Rel.unbox]
    obligation := "The body validator unboxes at every `ScalarUnbox` type: `UInt32` \
      (`BodyReadyWith.unboxUInt32`) and `UInt8` or `UInt16` (`NarrowUnbox`, \
      `BodyReadyWith.unboxNarrow`), counted or not (`countedUnboxLetRecursive`), and so \
      do the shaped validator (`ShapedBodyReadyWith.unboxUInt32`, `unboxNarrow`) and the covered \
      check (`checkCoveredBody`, `CoveredRunReady.unbox`, `unboxNarrow`). The closure route \
      takes such an unbox at the inline-closure header (`ClosureBodyReadyOn.unbox`, \
      `LocatedEntryRelation.closureUnboxLetRecursive`); unboxing to `UInt64`, `USize`, `Float` \
      and `Float32` is open. The counted step runs in counted call runs at `UInt8`, `UInt16` \
      and `UInt32` (`CountedCallRunReady.unbox`, `unboxNarrow`; `EndToEnd.FieldOf` as a counted \
      module, `fieldOf_countedModule`, `tests/CertiLeanTest/Heap/FieldOf.lean:221`). \
      The ownership checker's acceptance of `let x := unbox y` at a type that is not a reference \
      gives the counted whole-run lift, at every unboxed type, only when both primitive sets \
      unbox by the concrete `UnboxEvaluation` (`ConcreteUnbox`, `Rel.unbox`), inside a tree of \
      the lets, stores, `inc` and `cases` of `FinalTree` whose leaves are `dec` chains before a \
      `return` or `unreachable`, from a state without flag kinds (`Holds.lift_finalTree`, \
      `FinalTree.letScalar`, `ScalarValue.unbox`)." },
  { construct := ``LetValue.isShared
    ready := [``BodyReadyWith.isShared]
    framed := [``LocatedEntryRelation.countedIsSharedLetRecursive]
    ownership := [``Exec.resetSwitch_lockstep_of_holds, ``Exec.resetSwitch_mixed_of_check,
      ``Source.Ownership.Invariant.Holds.resetSlow_site_of_check,
      ``Exec.resetSwitch_mixed_entry, ``Exec.resetSwitch_lockstep_entry,
      ``Exec.resetSwitch_mixed_reuse, ``Exec.resetSwitch_mixed_reuse_logical,
      ``Exec.resetSwitch_mixed_delete,
      ``Exec.resetSwitch_lockstep_delete, ``Exec.resetSwitch_lockstep_reuse,
      ``Exec.resetSwitch_lockstep_target, ``Exec.resetSwitch_slow_steps,
      ``Exec.resetSwitch_shared_lift_logical, ``Exec.resetSwitch_fast_steps,
      ``Exec.resetSwitch_mixed_delete_lift_logical, ``Exec.resetSwitch_mixed_reuse_lift_logical,
      ``Exec.resetSwitch_shared_reuse_lift_logical, ``Exec.resetSwitch_shared_delete_lift_of_body,
      ``Exec.resetSwitch_delete_lift_of_body, ``LogicalBodyLifts.of_finalTree,
      ``Exec.resetSwitch_shared_reuse_lift_of_body, ``Exec.resetSwitch_mixed_reuse_lift_of_body,
      ``Exec.resetSwitch_shared_lift_of_body, ``LogicalBodyLifts.reuseJoin_slow,
      ``LogicalBodyLifts.letScalar]
    obligation := "Only in counted bodies, at a header that has the Clight1 bodies of \
      `lean_is_st` and `lean_is_exclusive` (`ExclusiveBoundaryCertificate`, given by \
      `DataSetterRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build`): the validator's \
      `isShared` node needs the profile field `exclusive` (`BodyProfile.checkIsShared_sound`), \
      which the profiles of certify do not fill yet, though their header \
      (`InlineRuntimeHeaderClight.build`) has the bodies \
      (`InlineRuntimeHeaderClight.exclusiveBoundaryCertificate_of_build`). The ownership \
      checker takes `isShared` only in the switch `let c := isShared x; cases c` that \
      `resetSwitchOf?` reads after a `resetjp` (`Rule.isSharedShape`). Its acceptance of the \
      switch (`resetSwitch`), from a checker state that `Holds` relates to the logical and the \
      counted state, relates the two runs at the entry of the `resetjp`: both take the slow arm \
      when the counted object is shared, and the states are `Rel`-related \
      (`Exec.resetSwitch_lockstep_of_holds`, at every count that is not exclusive, with reuse \
      cells that the tokens own); at count 1 the counted run takes the fast arm and the logical \
      run the slow one, and the states are related outside the names of the switch \
      (`RelOutside`, `Exec.resetSwitch_mixed_of_check`); `Holds` holds at the jump of the slow \
      arm for the variables in the domain of the join point \
      (`Holds.resetSlow_site_of_check`). In check mode the checker's acceptance of the \
      `resetjp` gives, at count 1, `Values` for its entry state at the two states that bind \
      `t f` (`Exec.resetSwitch_mixed_entry`, from `Tracks`; the binding of `t` takes no record \
      of `◾`, that of `f` the record of `c`); at every count that is not exclusive, where both \
      runs take the slow arm, it gives `Tracks` (`Holds` with no reuse cells and `Values`) for \
      that entry state (`Exec.resetSwitch_lockstep_entry`, `Tracks.resetEntry`). At count 1, \
      when the body of the `resetjp` is the reuse switch on `f` (of a constructor with no scalar \
      field), the counted run takes its fast arm and the logical run its slow arm, and at the \
      entry of the target join point the states are related outside the names of both switches, \
      with the reused cell renamed to the allocation (`Exec.resetSwitch_mixed_reuse`); with no \
      counted run as a premise, when the counted state has present children and the variable \
      arguments of the allocation hold objects in the logical state, the same holds and every \
      counted run of the body of the target from its entry is a counted run of the code after \
      the `resetjp` (`Exec.resetSwitch_mixed_reuse_logical`); at every \
      count that is not exclusive both runs take the slow arm of the reuse switch as well (of a \
      constructor with fields and no scalar stores), allocate it at the same address, and \
      `Tracks` holds after the allocation, where the checker accepts the jump to the target \
      (`Exec.resetSwitch_lockstep_reuse`); when the target is the join point declared in the \
      body of the `resetjp`, both runs bind its parameter to the allocation, the checker accepts \
      its body from its entry state in the witness, and `Tracks` holds for that entry state \
      (`Exec.resetSwitch_lockstep_target`); when the body is `del t; next`, the counted run \
      frees the cell, the logical deletion is ghost, and the checker accepts `next` with `t` \
      owned at states where `Values` and `RelOutside` hold (`Exec.resetSwitch_mixed_delete`); \
      at every count that is not exclusive both runs bind `t` to `◾`, both deletions keep the \
      states, and `Tracks` holds again with `t` owned (`Exec.resetSwitch_lockstep_delete`). \
      At every count that is not exclusive, when the counted state has present children \
      and the body of the target join point of the reuse switch is a \
      `FinalTree` without jumps and without `isShared`, the logical run of the code after the \
      `resetjp` lifts to a counted run of it, with no counted run as a premise \
      (`Exec.resetSwitch_shared_lift_logical`); the lift assumes `Backed` and present children \
      at the entry of the target, which follow from `Backed` and present children before the \
      `resetjp`. At every count that is not exclusive, for every body of the `resetjp` whose \
      logical runs lift from its entry state (`LogicalBodyLifts`), the logical run of the code \
      after the `resetjp` lifts to one counted run of the whole `jp`, with no counted run as a \
      premise (`Exec.resetSwitch_shared_lift_of_body`). With no premise at the entry of the \
      target, the lift of the reuse switch also follows from the \
      same facts at the logical state after the writes of the switch as at count 1 (backers, \
      variables that read objects, typed variables and object fields where the cases of the \
      body fit) and arguments of the allocation that read objects \
      (`Exec.resetSwitch_shared_reuse_lift_logical`), a corollary of the same lift for every \
      body of the target whose logical runs lift from its entry states (`LogicalBodyLifts`, \
      `Exec.resetSwitch_shared_reuse_lift_of_body`), which is the lift of the whole `jp` at the \
      body `jp r := …; cases f`: at every logical state where the flag reads `1`, the slow arm \
      of the reuse switch and its jump lift when the body of the target lifts \
      (`LogicalBodyLifts.reuseJoin_slow`). A body that starts with `let x := v` of a scalar `v` \
      lifts when the rest lifts with `x` bound, for every rest \
      (`LogicalBodyLifts.letScalar`). When the body of the `resetjp` is \
      `del t; body` and the logical runs of `body` lift from its entry state with `t` owned \
      (`LogicalBodyLifts`: every `FinalTree`, also one with jumps to join points that lift with \
      owned results, `LogicalBodyLifts.of_finalTree`), at every count that is not exclusive the \
      logical run lifts to one counted run of the whole `jp`, with no counted run as a premise \
      (`Exec.resetSwitch_shared_delete_lift_of_body`); with the count-1 lift below, when `body` \
      reads no name of the switch, this gives the lift of that `resetjp` at every count \
      (`Exec.resetSwitch_delete_lift_of_body`). The variables that the slow \
      arm increments, borrowed projections of `x`, read \
      present values there (`Tracks.resetMasked_present`; one such variable in \
      `maskCode_slow_steps`, `tests/CertiLeanTest/Ownership/ResetMasked.lean`). At count 1, \
      from `Holds` and present counted children, the counted \
      decrements of the fields that the fast arm releases exist, and every counted run of the \
      body of the `resetjp` from the jump with `t` bound to the cell is a counted run of the \
      switch, with no counted run as a premise (`Exec.resetSwitch_fast_steps`). At count 1 \
      `Tracks` holds for the entry state with the cell as a reuse cell and a frame value, at \
      the counted heap after those decrements with the logical locals of the slow arm \
      (`Tracks.resetEntry_fast`; `maskCode_fast_entry`). At count 1 the logical run of the code \
      after the `resetjp` lifts to a result that agrees with one counted run of the whole \
      `jp` outside the names of the switch, with no counted run as a premise, for two bodies \
      of the `resetjp`: `del t; body` with `body` a `FinalTree` without jumps that reads no \
      name of the switch (`Exec.resetSwitch_mixed_delete_lift_logical`); and the reuse switch \
      on `f` (of a constructor with no scalar field) whose target `r` is declared in the body \
      and has one parameter and a `FinalTree` body without jumps that reads only that \
      parameter, entry variables of `r` alive in its entry state and locals unbound before the \
      switch, where the logical result is renamed by the reuse renaming and the names of both \
      switches are excluded, from facts at the logical state after the writes of the switch: \
      the backers of the entry state of `r`, and typed variables and object fields at which \
      the cases of the body of `r` fit (`Exec.resetSwitch_mixed_reuse_lift_logical`; for every \
      body of `r` whose logical runs lift from its moved entry states: \
      `Exec.resetSwitch_mixed_reuse_lift_of_body`). `Holds` \
      at the counted entry state itself, where `t` holds the cell and `f` reads `0`, and a \
      whole-run lift through other bodies of the `resetjp` are open." }]

/-- The rows of `Code`. -/
def codeRows : List Row := [
  { construct := ``Code.let
    framed := [``CalleeBodyReady.framedLocatedRecursive, ``ModuleCallee.ofReady]
    fragments := [``Fragment.straightLine, ``Fragment.casesLine, ``ObjectFragment.tag,
      ``ObjectFragment.field]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "Covered as its value is (the `LetValue` table). The ownership checker's \
      acceptance of a `let` gives the counted whole-run lift only for the values of the \
      `LetValue` rows whose ownership requirement is met (`oproj`, `let x := ◾` and scalar \
      literals at a type that is not a reference, `ctor`, `uproj`, `sproj`), inside a tree of such \
      lets, `uset`, `sset`, `inc` and `cases` whose leaves are `dec` chains before a `return` or \
      `unreachable`, from a state without flag kinds (`Holds.lift_finalTree`, \
      `FinalTree.objectProjection`, `FinalTree.letScalar`, `FinalTree.constructor`, \
      `FinalTree.scalarConstructor`, `FinalTree.usizeProjection`, \
      `FinalTree.scalarProjection`)." },
  { construct := ``Code.jp
    framed := [``LocatedRecursiveWith.joinPoint,
      ``FramedLocatedRecursiveUnder.joinPoint_of_body,
      ``CountedLocatedRecursiveWith.joinPoint]
    located := [``LocatedEntryRelation.joinPointRecursive]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree,
      ``Source.Ownership.Invariant.Tracks.lift_joinPoint,
      ``Source.Ownership.Invariant.JoinsLift.joinPoint,
      ``Source.Ownership.Invariant.JoinsLift.lift_joinPoint,
      ``Source.Ownership.Invariant.Tracks.lift_joinPointOwned,
      ``Source.Ownership.Invariant.JoinsLift.lift_joinPointTree,
      ``Source.Ownership.Invariant.ReadyLifts.joinPoint,
      ``Source.Ownership.Invariant.OwningStep.ofReadyLifts,
      ``Source.Ownership.Invariant.OwningCall.closedReady,
      ``Source.Ownership.Invariant.ReadyLifts.ofJoinShape,
      ``Source.Ownership.Invariant.OwningCall.closedJoinShaped,
      ``Source.Ownership.Invariant.OwningCall.closedJoinTyped,
      ``Source.Ownership.Invariant.OwningCall.closedJoinFields,
      ``Source.Ownership.Invariant.OwningCall.closedJoinChecked,
      ``Source.Ownership.Invariant.OwningCall.closedJoinLayouts,
      ``Source.Ownership.Invariant.OwningCall.closedJoinCallLayouts]
    obligation := "No `CalleeBodyReady` constructor (`CalleeBodyReady.emitJoinPoints_eq`: a \
      certified body emits no join point); the join environment and its invariant are premises. \
      The framed step at every Clight tail and lexical root (`FramedLocatedRecursiveOn`, \
      `CertiLean/Simulation/Concrete/Call/Framed.lean:122`) gives the framed body of `joinLit` \
      (`framedBodyCertificate`, `tests/CertiLeanTest/Body/ShapedJoin.lean:295`), with the jump \
      environment of every certified function with a non-boxed entry and non-void parameters, \
      wherever its body declares its joins (`JumpStructuralEnvironment.ofCertified`, \
      `CertiLean/Simulation/Concrete/Jump/Nested.lean:568`); the join bodies are not a \
      circular premise: under \
      every source join environment that extends a syntactic one they grow by one fresh \
      declaration proved at the smaller environment (`FramedJoinBodies.insert`, \
      `CertiLean/Simulation/Concrete/Jump/Bodies.lean:286`), which gives the body of `joinLit` \
      (`underRecursive`, `tests/CertiLeanTest/Body/JoinBodies.lean:221`); `certify` does not \
      use it (`GeneratedCallee.joinPoints`). The ownership checker's acceptance of `jp k params := \
      body; cont` gives the counted whole-run lift when `cont` does not jump to `k` and is no \
      `isShared` switch, inside a `FinalTree` (`FinalTree.joinPoint`), and, in check mode from \
      `Tracks` with the entry state of the witness, when `cont` is `jmp k args` and `body` is a \
      `FinalTree` (`Tracks.lift_joinPoint`); for every join context whose join points lift \
      (`JoinsLift`) the acceptance extends it to the context of `cont` (`JoinsLift.joinPoint`), \
      and `jp k params := body; jmp target args` lifts for `target` = `k` or any older join point \
      (`JoinsLift.lift_joinPoint`); in check mode from `Tracks` and `Backed`, `jp k params := \
      body; jmp k args` with a `FinalTree` body without jumps also lifts with the returned token \
      (`LiftedOwned true`, `Tracks.lift_joinPointOwned`), and its counted run grows the start \
      state (`GrowsTo`) when the body's field sets store into fresh variables \
      (`FieldSetsFresh []`); and `jp k params := body; next` lifts \
      for every continuation `next` that is a `FinalTree` with jumps (to `k` or to older join \
      points) when the jumps are ready (`JumpsReady`, which `JumpsReady.joinPoint` carries into \
      the extended context; `JoinsLift.lift_joinPointTree`), and so does a sequence of join \
      points in front of such a tree, one join point at a time (`ReadyLifts.joinPoint` after \
      `FinalTree.readyLifts`), also with the returned token (`ReadyLifts true`) when each join \
      body has typed `let`s, backed borrowed entry records (`entryBackers`) and fits its `cases` \
      after the binding, and then the tree may also make owning calls before its jumps and \
      each join body may make them too (`FinalTree.owningCall`, at the checker's signatures); \
      that lift grows the start state (`ReadyLifts` with `grows = true`) when \
      the field sets of the tree and of the join bodies store into fresh variables, and a callee \
      whose body lifts so meets the call contract `OwningStep` (`OwningStep.ofReadyLifts`), so \
      every call of a program that the checker accepts meets `OwningCall` when every body lifts \
      so from its entry state (`OwningCall.closedReady`); a decidable check of the join points \
      and the tree (`joinShape`) gives that lift for every code that it accepts \
      (`ReadyLifts.ofJoinShape`), so the calls of a program whose bodies it accepts meet \
      `OwningCall` when their runs meet its jump premises (`OwningCall.closedJoinShaped`; with \
      typed arguments, `OwningCall.closedJoinTyped`; with the calls and the run of each body \
      from the decidable check `checkedCalls`, `OwningCall.closedJoinFields`; with the jump \
      facts and the `cases` of each body from `checkedCalls` and `everyAlt`, \
      `OwningCall.closedJoinChecked`; with the `cases` from the layouts of the types of their \
      scrutinees (`layoutChecked`, `CasesFit.ofLayouts`) when the bound parameters hold values \
      of those layouts, `OwningCall.closedJoinLayouts`; with those layouts from the arguments \
      of the calls in the caller state (`CallLayouts`) and calls whose arguments pass the types \
      of the callee's parameters (`CallsLayoutTyped`), `OwningCall.closedJoinCallLayouts`). \
      The counted step `CountedLocatedRecursiveWith.joinPoint` (Heap/CountedJoin.lean) extends a \
      counted simulation of `cont` under the join environment with the declaration to the \
      declaration, at the same headroom and fact; no checker uses it yet." },
  { construct := ``Code.jmp
    framed := [``JumpStructuralEnvironment.framedJumpRecursiveOnAt,
      ``FramedLocatedRecursiveUnder.jump,
      ``JumpStructuralEnvironment.countedJumpRecursive]
    located := [``JumpStructuralEnvironment.jumpRecursive]
    ownership := [``Source.Ownership.Invariant.Tracks.lift_jump,
      ``Source.Ownership.Invariant.JoinsLift.lift_jump,
      ``Source.Ownership.Invariant.Tracks.lift_finalTree,
      ``Source.Ownership.Invariant.JumpsReady.lift_jump,
      ``Source.Ownership.Invariant.Tracks.lift_jumpOwned,
      ``Source.Ownership.Invariant.JumpsReady.lift_jumpOwned,
      ``Source.Ownership.Invariant.Backed.jump_entry]
    obligation := "No `CalleeBodyReady` constructor; the jump environment, the argument setup \
      and the continuation simulation are premises, also of the framed step at every Clight \
      tail and lexical root (`framedJumpRecursiveOnAt`, \
      `CertiLean/Simulation/Concrete/Jump/Framed.lean:145`). The \
      structural jump environment is built from the nested join origins \
      (`JumpStructuralEnvironment.ofNestedJoinOrigins`, \
      `CertiLean/Simulation/Concrete/Jump/Nested.lean:533`), which the function section \
      certificate gives wherever the body declares its joins \
      (`EmittedFunctionNestedJoinOrigins.ofCertified`, `:226`; \
      `JumpStructuralEnvironment.ofCertified`, `:568`) when the entry is not boxed and no \
      parameter is `void`; boxed entries and `void` parameters are open. The ownership \
      checker's acceptance of `jmp k args` in check mode from `Tracks` \
      without reuse cells gives the counted whole-run lift when the join environment maps `k` to \
      the join point the checker records, its body lifts from the entry state (`BodyLifts`, \
      which a `FinalTree` that the checker accepts there gives, `FinalTree.bodyLifts`), and the \
      join parameters are fresh (`Tracks.lift_jump`; the entry state carries `Tracks` by \
      `Tracks.jump_entry`), and for every join context whose join points lift (`JoinsLift`, which \
      gives the join point's static premises and its body's lift, `JoinsLift.lift_jump`). A jump \
      at a leaf of a `FinalTree` with jumps (`FinalTree.jump`) lifts with the tree from `Tracks` \
      (`Tracks.lift_finalTree`) when the checker's join context lifts and the logical run gives \
      each jump objects at the join point's object variables and no heap value at a scalar \
      parameter (`JumpsReady`, kept along the tree; the step `JumpsReady.lift_jump`); a tree \
      with jumps has no join point of its own; a sequence of join points followed by such a \
      tree lifts, with jumps to any of them (`JoinsLift.lift_joinPointTree`, \
      `ReadyLifts.joinPoint`). From `Tracks` and `Backed` the entry state of the join point is \
      `Backed` (`Backed.jump_entry`), and the jump lifts with the returned token when the join \
      body lifts so (`BodyLiftsOwned`, which a `FinalTree` without jumps gives, \
      `Tracks.lift_jumpOwned`), and grows its start state when the body does (the binding \
      writes only locals, `State.grows_bindParams`); with `JoinLiftsOwned` for every join \
      point of the context \
      (`JumpsReady true`), so does the jump at a leaf of a tree with jumps \
      (`JumpsReady.lift_jumpOwned`). \
      The counted step `JumpStructuralEnvironment.countedJumpRecursive` \
      (Heap/CountedJoin.lean) carries `CountsReady` into the join body (binding keeps the heap, \
      the parameter assignments keep the blocks of the heap objects) and gives the fact of the \
      body from every binding of the values of the arguments; no checker uses it yet." },
  { construct := ``Code.cases
    ready := [``BodyReadyWith.scalarIf, ``BodyReadyWith.scalarSwitch,
      ``ShapedBodyReadyWith.objectTagIf, ``ShapedBodyReadyWith.objectTagSwitch,
      ``ScalarShapedReadyWith.scalarIf, ``ScalarShapedReadyWith.scalarSwitch]
    framed := [``LocatedRecursiveWith.scalarIf, ``LocatedEntryRelation.framedScalarSwitchRecursive,
      ``LocatedRecursiveWith.scalarIfRecursive, ``LocatedRecursiveWith.byteSwitchRecursive]
    located := [``LocatedRecursiveWith.scalarIf,
      ``LocatedEntryRelation.scalarSwitchSimulation,
      ``LocatedEntryRelation.objectTagIfSimulation,
      ``LocatedEntryRelation.framedObjectTagIfRecursive,
      ``LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive]
    fragments := [``Fragment.casesLine, ``ObjectFragment.tag, ``ObjectFragment.field]
    examples := [``Source.Choose.choose_clight, ``Source.Classify.classify_clight,
      ``Source.ColorCode.colorCode_clight, ``Source.Mixed.mixed_clight,
      ``Source.Pick.pick_clight, ``Source.IsSome.isSome_clight, ``Source.GetOr0.getOr0_clight]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "`UInt16`/`UInt32` enum discriminants are open; the object-tag `if` and \
      `switch` (`ShapedBodyReadyWith.objectTagIf`, `objectTagSwitch`; certify's shaped route takes \
      both since top 76ea6de2) read the heap-shape invariant \
      `HeapInvariant`, which the erased, small-natural, scalar-literal, constructor, `oproj`, \
      `unbox` lets at `UInt8`, `UInt16` and `UInt32` and `box` lets preserve, and so do module \
      and modeled extern call lets when the closed calls are shaped (`ShapedBodyReadyWith.erased`, \
      `natural`, `scalarLiteral`, `constructor`, `projection`, `unboxUInt32`, `unboxNarrow`, \
      `box`, `call`, `externCall`), and so do the persistent \
      `inc` and `dec` (`ShapedBodyReadyWith.persistentInc`, `persistentDec`); join points \
      and nonpersistent reference-counting instructions before an object `cases` are open. The \
      ownership checker's acceptance of a `cases` gives the counted whole-run lift only when \
      every alternative is a tree of `oproj` lets and `cases` whose leaves are `dec` chains \
      before a `return` or `unreachable`, from a state without flag kinds, so not at a reuse \
      switch (`Holds.lift_finalTree`, `FinalTree.cases`)." },
  { construct := ``Code.return
    ready := [``BodyReadyWith.return, ``CountedRunReady.return]
    framed := [``LocatedRecursiveWith.returnLocal]
    located := [``LocatedRecursiveWith.returnLocal]
    fragments := [``Fragment.return, ``Fragment.straightLine, ``Fragment.casesLine,
      ``ObjectFragment.tag, ``ObjectFragment.field]
    examples := [``Source.Identity.identity_clight]
    ownership := [``Source.Ownership.Invariant.Holds.lift_final,
      ``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "None for the step. The ownership checker's acceptance of a `return` after a \
      chain of `dec`, alone or at the leaves of a tree of `oproj` lets and `cases`, gives the \
      counted whole-run lift (`Holds.lift_final`, `Holds.lift_finalTree`); a `return` after \
      other constructs has none." },
  { construct := ``Code.unreach
    ready := [``BodyReadyWith.unreachable]
    framed := [``LocatedRecursiveWith.unreachable]
    located := [``LocatedRecursiveWith.unreachable]
    ownership := [``Source.Ownership.Invariant.Holds.lift_final,
      ``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "The step relates the source result `.unreachable` to the call of the \
      noreturn `lean_internal_panic_unreachable` and claims nothing after the call; that a root \
      never reaches it is open. The ownership checker's acceptance of an `unreachable` after a \
      chain of `dec`, alone or at the leaves of a tree of `oproj` lets and `cases`, gives the \
      counted whole-run lift (`Holds.lift_final`, `Holds.lift_finalTree`)." },
  { construct := ``Code.oset
    ownership := [``Exec.reuseSwitch_related, ``Exec.resetSwitch_mixed_reuse,
      ``Exec.resetSwitch_mixed_reuse_logical, ``Exec.resetSwitch_lockstep_reuse,
      ``Exec.resetSwitch_lockstep_target, ``Exec.resetSwitch_mixed_reuse_lift_logical,
      ``Exec.resetSwitch_mixed_reuse_lift_of_body, ``Exec.resetSwitch_shared_reuse_lift_of_body]
    ready := [``BodyReadyWith.objectSet]
    framed := [``LocatedEntryRelation.countedObjectSetRecursive,
      ``LocatedEntryRelation.countedErasedObjectSetRecursive]
    located := [``Clight1FVarObjectSetExecution.steps]
    obligation := "Only in counted bodies: `BodyReadyWith.objectSet` (at \
      `counted = true`) certifies `oset x[i] := y; next` for a local or erased `y`, and the \
      counted simulation of a certified body (`CalleeBodyReadyWith.countedReturnRecursive`) takes \
      its counted located step, the call `lean_ctor_set(x, i, y)` \
      (`ConstructorRuntimeLayer.Call.setter`), at every fact that its transport premise carries \
      to `next`: the field store keeps the constructor relation, the counts and the frame \
      (Heap/ObjectSet.lean); an erased `y` is the internal call `lean_box(0)` first, which keeps \
      every existing block. The setters of a fresh constructor have their own steps. The \
      validator's `objectSet` node needs the profile fields `constructorLayer` and \
      `setterHeader` (`BodyProfile.checkObjectSet_sound`), which the profiles of certify fill \
      (`BodyProfile.header`); no fragment; the ownership checker takes `oset` only in the fast arm \
      of a reuse switch (`Rule.osetShared`); its acceptance of a reuse switch whose constructor has no scalar field relates the logical \
      and counted states at the entry of the target join point, with the reused cell renamed to \
      the allocation of the slow arm (`Exec.reuseSwitch_related`), also from the `isShared` \
      switch before the `resetjp` at count 1 (`Exec.resetSwitch_mixed_reuse`, and with no \
      counted run as a premise `Exec.resetSwitch_mixed_reuse_logical`); at every count \
      that is not exclusive both runs take the slow arm, which allocates, and `Tracks` holds \
      after the allocation (`Exec.resetSwitch_lockstep_reuse`) and at the entry of the target \
      join point declared in the `resetjp` (`Exec.resetSwitch_lockstep_target`); at count 1, \
      when that target has one parameter and a `FinalTree` body without jumps that reads only \
      live locals, the logical run of the code after the `resetjp` lifts to a result that \
      agrees with one counted run of the whole `jp` outside the names of both switches \
      (`Exec.resetSwitch_mixed_reuse_lift_logical`, the `LetValue.isShared` row). For every \
      body of the target whose logical runs lift from its entry states (`LogicalBodyLifts`), \
      the same lift holds at count 1 (`Exec.resetSwitch_mixed_reuse_lift_of_body`), and at \
      every count that is not exclusive the logical run lifts to one counted run of the whole \
      `jp` (`Exec.resetSwitch_shared_reuse_lift_of_body`). Switches with scalar fields are not \
      lifted." },
  { construct := ``Code.uset
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    ready := [``BodyReadyWith.constructorSetters]
    framed := [``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive]
    located := [``LocatedEntryRelation.usizeSetInternalRecursive,
      ``LocatedEntryRelation.usizeSetRecursive,
      ``ScalarSetChain.writableRecursive]
    obligation := "The writable-layout premises are not derived; in callee bodies only the front \
      setter chain after a constructor is certified (`BodyReadyWith.constructorSetters`). \
      The ownership checker's acceptance of `uset x[i] := y` gives the counted whole-run lift only \
      inside a tree of `oproj`, `uproj`, `sproj`, `let x := ◾` and constructor lets, `uset`, \
      `sset`, `inc` and `cases` whose leaves are `dec` chains before a `return` or \
      `unreachable`, from a state without flag kinds \
      (`Holds.lift_finalTree`, `FinalTree.usizeSet`)." },
  { construct := ``Code.sset
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    ready := [``BodyReadyWith.constructorSetters]
    framed := [``LocatedEntryRelation.referenceConstructorLetStripFramedRecursive]
    located := [``LocatedEntryRelation.scalarSetInternalRecursive,
      ``LocatedEntryRelation.scalarSetRecursive,
      ``ScalarSetChain.writableRecursive]
    obligation := "The writable-layout and type premises are not derived; float setters are \
      external; in callee bodies only the front setter chain after a constructor is certified \
      (`BodyReadyWith.constructorSetters`). The ownership checker's acceptance of \
      `sset x[i, o] := y` gives the counted whole-run lift only inside a tree of the lets, \
      stores, `inc` and `cases` of `FinalTree` whose leaves are `dec` chains before a `return` \
      or `unreachable`, from a state without flag kinds, when both primitive sets have the same \
      byte order (`Holds.lift_finalTree`, `FinalTree.scalarSet`)." },
  { construct := ``Code.setTag
    ownership := [``Exec.reuseSwitch_related, ``Exec.resetSwitch_mixed_reuse,
      ``Exec.resetSwitch_mixed_reuse_logical, ``Exec.resetSwitch_lockstep_reuse,
      ``Exec.resetSwitch_lockstep_target, ``Exec.resetSwitch_mixed_reuse_lift_logical,
      ``Exec.resetSwitch_mixed_reuse_lift_of_body, ``Exec.resetSwitch_shared_reuse_lift_of_body]
    ready := [``BodyReadyWith.setTag]
    framed := [``LocatedEntryRelation.countedSetTagRecursive]
    obligation := "Only in counted bodies: `BodyReadyWith.setTag` (at `counted = true`) \
      certifies `setTag x c; next`, and the counted simulation of a certified body \
      (`CalleeBodyReadyWith.countedReturnRecursive`) takes its counted located step, the call \
      `lean_ctor_set_tag(x, c)` (`ScalarSetRuntimeLayer.Call.setTag`), at every fact that its \
      transport premise carries to `next`: the header store keeps the constructor relation, the \
      counts and the frame (Heap/SetTag.lean). The validator's `setTag` node needs the profile \
      fields `setterLayer` and `setTagHeader` (`BodyProfile.checkSetTag_sound`), which the \
      profiles of certify fill (`BodyProfile.header`); no fragment; the ownership checker takes \
      `setTag` only in the fast arm of a reuse switch (`Rule.setTagShared`); its acceptance of a reuse switch whose constructor has no scalar field relates the logical \
      and counted states at the entry of the target join point, with the reused cell renamed to \
      the allocation of the slow arm (`Exec.reuseSwitch_related`), also from the `isShared` \
      switch before the `resetjp` at count 1 (`Exec.resetSwitch_mixed_reuse`, and with no \
      counted run as a premise `Exec.resetSwitch_mixed_reuse_logical`); at every count \
      that is not exclusive both runs take the slow arm, which allocates, and `Tracks` holds \
      after the allocation (`Exec.resetSwitch_lockstep_reuse`) and at the entry of the target \
      join point declared in the `resetjp` (`Exec.resetSwitch_lockstep_target`); at count 1, \
      when that target has one parameter and a `FinalTree` body without jumps that reads only \
      live locals, the logical run of the code after the `resetjp` lifts to a result that \
      agrees with one counted run of the whole `jp` outside the names of both switches \
      (`Exec.resetSwitch_mixed_reuse_lift_logical`, the `LetValue.isShared` row). For every \
      body of the target whose logical runs lift from its entry states (`LogicalBodyLifts`), \
      the same lift holds at count 1 (`Exec.resetSwitch_mixed_reuse_lift_of_body`), and at \
      every count that is not exclusive the logical run lifts to one counted run of the whole \
      `jp` (`Exec.resetSwitch_shared_reuse_lift_of_body`). Switches with scalar fields are not \
      lifted." },
  { construct := ``Code.inc
    ready := [``BodyReadyWith.persistentInc, ``ShapedBodyReadyWith.persistentInc,
      ``CountedBodyReady.inc, ``CountedBodyReady.persistentInc, ``CountedRunReady.inc,
      ``CountedRunReady.persistentInc]
    framed := [``LocatedEntryRelation.persistentIncRecursive,
      ``LocatedEntryRelation.framedIncHeapRecursive]
    located := [``LocatedEntryRelation.countedIncRecursive,
      ``LocatedEntryRelation.exists_incrementStep]
    ownership := [``Source.Ownership.Invariant.Holds.lift_finalTree]
    obligation := "Counted increments only in the run of reference-count instructions before a \
      certified body (`CountedBodyReady.inc`, at a headroom of the counts), whose counted \
      simulation (`CountedBodyReady.countedFramedLocatedRecursive`) takes `CountsReady` headroom \
      and the heap fact at the entry as premises. Certify takes a body whose nonpersistent \
      increments sit anywhere among the nodes of the body validator at counted \
      (`BodyModule.validateAt_sound`, `CertiLean/Simulation/Concrete/Body/Validate.lean:1574`, \
      the constructor `BodyReadyWith.inc`) and states \
      `EntryCountedRefines` at headroom 0 (`CalleeEntryReady.entryCountedRefines`, \
      `CertiLean/EndToEnd/Closing/Counted.lean:262`, \
      through `CalleeBodyReadyAt.countedClightCallRun_zero`, \
      `CertiLean/Simulation/Concrete/Body/Counted/Validate.lean:292`): \
      compiler IR → C refinement under the entry premise `CountsReady 0`, reported with the \
      fragment `counted`, for primitive calls and the calls of header rows over the links of the \
      callee route (`Header.countedCallsRefine_links`). A `CountedBodyReady` body at the zero floor, a run of \
      increments that begins a body certified by `CalleeBodyReady`, is such a body \
      (`CountedBodyReady.calleeBodyReadyAt`, \
      `CertiLean/Simulation/Concrete/Body/Counted/Validate.lean:206`). Its increments are the step \
      `framedIncRecursive_zero` (`CertiLean/Simulation/Concrete/Heap/Run.lean:341`, \
      through `CountedBodyReady.countedFramedLocatedRecursive_zero`, \
      `CertiLean/Simulation/Concrete/Body/Counted/Validate.lean:66`), whose count premise is \
      `CountsReady 0`, for every count: on a count without room the word enters the drop band \
      (`RefCount.Encodes.isDropStopped_incRefN`), which encodes the source count \
      `RefCount.stuck` that the increment gives (`CountsReady.increment_zero`, \
      `CertiLean/Simulation/Concrete/Heap/Tracked.lean:69`). At a module call the entry premises come from the caller: \
      `lower_entryCountedCallRun_of_arguments` \
      (`CertiLean/Simulation/Concrete/Body/Counted.lean:517`) takes `CountsReady` at the call \
      and the argument floors (`ParametersAbove`), and `lower_countedCallRun` (`:577`) gives \
      `CountsReady` after the return (`CountedClightCallRun`) when the final heap holds only \
      constructors; `CountedClightCallRun.of_countedReturnRecursive` \
      (`CertiLean/Simulation/Concrete/Heap/Run.lean:1191`, from the counted top-level call \
      `CountedClightCallReturn.of_countedReturnRecursive`, `:1141`) gives it for a callee body \
      with a \
      `CountedReturnRecursive` simulation, with no condition on the kinds of the heap objects; \
      counted callees inside the module knot (`lower_refines`) are open, because \
      framed call lets carry no `CountsReady`. A counted run (`CountedRunReady.inc`) has \
      increments after projections and other reference-count instructions, before a return, \
      with the counted call run `lower_countedClightCallRun` on heaps of every object kind and \
      the caller's `HeapBoundary` after it (`lower_countedClightCallRun_heapBoundary`, through \
      `CountedRunReady.returnShaped`; tested on the generated callee of `firstExport`, \
      `mixed_call`, `tests/CertiLeanTest/Heap/Run.lean:335`); increments after other instructions are open. \
      A step by any \
      `n ≤ LEAN_RC_INC_MAX` for every count and result relation: `exists_incrementStep`. At the \
      source, \
      `Source.EraseRC` treats `inc`, `dec` and `del` as ghost (partial correctness of the erasure, \
      `Claim.PartialCorrect.ofEraseRC`, and the existential form, \
      `Claim.ReturnsCorrectly.ofEraseRC`), not composed with these steps. The ownership \
      checker's acceptance of an `inc` that is not persistent, of a variable whose kind takes a \
      token and whose value is an object, gives the counted whole-run lift only inside a tree of \
      `oproj` lets, `let x := ◾` at a type that is not a reference, such `inc`s and `cases` whose \
      leaves are `dec` chains before a `return` or `unreachable`, from a state without flag kinds \
      (`Holds.lift_finalTree`, `FinalTree.increment`)." },
  { construct := ``Code.dec
    ready := [``BodyReadyWith.persistentDec, ``ShapedBodyReadyWith.persistentDec,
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
    ownership := [``Source.Ownership.Invariant.Holds.lift_final,
      ``Source.Ownership.Invariant.Final.check_tokens,
      ``Source.Ownership.Invariant.Holds.lift_finalTree]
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
      (`CertiLean/Source/Model.lean:684`) sets `decrement` to `ReferenceDecrement` and \
      `delete` to `DeleteObject`, so in `Runtime.model (Source.Model.prims.withPartialApply \
      globals)`, the model of `EntryCountedRefines`, a persistent `dec` \
      (`Source.Model.exec_dec_persistent`) and a `dec` of a heap object whose count stays live \
      (`Source.Model.exec_dec_nonfinal`) have an `Exec` for every continuation that has one \
      (`tests/CertiLeanTest/Certify/CountedHeader.lean:78-120`), and so do a checked `dec` of a \
      tagged value and a `dec` that frees at a count of one; code without `dec` and `del` has \
      the runs it has at the empty relations (`Source.Model.exec_model_iff_of_releaseFree`). \
      A concrete body with a persistent `dec` and a `dec` of a shared object returns at that \
      model (`decBody_exec`, `tests/CertiLeanTest/Certify/CountedHeader.lean:187`), and every \
      `EntryCountedRefines` for it gives a Clight run from that source run. The counted routes \
      of `certify` take only persistent `dec` nodes (`BodyReadyWith.persistentDec`, \
      `CertiLean/Simulation/Concrete/Body/Ready.lean:381`); its run-check route takes a \
      nonpersistent `dec x 1` of an owned local, `lean_dec_ref` or `lean_dec`, whose release may \
      free its fields (`LocalsRunReady.dec`, `LocalsRunReady.decCall`, `BodyProfile.checkRun`, \
      from callers whose arguments are `Runtime.ArgumentsReady`). The dispatcher has rules for \
      `lean_dec` and `lean_dec_ref` \
      (`RefCountRuntimeLayer.Call.taggedDec`, `RefCountRuntimeLayer.Call.heapDec`), and \
      `LocatedEntryRelation.countedDecCallRecursive` (Heap/DecrementCall.lean) is a counted step \
      of a nonpersistent `dec x 1` through these external calls at every fact whose states are \
      `DecrementReady x` (a tagged value, an uncounted or stuck object, a count above one, a \
      constructor at a final count whose fields the release keeps alive, or an object of \
      single-threaded count one whose release worklist is `ReleaseReady`, the `lean_del_core` \
      cascade; `DecrementKept.of_countsAbove`, `DecrementKept.of_pairCell`, \
      `tests/CertiLeanTest/Certify/CountedDecrement.lean`), but the body check rejects every \
      nonpersistent `dec` (`BodyModule.checkAt_rc_dec_nonpersistent`): its counted route runs at \
      `fun _ => True`, which is not `DecrementReady x`. The release of objects other than \
      constructors and of thread-shared counts has no target rule. The ownership checker's \
      acceptance of a body `dec x₁; ...; dec xₙ; return y` or `...; unreachable` whose \
      decremented variables have kinds that take a token and heap values, from a state where \
      `Holds` relates the checker's state, with no reuse cell, to a logical and a counted state \
      whose objects have their children present, gives a counted run \
      of the runtime model with concrete reference effects that the logical run lifts to \
      (`Holds.lift_final`, through `Final.check_tokens`), and to every tree of `oproj` lets \
      and `cases` whose leaves are such chains (`Holds.lift_finalTree`, also with `let x := ◾` \
      at a type that is not a reference and `inc`); for a `dec` before any \
      other construct the checker's acceptance gives no whole-run lift." },
  { construct := ``Code.del
    ownership := [``Exec.delete_checked, ``Exec.resetSwitch_mixed_delete,
      ``Exec.delete_tracks, ``Exec.resetSwitch_lockstep_delete,
      ``Exec.delete_checked_logical, ``Exec.resetSwitch_mixed_delete_logical,
      ``Exec.resetSwitch_mixed_delete_lift_logical, ``Exec.resetSwitch_shared_delete_lift_of_body,
      ``Exec.resetSwitch_delete_lift_of_body, ``LogicalBodyLifts.of_finalTree,
      ``LogicalBodyLifts.delete_erased]
    framed := [``JumpStructuralEnvironment.countedCoveredResetJoinRecursive]
    located := [``LocatedEntryRelation.countedDeleteRecursive]
    obligation := "A counted located step of `del x; next`, the call `lean_del_object(x)` \
      (`RefCountRuntimeLayer.Call.taggedDel` for a tagged value, \
      `RefCountRuntimeLayer.Call.heapDel` for a counted constructor), at every fact whose states \
      are `DeleteLive x` (every heap object that `x` names is a counted constructor; \
      Heap/Delete.lean). Lean emits `del t` only in place of a `dec` of the token `t` in the \
      body of a `resetjp t f`; `Exec.resetSwitch_deleteLive` (Heap/DeleteReset.lean) gives \
      `DeleteLive t` at the entry of every `resetjp` that `resetSwitchOf?` reads, in the counted \
      model. No `CalleeBodyReady` constructor, framed step or fragment; the ownership \
      checker takes `del` only of a reset token (`Rule.delNonToken`), and \
      `Exec.delete_checked` (Simulation/Ownership/DeleteCheck.lean) lifts its acceptance for every \
      program: from `Values` of the checker state, `RelOutside dead` and `DeleteLive x`, a \
      counted run and the ghost logical run of an accepted `del x; next` are runs of `next` from \
      states where the checker accepts `next` with `x` owned and `Values` and `RelOutside dead` \
      hold again; the runs of `next` are not lifted further. At count 1, when the body of a \
      `resetjp` that `resetSwitchOf?` reads is `del t; next`, these premises hold at the entry \
      of the body from the checker's acceptance of the `resetjp` in check mode and `Tracks` \
      before the switch (`Exec.resetSwitch_mixed_delete`: the counted run enters with `t` \
      bound to the cell, which still holds the constructor of count 1, and frees it); with no \
      counted run as a premise and with present counted children, the logical run continues \
      with `next`, `Values` and `RelOutside` hold at the counted state after the deletion, \
      and every counted run of `next` from it is a counted run of the code after the `resetjp` \
      (`Exec.resetSwitch_mixed_delete_logical`, from `Exec.delete_checked_logical`, which needs \
      the counted deletion step in place of the counted run); when `next` is a `FinalTree` \
      without jumps that reads no name of the switch, the logical run of the code after the \
      `resetjp` lifts to a result that agrees with one counted run of the whole `jp` outside \
      those names (`Exec.resetSwitch_mixed_delete_lift_logical`); at every \
      count that is not exclusive both runs enter with `t` bound to `◾`, and the deletion of a \
      value that is not a heap value keeps both states and `Tracks`, with `t` owned \
      (`Exec.delete_tracks`, `Exec.resetSwitch_lockstep_delete`), and when the logical runs of \
      `next` lift from its entry state with `t` owned (`LogicalBodyLifts`, which every \
      `FinalTree` meets: `LogicalBodyLifts.of_finalTree`) the logical run of the code after the \
      `resetjp` lifts to one counted run of the whole `jp`, with no counted run as a premise \
      (`Exec.resetSwitch_shared_delete_lift_of_body`, as `del t` of a `t` that reads `◾` \
      lifts when `next` lifts: `LogicalBodyLifts.delete_erased`; at every count, with a result \
      that agrees outside the names of the switch: `Exec.resetSwitch_delete_lift_of_body`); \
      `Exec.delete_relOutside` carries the relation `RelOutside` of the mixed arms \
      of the `isShared` switch (`Exec.resetSwitch_mixed`) through a counted `del` and the ghost \
      logical one. A jump into the `resetjp` gives `DeleteLive t` at the entry of its body from \
      the jump argument of `t` (`◾`, or a local with `DeleteLive`; `DeleteLive.of_bindParams`), \
      which the counted jump step passes on (`JumpStructuralEnvironment.countedJumpRecursive`). \
      At the source it is ghost, as `inc`; the counted model runs it by `DeleteObject`. The \
      counted step of a whole block `jp resetjp t f := del t; rest` before the `isShared` \
      switch that `resetSwitchOf?` reads (`countedCoveredResetJoinRecursive`, \
      Heap/ResetJoin.lean) runs the `del` in both arms of the switch for every program, from a \
      covered fact (`CoveredFact`) at which `x` reads a constructor whose fields split into the \
      released and the masked ones (`ResetSplit`), given the counted step of `rest`; no route of \
      certify uses it." }]

/-- The exemptions of `construct` from each of `requirements`, all for the reason `reason`. -/
def exempt (construct : Name) (requirements : List Requirement) (reason : String) :
    List Exemption :=
  requirements.map fun requirement => { construct, requirement, reason }

/-- The exemptions from the inventory gate, with their reasons. -/
def exemptions : List Exemption :=
  exempt ``LetValue.fvar [.ownership]
      "The body validator certifies a closure application (`BodyReadyWith.apply`); the separate \
      ownership checker has no rule for one." ++
    exempt ``LetValue.reset Requirement.all
      "Removed by `expandResetReuse`, which Lean 4.35 runs before the emitter, so the recorded \
        output has none; readiness rejects it (`LetReady`)." ++
    exempt ``LetValue.reuse Requirement.all
      "Removed by `expandResetReuse`, as `reset`." ++
    exempt ``LetValue.uproj [.validator]
      "Open: the node is a constructor of `ScalarShapedReady`, whose step needs the entry premise \
        `ScalarHeapReady`, not of the certificate of the body validator." ++
    exempt ``LetValue.sproj [.validator]
      "Open: the node is a constructor of `ScalarShapedReady`, as for `uproj`." ++
    exempt ``Code.del [.validator]
      "Open: no validator node; the located step is \
        `LocatedEntryRelation.countedDeleteRecursive`." ++
    exempt ``Code.let [.validator]
      "A `let` has the validator node of its value (`BodyWitness.value`, `setters`, `call`, \
        `pap` or `read`): the requirement of the `LetValue` rows." ++
    exempt ``Code.jp [.validator]
      "Open: a certified body emits no join point (`CalleeBodyReady.emitJoinPoints_eq`, \
        `GeneratedCallee.joinPoints`)." ++
    exempt ``Code.jmp [.validator]
      "Open: a certified body emits no join point, as `jp`."

/--
The text above the coverage tables, at `functions` `lean.h` functions and `rows` rows
registered by `@[header_row]`, which the `#eval` below counts in the header table.
-/
def preamble (functions rows : Nat) : String :=
  s!"# Coverage of impure LCNF

Generated from `tests/CertiLeanTest/Coverage/Inventory.lean`; do not edit by hand. The rows list every constructor of Lean 4.35's impure LCNF syntax
(`Lean.Compiler.LCNF.LetValue` and `Code` at `.impure`), read from the environment, so a
constructor a new Lean release adds fails the check. Every cited declaration exists: the module
does not elaborate otherwise.

Columns: `CalleeBodyReady` lists the constructors of the body certificates that admit the
construct in a callee body (`BodyReadyWith`,
`CertiLean/Simulation/Concrete/Body/Ready.lean`, whose constructors `inc` and `pap` ask
`counted = true` and `apply` asks `applies = true`, whose case `applies = false`, `cells = []` is `CalleeBodyReadyAt` and whose case `counted = false`,
`pointers = []`, `cells = []` is `CalleeBodyReady`; `ShapedBodyReady`,
`Body/Shaped.lean`; `CountedBodyReady`, `Body/Counted.lean`);
*Framed step* is the framed recursive lemma it uses; *Other located steps* are general compiler IR → C refinement
results for the construct that are not yet part of `CalleeBodyReady`; *`certilean`
fragment* lists the fragments of `lake exe certify` whose certified bodies may contain the
construct. Compiler IR → C checks operational refinement
of the impure LCNF by its Clight function on `Concrete.clightModel`. Separate properties include partial correctness
against a specification and total correctness against the Lean definition, which is partial correctness for
the Lean definition and termination over a transition system (`Source.Claim`). At Clight, total correctness
holds for functions with a call-free body (`Source.Claim.totalCorrect_of_callFree`), with instances
for the nine `EndToEnd.Examples` functions `identity` to `mixed`, and for the Clight1 bodies of the
{functions} `lean.h` functions registered by `@[header_row]` ({rows} rows; `Tactic.Header.totalCorrect_of_computes`),
and, at Lean's `Float`, for the bodies of `lean_float_add`, `sub`, `mul`, `div`, `negate`, `beq`,
`decLt` and `decLe` (`Tactic.Header.LeanFloat`). `certilean` and `lake exe certify` state it
as `f.certified.total`, for every runtime interface, for
the certified scalar bodies whose Clight body is call-free and whose parameter and result types are
`Bool`, unsigned integer types, enumerations, `Char` (its code point) or structures with one such
field, with erased parameters passed as `lean_box(0)`
(`Source.Claim.totalCorrect_of_refines_denote`, `Tactic.Certify.totalTheorem?`; enumeration results
since cert ea90922, through `Tactic.Certify.enumValue_injective`: `nextShade` in
`tests/CertiLeanTest/Certify/Total.lean`), and, since 02d58e02, for such parameters and a `Nat`
result returned tagged, below `2 ^ 63` (`Source.Claim.totalCorrect_of_refines_denote_nat`), whose
Clight body may call the header's `lean_unsigned_to_nat` on its small branch, not the external
`lean_big_usize_to_nat`; on the callee route, for every runtime interface, with `Nat` parameters
passed tagged below `2 ^ 63` beside such parameters and a scalar or tagged `Nat` result, and, since
2c5a7a8a, for such parameters (or none) with the result `lean_box(0)` of a type with one value,
such as `Unit` (`Tactic.Certify.calleeNatTotalTheorem?`, through
`EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates`, at the tagged
index `0` for a type with one value, from the refinement in the silent runtime interface, whose runs
make no external call: `unitConst` in `tests/CertiLeanTest/Certify/Nullary.lean`, `unitOfNat` in
`tests/CertiLeanTest/Certify/TotalSingle.lean`); across internal
calls it holds for a function of a set of internal functions closed under calls
(`Source.Claim.totalCorrect_of_externalCallsClosed` with no external function), with one
instance, a body that calls the header function `lean_uint32_add`, whose run
`Runtime.Header.Inline.computes_of_callsReturn` derives from
the theorem of its row (`Tactic.Header.totalCorrect_of_computes_callsClosed`,
`tests/CertiLeanTest/Source/ClaimCalls.lean`). `certify` states it for a body with calls of
functions of the C file on the call route (`Tactic.Certify.callsTotal`, each callee certified
first), for every runtime interface, and, since 515ab582, on the module route
(`Tactic.Certify.moduleTotalTheorem?`, through `Source.Claim.totalCorrect_of_closedBody`), since
s33l3 in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` (at a result
read from the final memory for every `base` with `GeneratedRuntime.ExcludesOn base`), or else in
the runtime interface `EndToEnd.dispatcher` of the program only, not for every runtime interface, with
scalar parameters, and with scalar results or, read from the final memory, `Option` and product
results (`Tactic.Certify.moduleObjectTotalTheorem?`, whose only external calls are
`lean_alloc_ctor` and `lean_ctor_set` of the generated runtime); it takes no other calls of
external functions and no parameter in memory. Across reference-count calls the total correctness of `keepOpt`
and `firstExport` (`tests/CertiLeanTest/Source/ClaimExternal.lean`) reads the returned object in
the memory of the call, not in the final memory (`keepOpt_totalCorrect_callMemory`,
`firstExport_totalCorrect_callMemory`). The
per-example corollaries `Source.*_clight` are the existential form `ReturnsCorrectly` (some run
returns the value of the Lean definition), not general theorems.
"

/--
info: coverage: 14 LetValue, 13 Code constructors checked; inventory gate: 68 requirements met, 13 exempted
-/
#guard_msgs in
#eval show Elab.Command.CommandElabM Unit from do
  -- The header table that certify reads (`Tactic.Header.headerRows`, in the environment of this
  -- module, which imports `Tactic.Certify.Certify`): its distinct C functions and its rows. A C
  -- function has two rows when it is the C function of two Lean constants (`lean_float_decLt` of
  -- `Float.decLt` and of the `Prop` `Float.lt`, which it decides).
  let rows ← CertiLean.Tactic.Header.headerRows
  run (preamble (rows.map (·.symbol)).toList.eraseDups.length rows.size)
    [(``LetValue, letValueRows), (``Code, codeRows)] ``BodyReadyWith exemptions

end CertiLeanTest.Coverage
