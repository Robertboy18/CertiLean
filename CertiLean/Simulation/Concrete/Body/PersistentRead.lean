/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredRead
import CertiLean.Simulation.Concrete.Body.RunValidate
import CertiLean.Simulation.Concrete.Heap.PersistentRead

/-!
# The check of a covered body after owned reads

* `checkPersistentReads module callee call fuel budget owned code`: the check of a body of the
  generated callee `callee` that begins with reads of the tables of `module`
  (`BodyModule.checkCoveredRead`: ground reads of `module.statics` and once reads of its once
  targets), each of whose locals is not owned and joins the owned locals of the rest, with object
  projections `let y := x.i` between them whose locals stay borrowed, unboxed scalar literals
  and `Nat` literals below `UInt32.size` whose locals join the owned locals, and the nodes of a
  covered body that `checkCoveredBody` takes: boxed scalars, constructors with runtime fields,
  calls that pass the call check, nonpersistent and persistent `inc`, scalar and machine-word
  stores; the first other node starts a body of `checkCoveredReads`.
  Each read and each boxed scalar walks the rest of the body once (`argumentUses`), and a node
  between the reads whose rest fails is checked again by `checkCoveredReads`.
* `checkPersistentReads_sound`: for every body that passes it and whose returns have the result
  representation, at the premises of `checkCoveredReads_sound`, the body is `PersistentReadReady`
  at the tables `module.statics` and `module.cells` on `owned` from `finalHeadroom + budget` to
  `finalHeadroom`. With `PersistentReadReady.countedReturnRecursiveAboveWith` this is the counted
  simulation of every such body of every program, from entry states where the values of the
  tables are persistent.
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
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {returnType : Expr}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The check of a body of `callee` that begins with owned reads of the tables of `module`, with at
most `fuel` nested nodes, within the headroom `budget`: a `let` that passes
`BodyModule.checkCoveredRead` (a ground read of `module.statics` or a once read of a once target of
`module`), whose local is not owned, is a read whose local joins `owned` in the rest once, and once
more per use as an argument in the rest (`argumentUses`: the read value is persistent); a
projection `let y := x.i` with an object type, whose local is not owned, leaves `owned` as it is
(`y` is borrowed) and the reads go on after it, as they do after an unboxed scalar literal
`let x := l` of a local with no object type and after a `Nat` literal `let x := n` below
`UInt32.size` of a local with an object type, when `x` is not owned (`x` joins `owned`), and after
the nodes that `checkCoveredBody` takes without a call, on the same owned locals as there: a
constructor `let y := ctor xs` with a runtime field whose arguments are locals of object types
(`objectArguments`, consumed by `consumeOwned`; `y` joins the rest), a boxed scalar
`let y := v` (`boxedScalarLet`; `y` joins `owned` `1 + argumentUses` times), a nonpersistent
`inc x n` with `n ≤ LEAN_RC_INC_MAX` and `n ≤ budget` (`x` joins `owned` `n` times, the rest
within `budget - n`), a persistent `inc`, a scalar store `sset` whose offset fits in 32 bits and
whose address is aligned for its type, a machine-word store `uset` whose index fits in 32 bits, and
a call `let y := f ids` that passes the call check `call` with the borrow flags `flags` and the cost
`cost ≤ budget`, on owned locals `ids`, whose local is not owned (the owned locals of the owned
positions move into the call by `consumeOwned`; `y` joins the rest, within `budget - cost`); any
other body passes `checkCoveredReads` with the call check `call`, as does a node between the reads
whose rest fails. The locals are compared by the UTF-8 bytes of their names
(`Utf8.FVarId.bytesBEq`). Each read and each boxed scalar walks the rest of the body once
(`argumentUses`). The check does not exclude a store into the object of a read value before a
later read of the same static or cell: a read value is persistent when its object is uncounted, not
when its contents stay, and a store keeps the count (`PersistentReadReady.scalarSet`); what bounds
the stores is the writable target memory that their counted simulation asks of the stored object.
-/
def checkPersistentReads (module : BodyModule program functions)
    (callee : GeneratedCallee program runtime)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → Nat → List FVarId → Code .impure → Bool
  | fuel + 1, budget, owned, .let declaration next =>
      if module.checkCoveredRead callee declaration then
        !(owned.elem declaration.fvarId) &&
          checkPersistentReads module callee call fuel budget
            (List.replicate (argumentUses declaration.fvarId fuel next) declaration.fvarId ++
              declaration.fvarId :: owned) next
      else
        (match declaration.value with
          | .oproj _ _ =>
              !(owned.elem declaration.fvarId) && Direct.isObjectType declaration.type &&
                checkPersistentReads module callee call fuel budget owned next
          | .lit (.nat literal) =>
              !(owned.elem declaration.fvarId) && decide (literal < UInt32.size) &&
                Direct.isObjectType declaration.type &&
                checkPersistentReads module callee call fuel budget (declaration.fvarId :: owned)
                  next
          | .lit literal =>
              !(owned.elem declaration.fvarId) && isScalarLiteral literal &&
                scalarLocal callee.directContext declaration.fvarId &&
                checkPersistentReads module callee call fuel budget (declaration.fvarId :: owned)
                  next
          | .ctor info arguments =>
              !(owned.elem declaration.fvarId) &&
                !(info.size == 0 && info.usize == 0 && info.ssize == 0) &&
                match objectArguments callee.directContext arguments.toList with
                | some ids =>
                    match CertiLean.Runtime.consumeOwned ids owned with
                    | some kept =>
                        checkPersistentReads module callee call fuel budget
                          (declaration.fvarId :: kept) next
                    | none => false
                | none => false
          | _ => false) ||
        (!(owned.elem declaration.fvarId) && boxedScalarLet declaration &&
          checkPersistentReads module callee call fuel budget
            (List.replicate (argumentUses declaration.fvarId fuel next) declaration.fvarId ++
              declaration.fvarId :: owned) next) ||
        (!(owned.elem declaration.fvarId) &&
          match call declaration next with
          | some (flags, ids, cost) =>
              decide (cost ≤ budget) && ids.all (fun id => owned.elem id) &&
                match CertiLean.Runtime.consumeOwned
                    (CertiLean.Runtime.ownedArguments flags ids) owned with
                | some kept =>
                    checkPersistentReads module callee call fuel (budget - cost)
                      (declaration.fvarId :: kept) next
                | none => false
          | none => false) ||
        checkCoveredReads module callee call (fuel + 1) budget owned (.let declaration next)
  | fuel + 1, budget, owned, .inc objectId count check persistent next =>
      (if persistent then checkPersistentReads module callee call fuel budget owned next
        else
          decide (count ≤ 0x10000) && decide (count ≤ budget) &&
            checkPersistentReads module callee call fuel (budget - count)
              (List.replicate count objectId ++ owned) next) ||
        checkCoveredReads module callee call (fuel + 1) budget owned
          (.inc objectId count check persistent next)
  | fuel + 1, budget, owned, .sset objectId wordIndex offset valueId type next =>
      (decide (8 * wordIndex + offset < UInt32.size) &&
          decide (Int.ofNat (8 + 8 * wordIndex + offset) %
            ScalarSetRuntimeLayer.storeAlignment type = 0) &&
          checkPersistentReads module callee call fuel budget owned next) ||
        checkCoveredReads module callee call (fuel + 1) budget owned
          (.sset objectId wordIndex offset valueId type next)
  | fuel + 1, budget, owned, .uset objectId index valueId next =>
      (decide (index < UInt32.size) &&
          checkPersistentReads module callee call fuel budget owned next) ||
        checkCoveredReads module callee call (fuel + 1) budget owned
          (.uset objectId index valueId next)
  | fuel, budget, owned, code => checkCoveredReads module callee call fuel budget owned code

/-- A body of `callee` that passes `checkPersistentReads` on `owned` within the headroom `budget`,
with a call check `call` that is `CoveredCallsChecked` at the function of `callee`, whose returns
have the result representation, is `PersistentReadReady` at the tables `module.statics` and
`module.cells` on `owned` from `finalHeadroom + budget` to `finalHeadroom`, for every final
headroom, at the premises of `checkCoveredReads_sound` and the input `input_eq` of the checked
program (for the `Nat` literals between the reads). A nonpersistent `inc` between the reads spends
its count out of the budget, and a call between them the cost of its signature. -/
theorem checkPersistentReads_sound {module : BodyModule program functions}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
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
      (∃ functionDeclaration : Decl .impure, callee.directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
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
    (input_eq : program.input = certified.program) :
    ∀ {fuel budget : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady callee.directContext returnType code →
      checkPersistentReads module callee call fuel budget owned code = true →
      PersistentReadReady certified program runtime projectionIds primitives callee.directContext
        returnType callee.lowered.function signatures frame finalHeadroom module.statics
        module.cells (finalHeadroom + budget) owned code
  | fuel + 1, budget, owned, .let declaration next, ready, checked => by
      unfold checkPersistentReads at checked
      have freshOf : (!(owned.elem declaration.fvarId)) = true →
          ∀ other ∈ owned, other.name ≠ declaration.fvarId.name := by
        intro notOwned other member same
        have same : other = declaration.fvarId := congrArg FVarId.mk same
        subst same
        simp at notOwned
        exact notOwned member
      split at checked
      · rename_i read
        simp only [Bool.and_eq_true] at checked
        obtain ⟨notOwned, rest⟩ := checked
        have fresh := freshOf notOwned
        have nextReady :=
          checkPersistentReads_sound calls includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors input_eq ready.letDecl_next rest
        rcases Bool.or_eq_true_iff.mp read with ground | once
        · obtain ⟨_, _, _, valueShape, objectType, notCurrent, infoRequired, callMode,
            referenceMode, parameters, signatureObject, identifierResolution, notLocal, member⟩ :=
            BodyModule.checkGroundRead_spec ground
          exact .groundRead member valueShape objectType notCurrent infoRequired callMode
            referenceMode parameters signatureObject identifierResolution notLocal fresh nextReady
        · obtain ⟨index, _, once⟩ := List.any_eq_true.mp once
          obtain ⟨target, _, found, valueShape, type, notCurrent, infoRequired, callMode,
            referenceMode, parameters, slotResolution, cellResolution, initResolution, notLocal⟩ :=
            BodyModule.checkOnceReadAt_elim once
          have member :
              (target.name, declaration.type, target.slot, target.cell) ∈ module.cells := by
            rw [type]
            exact List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found)
          exact .onceRead (ids := target.ids) member valueShape
            (by rw [type]; exact target.surfaceEmission) target.slotLowering
            (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
            parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
            initResolution notLocal target.onceMember target.separated target.stateOffset
            target.initDefined fresh nextReady
      · rcases Bool.or_eq_true_iff.mp checked with persistentLet | covered
        · rcases Bool.or_eq_true_iff.mp persistentLet with persistentLet | called
          rotate_left
          · simp only [Bool.and_eq_true] at called
            obtain ⟨notOwned, called⟩ := called
            split at called
            · rename_i flags ids cost found
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at called
              obtain ⟨⟨within, allOwned⟩, rest⟩ := called
              split at rest
              · rename_i kept consumed
                obtain ⟨callLet, signature, notTail, signature_eq, arguments_eq, parameterTypes,
                  resultTyped, flags_eq, cost_eq, resultBoxed⟩ := calls found
                subst cost_eq
                have reorder := CertiLean.Runtime.consumeOwned_perm consumed
                have nextReady :=
                  checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                    decrementHeader lets literals constructors input_eq ready.letDecl_next rest
                have spent : finalHeadroom + budget =
                    finalHeadroom + (budget - signature.cost) + signature.cost := by
                  omega
                rw [spent]
                exact .call callLet notTail signature_eq arguments_eq parameterTypes resultTyped
                  (congrArg (fun flags => CertiLean.Runtime.ownedArguments flags ids) flags_eq)
                  (fun id member => List.elem_iff.mp (allOwned id member)) reorder
                  (fun other member =>
                    freshOf notOwned other
                      (reorder.symm.subset (List.mem_append_right _ member)))
                  resultBoxed nextReady
              · cases rest
            · cases called
          rcases Bool.or_eq_true_iff.mp persistentLet with projected | boxed
          rotate_left
          · simp only [Bool.and_eq_true] at boxed
            obtain ⟨⟨notOwned, boxedLet⟩, rest⟩ := boxed
            have nextReady :=
              checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq ready.letDecl_next rest
            obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound boxedLet
            obtain ⟨⟨_, directContext_eq⟩, literalRefinement, _⟩ := literals
            obtain ⟨header⟩ := lets.2.2.2.2
            exact .boxedScalar directContext_eq header literalRefinement valueShape fit
              objectType (freshOf notOwned) nextReady
          split at projected
          · rename_i index objectId valueShape
            simp only [Bool.and_eq_true] at projected
            obtain ⟨⟨notOwned, objectType⟩, rest⟩ := projected
            exact .projection lets.1 lets.2.1 lets.2.2.1 valueShape objectType (freshOf notOwned)
              (checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq ready.letDecl_next rest)
          · rename_i literal valueShape
            simp only [Bool.and_eq_true, decide_eq_true_eq] at projected
            obtain ⟨⟨⟨notOwned, range⟩, objectType⟩, rest⟩ := projected
            have nextReady :=
              checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq ready.letDecl_next rest
            obtain ⟨⟨_, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩ := literals
            exact .natural input_eq directContext_eq literalHeader literalRefinement valueShape
              range objectType (freshOf notOwned) nextReady
          · rename_i literal _ valueShape
            simp only [Bool.and_eq_true] at projected
            obtain ⟨⟨⟨notOwned, scalar⟩, localScalar⟩, rest⟩ := projected
            have nextReady :=
              checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq ready.letDecl_next rest
            obtain ⟨⟨_, directContext_eq⟩, literalRefinement, _⟩ := literals
            exact .scalarLiteral directContext_eq literalRefinement valueShape
              (isScalarLiteral_sound scalar) (freshOf notOwned) (scalarLocal_sound localScalar)
              nextReady
          · rename_i info arguments valueShape
            simp only [Bool.and_eq_true] at projected
            obtain ⟨⟨notOwned, reference⟩, rest⟩ := projected
            split at rest
            · rename_i ids found
              split at rest
              · rename_i kept consumed
                obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound found
                have reorder := CertiLean.Runtime.consumeOwned_perm consumed
                obtain ⟨setterHeader⟩ := constructors.2.1
                obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
                exact .reference constructors.1 directContext_eq setterHeader valueShape
                  arguments_eq (by simp at reference ⊢; omega) objectTypes reorder
                  (fun other member =>
                    freshOf notOwned other
                      (reorder.symm.subset (List.mem_append_right _ member)))
                  (checkPersistentReads_sound calls includes decrementRefinement
                    incrementHeader decrementHeader lets literals constructors input_eq
                    ready.letDecl_next rest)
              · cases rest
            · cases rest
          · simp at projected
        · exact .covered
            (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader
              lets literals constructors calls ready covered)
  | 0, _, _, _, ready, checked => .covered
      (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader lets
        literals constructors calls ready checked)
  | fuel + 1, budget, owned, .inc objectId count check persistent next, ready, checked => by
      unfold checkPersistentReads at checked
      rcases Bool.or_eq_true_iff.mp checked with checked | covered
      · cases ready with
        | increment nextReady =>
          cases persistent with
          | true =>
            exact .persistentInc
              (checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq nextReady
                (by simpa using checked))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at checked
            obtain ⟨⟨small, within⟩, rest⟩ := checked
            have covered :=
              checkPersistentReads_sound calls includes decrementRefinement incrementHeader
                decrementHeader lets literals constructors input_eq nextReady rest
            have spent : finalHeadroom + budget = finalHeadroom + (budget - count) + count := by
              omega
            rw [spent]
            exact .inc includes incrementHeader small covered
      · exact .covered
          (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls ready covered)
  | fuel + 1, budget, owned, .sset objectId wordIndex offset valueId type next, ready, checked => by
      unfold checkPersistentReads at checked
      rcases Bool.or_eq_true_iff.mp checked with checked | covered
      · cases ready with
        | scalarSet nextReady =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
          obtain ⟨⟨offsetFit, aligned⟩, rest⟩ := checked
          obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
          obtain ⟨setters⟩ := constructors.2.2.2.1
          exact .scalarSet constructors.2.2.1 directContext_eq setters constructors.2.2.2.2
            offsetFit aligned
            (checkPersistentReads_sound calls includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors input_eq nextReady rest)
      · exact .covered
          (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls ready covered)
  | fuel + 1, budget, owned, .uset objectId index valueId next, ready, checked => by
      unfold checkPersistentReads at checked
      rcases Bool.or_eq_true_iff.mp checked with checked | covered
      · cases ready with
        | usizeSet nextReady =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
          obtain ⟨indexFit, rest⟩ := checked
          obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
          obtain ⟨setters⟩ := constructors.2.2.2.1
          exact .usizeSet constructors.2.2.1 directContext_eq setters indexFit
            (checkPersistentReads_sound calls includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors input_eq nextReady rest)
      · exact .covered
          (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls ready covered)
  | _ + 1, _, _, .return _, ready, checked
  | _ + 1, _, _, .dec .., ready, checked
  | _ + 1, _, _, .jp .., ready, checked
  | _ + 1, _, _, .jmp .., ready, checked
  | _ + 1, _, _, .cases _, ready, checked
  | _ + 1, _, _, .unreach _, ready, checked
  | _ + 1, _, _, .oset .., ready, checked
  | _ + 1, _, _, .setTag .., ready, checked
  | _ + 1, _, _, .del .., ready, checked => .covered
      (checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader lets
        literals constructors calls ready checked)

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
