/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Header calls next to once reads and ground statics

The callee and line routes of `certilean` take as call targets the functions of `lean.h`
with header rows that the selected body and the bodies it reaches call (`Calls.lineHeaders`, over
`Calls.reach`), not those that any body of the recording calls. A body with header calls is
also tried on the ground and once routes, which search it with the header targets at the function
map of the header links (`Statics.HeaderCalls`), and state their claims with the calls of the
links closed (`Closing.Input.CalleeEntryReady.groundLinkedCallRefines`,
`Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines`).

* `sizeOrClosed` is `RandomSeed16.sample21` of the corpus. In 4.37 it and `sizeSum` return
  literals: there are no initializers to exclude. Only `sizeSum` has an all-scalar interface
  and a generated scalar `Returns` theorem. For the mixed ABI, `sizeOrClosed.certified.returns_lp64`
  executes the original Clight function on both arguments and returns `4294967303`.
  The source-equal `sizeOrOnce` and `sizeSumOnce` take the bits of a
  signed machine word for the increment. Their entries read a `lean_usize_once` cell; its
  initializer chain calls `USize.add` and, for `sizeOrOnce`, `USize.lor`. The source rows for
  these headers are enabled at 64 bits. Neither header belongs to `Calls.reach` of the entry.
  These bodies retain the unlinked warm and conditional cold claims of the 4.35 examples.
* `int32AddOnce` calls `Int32.add`, a function of `lean.h` with a header row, and reads the closed
  term of `15 : Int32` through `lean_uint32_once`; `describeWord` calls `UInt32.decEq`, which has a
  header row, and reads the ground statics of the strings `"zero"` and `"other"`. Each body has
  both features: certify states `links`, and `refines` on the once route (`OnceCallRefines` under
  `OnceStatics.Warm`) and on the ground route (`GroundCallRefines` under `GroundStatics.Placed`),
  each proved by the linked theorem of its route. At `int32AddOnce` it also states the cold claim
  `refines_cold` over the links (`OnceColdCallRefines` under `OnceInitRefines`,
  `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines`).
-/

namespace CertiLeanTest.Certify.HeaderOnce

/-- The two-argument boundary expression of `RandomSeed16.sample21`. -/
def sizeOrClosed (_x0 : Option UInt32) (_x1 : UInt32) : USize := ((1 + 4294967295) ||| 7)

/-- Add one across the 32-bit boundary at word width. -/
def sizeSum (_x : UInt32) : USize := 1 + 4294967295

/-- A call of `Int32.add` and a read of the closed term of `15 : Int32`. -/
def int32AddOnce (x : Int32) : Int32 := x + 15

/-- A call of `UInt32.decEq` and reads of the ground statics of two strings. -/
def describeWord (n : UInt32) : String := if n == 0 then "zero" else "other"

def sizeOrOnce (_x0 : Option UInt32) (_x1 : UInt32) : USize :=
  ((1 : ISize).toUSize + 4294967295) ||| 7

def sizeSumOnce (_x : UInt32) : USize := (1 : ISize).toUSize + 4294967295

theorem sizeOrOnce_eq : sizeOrOnce = sizeOrClosed := rfl

theorem sizeSumOnce_eq : sizeSumOnce = sizeSum := rfl

theorem sizeSum_word (word : UInt32) : sizeSum word = USize.ofNat 4294967296 :=
  (USize.ofNat_add 1 4294967295).symm

theorem sizeOrClosed_word (opt : Option UInt32) (word : UInt32) :
    sizeOrClosed opt word = USize.ofNat 4294967303 :=
  (congrArg (· ||| (7 : USize)) (sizeSum_word word)).trans (USize.ofNat_or 4294967296 7).symm

end CertiLeanTest.Certify.HeaderOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean CertiLeanTest.Certify.HeaderOnce.sizeOrClosed

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean CertiLeanTest.Certify.HeaderOnce.sizeSum

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean CertiLeanTest.Certify.HeaderOnce.int32AddOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean CertiLeanTest.Certify.HeaderOnce.describeWord

open CertiLeanTest.Certify.HeaderOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean sizeOrOnce

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean sizeSumOnce

open Lean Lean.Compiler.LCNF CertiLean.EndToEnd CertiLean.Tactic.Certify

private def returnedUSize? : Code .impure → Option UInt64
  | .let binding (.return result) => do
    let .lit (.usize word) := binding.value | none
    guard (result == binding.fvarId)
    return word
  | _ => none

example : returnedUSize? sizeOrClosed.certified.code = some 4294967303 := by kernel_rfl
example : returnedUSize? sizeSum.certified.code = some 4294967296 := by kernel_rfl

example : CallRefines sizeOrClosed.certified.program sizeOrClosed.certified.function
    sizeOrClosed.certified.declaration sizeOrClosed.certified.code := sizeOrClosed.certified.refines
example : Refines sizeSum.certified.program sizeSum.certified.function sizeSum.certified.params
    sizeSum.certified.code Fragment.straightLine.Contract := sizeSum.certified.refines
example (word : UInt32) : Returns sizeSum.certified.program sizeSum.certified.function
    [.uint32 word] (.usize 4294967296) := sizeSum.certified.returns word

example : int32AddOnce.certified.links.map Prod.fst = [``Int32.add] := by kernel_rfl
example : describeWord.certified.links.map Prod.fst = [``UInt32.decEq] := by kernel_rfl
example : sizeOrOnce.certified.cells.map (fun c => (c.1, c.2.1)) =
    [(``sizeOrOnce ++ `_closed_0, mkConst ``USize)] := by kernel_rfl
example : sizeSumOnce.certified.cells.map (fun c => (c.1, c.2.1)) =
    [(``sizeSumOnce ++ `_closed_0, mkConst ``USize)] := by kernel_rfl

/-- Follow reads and calls from the entry's cell. Every expected row must be called by a closed
initializer, and no visited node (including an ordinary worker) may introduce another row. -/
private def checkInitializerHeaders (evaluation : Evaluation) (first : Name) (input : Expr)
    (expected : List Name) : MetaM Unit := do
  let mut pending := [first]
  let mut visited := [first]
  let mut headers := []
  for _ in [:evaluation.definitions.length] do
    let name :: rest := pending | break
    pending := rest
    let some (fn, idx) := evaluation.definitions.zipIdx.find? (·.1.declaration.name == name) |
      throwError "missing local initializer dependency {name}"
    let .code code := fn.declaration.value | throwError "missing body for {name}"
    let calls := Module.codeCalls code
    let closed := (evaluation.functions.lookup name).any (·.referenceMode == .closedTerm)
    for header in ← Calls.lineHeaders evaluation idx input do
      let row := header.row.function
      unless expected.contains row do throwError "unexpected row {row} at {name}"
      if closed && calls.contains row then headers := row :: headers
    let reads := Once.codeReads evaluation.functions code
    unless reads.all (·.once == "lean_usize_once") do throwError "non-USize read at {name}"
    let localCalls := calls.filter fun dep => evaluation.definitions.any (·.declaration.name == dep)
    for dep in reads.map (·.name) ++ localCalls do
      unless visited.contains dep do
        visited := dep :: visited
        pending := dep :: pending
  unless pending.isEmpty do throwError "incomplete traversal of {first}"
  unless expected.all headers.contains do throwError "{first}: expected {expected}, found {headers}"

run_meta do
  let env ← getEnv
  for (entry, entryHeaders) in [(``sizeOrClosed, []), (``sizeSum, []), (``sizeOrOnce, []),
      (``sizeSumOnce, []), (``int32AddOnce, [``Int32.add]), (``describeWord, [``UInt32.decEq])] do
    let stem := entry ++ `certified
    let record := stem ++ `record
    checkBridge record
    let recd ← evalRecording record
    let .ok evaluation := evaluate Config.lp64 recd | throwError "cannot evaluate {record}"
    let some (fn, idx) := evaluation.definitions.zipIdx.find? (·.1.declaration.name == entry) |
      throwError "missing selected entry {entry}"
    let input := mkConst (stem ++ `input)
    let headers ← Calls.lineHeaders evaluation idx input
    unless !recd.isCut && Calls.reach evaluation idx == [idx] &&
        headers.map (·.row.function) == entryHeaders do throwError "wrong scope or rows for {entry}"
    if entryHeaders.isEmpty && env.contains (stem ++ `links) then throwError "spurious links: {entry}"
    if entry == ``sizeOrClosed || entry == ``sizeSum then
      unless recd.declarationNames == #[entry] && recd.otherModuleDeclarations.isEmpty &&
          !env.contains (stem ++ `cells) && !env.contains (stem ++ `refines_cold) do
        throwError "unexpected dependencies or cell claims on literal {entry}"
    if entry == ``sizeOrOnce || entry == ``sizeSumOnce then
      let .code code := fn.declaration.value | throwError "missing code for {entry}"
      let .let binding (.return result) := code | throwError "not a single returning read: {entry}"
      let some read := Once.onceRead? evaluation.functions code | throwError "missing once read at {entry}"
      unless result == binding.fvarId && read.once == "lean_usize_once" && read.name == entry ++ `_closed_0 do
        throwError "wrong once cell at {entry}"
      let expected := if entry == ``sizeOrOnce then [``USize.add, ``USize.lor] else [``USize.add]
      checkInitializerHeaders evaluation read.name input expected
  let requireClaim (stem part head : Name) (arity : Nat) (uses : List Name) := do
    let ty := (← getConstInfo (stem ++ part)).type
    unless ty.getForallArity == arity && ty.getForallBody.getAppFn.isConstOf head &&
        (uses ++ [`program, `function, `declaration, `code].map (stem ++ ·)).all
          ty.getUsedConstants.contains do throwError "unexpected claim {stem ++ part}"
  for entry in [``sizeOrOnce, ``sizeSumOnce, ``int32AddOnce] do
    let stem := entry ++ `certified
    let typed := ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType
    requireClaim stem `refines ``OnceCallRefines 2 [typed, stem ++ `cells]
    requireClaim stem `refines_cold ``OnceColdCallRefines 5 [typed, ``List.lookup, ``OnceInitRefines]
  requireClaim (``describeWord ++ `certified) `refines ``GroundCallRefines 1 [``describeWord.certified.statics]
  for (entry, part) in [(``int32AddOnce, `body_ready), (``int32AddOnce, `body_ready_cold),
      (``describeWord, `body_ready)] do
    let stem := entry ++ `certified
    unless (← getConstInfo (stem ++ part)).type.getUsedConstants.contains (stem ++ `links) do
      throwError "{stem ++ part} is not certified at its header links"

/-- info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sizeOrClosed.certified.refines sizeSum.certified.refines sizeSum.certified.returns
  sizeOrOnce.certified.refines sizeOrOnce.certified.refines_cold sizeSumOnce.certified.refines
  sizeSumOnce.certified.refines_cold int32AddOnce.certified.refines int32AddOnce.certified.refines_cold
  int32AddOnce.certified.refines_initial_closed describeWord.certified.refines

namespace CertiLeanTest.Certify.HeaderOnce

open CertiLean.CompCert.V318 Concrete ClightSemantics Concrete.Laws CertiLean.EmitC

private theorem runImmediateWord (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (fn : Clight.Function) (args : List Value) (label destination : Clight.Ident) (bits : UInt64)
    (names : ((fn.parameters ++ fn.variables).map Prod.fst).Nodup)
    (parameters : ∀ param ∈ fn.parameters, ByValueType param.2)
    (arity : fn.parameters.length = args.length)
    (member : (destination, ScalarClight.uint64Type) ∈ fn.variables)
    (result : fn.returnType = ScalarClight.uint64Type)
    (body : fn.body = .label label (.sequence (.sequence .skip
      (.assign (.variable destination ScalarClight.uint64Type)
        (.cast (.constLong bits ScalarClight.uint64Type) ScalarClight.uint64Type)))
      (.sequence .skip (.return (some (.variable destination ScalarClight.uint64Type))))))
    (memory : Memory.State) (caller : Continuation (clightModel program runtime)) :
    ∃ finalMemory, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal fn) args caller memory) (List.replicate 10 runtime.emptyTrace)
      (.returning (.long bits) caller.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entered, entry⟩ :=
    functionEntry_nonempty program runtime fn args memory names parameters arity
  obtain ⟨block, lookup⟩ := entry.variableLookup member
  obtain ⟨stored, assign, frame⟩ := (Memory.ActiveLocals.ofEntry entry).store entry lookup
    (.long .unsigned Clight.noAttr) (.long bits)
  have readBack : EvalExpr (clightModel program runtime) locals temps stored
      (.variable destination ScalarClight.uint64Type) (.long bits) := by
    apply EvalExpr.lvalue (.local lookup)
    exact Memory.assign_readback_of_canonical (chunk := .int64) rfl trivial assign
  obtain ⟨finalMemory, freed, preserved⟩ := frame.free entry
  refine ⟨finalMemory, .cons (.internalFunction entry) ?_, preserved⟩
  rw [body]
  exact .cons .label (.cons .sequence (.cons .sequence (.cons .skipSequence
    (.cons (.assign (.local lookup) (.cast .constLong rfl) rfl assign) (.cons .skipSequence
    (.cons .sequence (.cons .skipSequence (.cons (.returnSome readBack
      (by rw [result]; rfl) freed) (.refl _)))))))))

private abbrev sourceId := LP64ClightContext.sourceIdentifier

/-- Resolving the original unsuffixed C symbol in the generated global environment reaches this
internal function, not the boxed wrapper or a separately defined once-reading function. -/
theorem sizeOrClosed.certified.resolve_lp64 :
    let globals := Global.ofProgram sizeOrClosed.certified.program.input
    ((globals.findSymbol (LP64ClightContext.sourceIdentifier
      "lp_certiLean_CertiLeanTest_Certify_HeaderOnce_sizeOrClosed")).bind fun block =>
        globals.findFunction (.pointer block Offset.zero)) =
      some (.internal sizeOrClosed.certified.function) := by
  dsimp only
  kernel_rfl

/-- In the LP64 Clight program both ABI slots are present; the literal body inspects neither. -/
theorem sizeOrClosed.certified.returns_lp64 (objectArgument : Value) (word : UInt32)
    (runtime : Concrete.Runtime.Interface) (memory : Memory.State)
    (caller : Continuation (clightModel sizeOrClosed.certified.program runtime)) :
    ∃ finalMemory, Steps (clightModel sizeOrClosed.certified.program runtime)
      (Clight1FunctionEntry sizeOrClosed.certified.program runtime)
      (.calling (.internal sizeOrClosed.certified.function) [objectArgument, .int word] caller memory)
      (List.replicate 10 runtime.emptyTrace)
      (.returning (.long 4294967303) caller.callContinuation finalMemory) ∧
      memory.PreservesExistingBlocks finalMemory := by
  have params : sizeOrClosed.certified.function.parameters =
      [(sourceId "v___x0_1_", ToClight.Objects.objectPointerType sourceId),
       (sourceId "v___x1_2_", ScalarClight.uint32Type)] := by kernel_rfl
  have vars : sizeOrClosed.certified.function.variables =
      [(sourceId "v___x_3_", ScalarClight.uint64Type)] := by kernel_rfl
  apply runImmediateWord _ _ _ _ (sourceId "_start") (sourceId "v___x_3_")
  · rw [params, vars]; decide +kernel
  · rw [params]
    intro param member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .pointer _ _
    · exact .int _ _ _
  · rw [params]; rfl
  · rw [vars]; exact .head _
  · kernel_rfl
  · kernel_rfl

/-- At a terminal call boundary every return has the exact trace and word, and preserves the
blocks valid before the call. This does not restrict later execution in an enclosing caller. -/
theorem sizeOrClosed.certified.only_return_lp64 (runtime : Concrete.Runtime.Interface)
    {objectArgument : Value} {word : UInt32} {memory finalMemory : Memory.State}
    {traces : List runtime.Trace} {returned : Value}
    (run : Steps (clightModel sizeOrClosed.certified.program runtime)
      (Clight1FunctionEntry sizeOrClosed.certified.program runtime)
      (.calling (.internal sizeOrClosed.certified.function) [objectArgument, .int word] .stop memory)
      traces (.returning returned .stop finalMemory)) :
    traces = List.replicate 10 runtime.emptyTrace ∧ returned = .long 4294967303 ∧
      memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨_, exactRun, preserved⟩ := sizeOrClosed.certified.returns_lp64 objectArgument word runtime memory .stop
  have closed := CallsClosed.of_callFree (model := clightModel sizeOrClosed.certified.program runtime)
    (functionEntry := Clight1FunctionEntry sizeOrClosed.certified.program runtime)
    (function := sizeOrClosed.certified.function) (by kernel_rfl)
  obtain ⟨rfl, rfl, rfl⟩ := ExternalCallsState.steps_returning_unique
    (stepFunctional _ runtime) closed.externalCallsClosed (fun h => False.elim h)
    (.internal (.calling rfl (Continuation.IsCall.callsWithinTo_self trivial))) run exactRun
  exact ⟨rfl, rfl, preserved⟩

/-- The source `USize` has the returned 64-bit representation when Lean also uses 64-bit words. -/
theorem sizeOrClosed_toUInt64_lp64 (width : System.Platform.numBits = 64)
    (opt : Option UInt32) (word : UInt32) : (sizeOrClosed opt word).toUInt64 = 4294967303 := by
  rw [sizeOrClosed_word, USize.toUInt64_ofNat' (by rw [USize.size_eq_two_pow, width]; decide)]
  rfl

end CertiLeanTest.Certify.HeaderOnce

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sizeOrClosed.certified.resolve_lp64 sizeOrClosed.certified.returns_lp64
  sizeOrClosed.certified.only_return_lp64 sizeOrClosed_toUInt64_lp64
