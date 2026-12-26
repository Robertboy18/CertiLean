/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.KeepsReady
import CertiLean.EndToEnd.Closing.Closure.ReachedScalars
import CertiLean.EndToEnd.Closing.Closure.ReachedSteps
import CertiLean.EndToEnd.Closing.InitialLayoutReached

section

/-!
# A case whose arms return a parameter or are unreachable keeps worklists ready

The declaration `picker` takes a flag and a payload and cases on the flag: its `false` arm is
unreachable and its `true` arm returns the payload. Its body keeps worklists ready with released
closures (`BodyKeepsReady.cases` over `BodyKeepsReady.unreachable` and
`BodyKeepsReady.returnedOwned`; the flag leaves the worklist), so its body runs keep worklists
ready in the model of every primitives (`RunCallTarget.bodyRuns_keepsReadyWith`) and in the closed
model of the module `[picker]` over primitives whose calls keep worklists ready
(`RunCallTarget.bodyRuns_keepsReadyClosed`). The same case after a projection of a field of the
flag and an erased binding keeps worklists ready too (`BodyKeepsReady.letObjectProjection`,
`BodyKeepsReady.letErased`). A case whose `true` arm jumps with the payload to a join point that
returns its parameter keeps worklists ready too (`ReadyBody.keepsReady`), and the checker
`readyBodyCheck` accepts it and the projection example (`readyBodyCheck_keepsReady`).
-/

namespace CertiLeanTest.Closure.ClosureKeepsReady

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The flag parameter of `picker`. -/
def pickFlagParam : Param .impure where
  fvarId := ⟨`flag⟩
  binderName := `flag
  type := default
  borrow := false

/-- The payload parameter of `picker`. -/
def pickPayloadParam : Param .impure where
  fvarId := ⟨`payload⟩
  binderName := `payload
  type := default
  borrow := false

/-- A case on the flag: the `false` arm is unreachable, the `true` arm returns the payload. -/
def pickPayload : Code .impure :=
  .cases ⟨`Bool, default, pickFlagParam.fvarId,
    #[.ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.unreach default),
      .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩ (.return pickPayloadParam.fvarId)]⟩

/-- A declaration whose body is `pickPayload`. -/
def picker : Decl .impure where
  name := `picker
  levelParams := []
  type := default
  params := #[pickFlagParam, pickPayloadParam]
  value := .code pickPayload
  inlineAttr? := none

/-- The body of `picker` keeps worklists ready with released closures, at every primitives: every
arm does on its parameters. -/
theorem pickPayload_keepsReady (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickPayload :=
  BodyKeepsReady.cases fun alternative member => by
    simp only [Cases.alts, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact BodyKeepsReady.unreachable _
    · exact BodyKeepsReady.returnedOwned (List.mem_cons.2 (.inr (List.mem_singleton_self _)))

/-- The body runs of `picker` keep worklists ready with released closures: an instance of
`RunCallTarget.bodyRuns_keepsReadyWith`. For every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    CallsKeepReady (RunCallTarget.bodyRuns primitives picker pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyWith (pickPayload_keepsReady primitives) (by decide)

/-- In the closed model of the module `[picker]` over primitives whose calls keep worklists ready,
the body runs of `picker` keep worklists ready (`RunCallTarget.bodyRuns_keepsReadyClosed`). For
every such primitives and table of arities. -/
example (primitives : CertiLean.Runtime.Primitives) (globals : CertiLean.GlobalInfo)
    (base : CallsKeepReady primitives.call) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals [picker]) picker
      pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyClosed base
    (fun _ _ declaration member body value => by
      rw [List.mem_singleton] at member
      subst member
      injection value with same
      subst same
      exact pickPayload_keepsReady _)
    (fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      decide)
    (List.mem_singleton_self picker) rfl

/-- The case `pickPayload` after a projection of the first field of the flag and an erased
binding. -/
def projectThenPick : Code .impure :=
  .let ⟨⟨`field⟩, `field, default, .oproj 0 pickFlagParam.fvarId⟩
    (.let ⟨⟨`ignored⟩, `ignored, default, .erased⟩ pickPayload)

/-- `projectThenPick` keeps worklists ready on the parameters of `picker`, at every primitives: the
projection and the erased binding keep the state and bind neither parameter. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) projectThenPick :=
  .letObjectProjection (by decide) rfl
    (.letErased (by decide) rfl (pickPayload_keepsReady primitives))

/-- The parameter of the join point of `pickThroughJoin`. -/
def joinedParam : Param .impure where
  fvarId := ⟨`joined⟩
  binderName := `joined
  type := default
  borrow := false

/-- A join point that returns its parameter, then a case on the flag: the `false` arm is
unreachable, the `true` arm jumps to the join point with the payload. -/
def pickThroughJoin : Code .impure :=
  .jp ⟨⟨`join⟩, `join, #[joinedParam], default, .return joinedParam.fvarId⟩
    (.cases ⟨`Bool, default, pickFlagParam.fvarId,
      #[.ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.unreach default),
        .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩ (.jmp ⟨`join⟩ #[.fvar pickPayloadParam.fvarId])]⟩)

/-- `pickThroughJoin` keeps worklists ready on the parameters of `picker`, at every primitives: it
is in `ReadyBody` (the join point returns its own parameter, the jump passes a parameter). -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickThroughJoin :=
  ReadyBody.keepsReady (.joinPoint (by decide) (.returned (List.mem_singleton_self _))
    (.cases fun alternative member => by
      simp only [Cases.alts, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact .unreachable _
      · exact .jump [pickPayloadParam.fvarId] rfl fun _ passed => by
          rw [List.mem_singleton] at passed
          subst passed
          exact List.mem_cons.2 (.inr (List.mem_singleton_self _))))

/-- `readyBodyCheck` accepts `pickThroughJoin` on the parameters of `picker`. -/
theorem pickThroughJoin_checked :
    readyBodyCheck 4 (picker.params.toList.map Param.fvarId) pickThroughJoin = true := by
  decide

/-- The checked `pickThroughJoin` keeps worklists ready (`readyBodyCheck_keepsReady`), at every
primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickThroughJoin :=
  readyBodyCheck_keepsReady pickThroughJoin_checked

/-- `readyBodyCheck` accepts `projectThenPick` (a field projection and an erased binding before the
case), so it keeps worklists ready at every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) projectThenPick :=
  readyBodyCheck_keepsReady (fuel := 4) (by decide)

/-- `readyBodyCheck` rejects a jump whose argument is no parameter. -/
example : readyBodyCheck 4 (picker.params.toList.map Param.fvarId)
    (.jmp ⟨`join⟩ #[.fvar ⟨`other⟩]) = false := by
  decide

/-- `readyBodyCheck` accepts the body of `picker`, so the body runs of `picker` in the closed model
of `[picker]` keep worklists ready (`RunCallTarget.bodyRuns_keepsReadyChecked`), over primitives
whose calls do. For every such primitives and table of arities. -/
example (primitives : CertiLean.Runtime.Primitives) (globals : CertiLean.GlobalInfo)
    (base : CallsKeepReady primitives.call) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals [picker]) picker
      pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyChecked base 4
    (fun declaration member body value => by
      rw [List.mem_singleton] at member
      subst member
      injection value with same
      subst same
      decide)
    (fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      decide)
    (List.mem_singleton_self picker) rfl

/-- `readyBodyCheck` accepts a sharedness test of the flag before `pickPayload`, so it keeps
worklists ready at every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId)
      (.let ⟨⟨`shared⟩, `shared, default, .isShared pickFlagParam.fvarId⟩ pickPayload) :=
  readyBodyCheck_keepsReady (fuel := 4) (by decide)

end CertiLeanTest.Closure.ClosureKeepsReady

end

section

/-!
# Closure claims at scalar arguments

The premise of `ClosureEntryReached.argumentsReady_of_scalars` holds at arguments that name no
heap object, and the closure-owned claim at reached memories gives its run at such kept arguments
without `ArgumentsReady` (`ClosureReachedRun.of_scalars`); a claim whose selector keeps no
parameter is stated without that premise (`ModuleEntryClosureOwnedReachedRefines.unkept`).
-/

namespace CertiLeanTest.Closure.ClosureReachedScalars

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Tagged arguments name no heap object, so the premise of the scalar corollaries holds. -/
example : ∀ value ∈ ([.tagged 0, .tagged 7] : List CertiLean.Runtime.Value),
    ∀ address, value ≠ .heap address := by
  intro value member address
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp

/-- No argument names a heap object: the premise holds with no arguments at all. -/
example : ∀ value ∈ ([] : List CertiLean.Runtime.Value), ∀ address,
    value ≠ .heap address := by
  simp

/-- At scalar arguments every reached source state meets `ArgumentsReady`, for both values of
`closures`. -/
example {program code allocation memory} {state : CertiLean.Runtime.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    CertiLean.Runtime.ArgumentsReady [.tagged 0, .tagged 7] state true ∧
      CertiLean.Runtime.ArgumentsReady [.tagged 0, .tagged 7] state false := by
  have scalars : ∀ value ∈ ([.tagged 0, .tagged 7] : List CertiLean.Runtime.Value),
      ∀ address, value ≠ .heap address := by
    intro value member address
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp
  exact ⟨reached.argumentsReady_of_scalars scalars, reached.argumentsReady_of_scalars scalars⟩

/-- The closure-owned claim at reached memories runs at kept arguments that name no heap object
with no `ArgumentsReady` premise. -/
example {program runtime projectionIds globals P function declaration body code keep tagged shared
      room closures applyClosure}
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure)
    (arguments : List CertiLean.Runtime.Value) (state entryState bodyState)
    (result : CertiLean.Runtime.Value)
    (scalars : ∀ value ∈ keptArguments keep declaration.params.toList arguments,
      ∀ address, value ≠ .heap address) discriminants sharedValues typed bound execution :=
  ClosureReachedRun.of_scalars scalars fun ready =>
    refines.2 arguments state entryState result bodyState ready discriminants sharedValues typed
      bound execution

/-- The premise `none` of the claims keeping no parameter holds, by `rfl`, at the selector that
certify builds from no kept names. -/
example : ∀ param : Lean.Compiler.LCNF.Param .impure,
    List.elem param.fvarId.name ([] : List Lean.Name) = false :=
  fun _ => rfl

/-- A closure-owned claim at reached memories whose selector keeps no parameter gives the claim
without `ArgumentsReady` (`ModuleEntryClosureOwnedUnkeptRefines`). -/
example {program runtime projectionIds globals P function declaration body code tagged shared
      room closures applyClosure}
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code (fun param => List.elem param.fvarId.name []) tagged shared
      room closures applyClosure) :
    ModuleEntryClosureOwnedUnkeptRefines program runtime projectionIds globals P function
      declaration body code (fun param => List.elem param.fvarId.name []) tagged shared room
      closures applyClosure :=
  refines.unkept fun _ => rfl

end CertiLeanTest.Closure.ClosureReachedScalars

end

section

/-!
# A constructor object, then a closure, then a call at a reached memory

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes) and then the emitted `lean_alloc_closure`
of a function that the code map points to, with no fixed argument, reach a memory
(`ClosureEntryReached.exists_construct`, `ClosureEntryReached.exists_place`), and a closure claim
at reached memories (`ClosureReachedRun`) runs its call from that memory. The example is for every
closing input, code map and called function without parameters.
-/

namespace CertiLeanTest.Closure.ClosureReachedSteps

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object and the closure, then the call of a closure claim at reached memories
from the memory they reach. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset)
    {runtime : Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : Clight.Function} (noParameters : callee.parameters = [])
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {finalOf : CertiLean.Runtime.State → CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : ∀ state, ClosureReachedRun input.program runtime projectionIds code callee resultTyped
      [] state (finalOf state) result)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
    (continuation : ClightSemantics.Continuation (clightModel input.program runtime))
    (temporary : Clight.Ident) :
    ∃ (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
      (memory : Memory.State),
      ClosureEntryReached input.program code allocation.extend.extend
        (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
          scalarPair []).1.allocateClosure function 1 []).1 memory ∧
      ∃ resultValue finalMemory traces,
        ClightSemantics.Steps (clightModel input.program runtime)
          (Clight1FunctionEntry input.program runtime)
          (.calling (.internal callee) []
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ := (ClosureEntryReached.initial (code := code) initialized world)
    |>.exists_construct (info := scalarPair) (fields := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨memory, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) (by decide) (by decide) codePointer rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨resultValue, finalMemory, _, traces, steps, -⟩ :=
    run _ _ memory [] placed .nil (by rw [noParameters]; exact .nil) caller callerLocals
      callerTemps continuation temporary
  exact ⟨allocation, objects, memory, placed, resultValue, finalMemory, traces, steps⟩

end CertiLeanTest.Closure.ClosureReachedSteps

end

section

/-!
# Two owned objects held as roots from the initial memory

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes) and then the emitted `lean_alloc_closure`
of a function that the code map points to, with no fixed argument, reach a memory with both fresh
objects held as roots (`ClosureRootsReached.exists_construct`, `ClosureRootsReached.exists_place`),
and the two objects are ready arguments of a call there (`ClosureRootsReached.argumentsReady`,
with closures in the release cascade). So a closure claim at roots (`ClosureRootsRun`) applies at
kept arguments that name heap objects. The example is for every closing input, code map and
function.

The same two objects are the layout of the argument trees `[.ctor scalarPair [], .closure function
1 []]` from the initial memory (`InitialLayout`): their values are ready arguments
(`InitialLayout.argumentsReady`, with closures in the release cascade) and a memory is reached
with the source state of that layout (`InitialLayout.exists_reached`, as the two trees build), so
the last part of a closure claim at roots (`ModuleEntryClosureOwnedRootsRefines`) applies at those
kept arguments. The example is for every closing input, code map and function.

A list cell tree `[.ctor cell [.tagged 3, .tagged 0]]` laid out from the initial memory gives the
argument of a parameter with the spine at position 1 a spine value (`InitialLayout.parametersSpines`
at `ParametersSpineTrees`), for every closing input and parameter; a closure tree is no spine tree.
-/

namespace CertiLeanTest.Closure.ClosureRootsReached

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object, then the closure: both are held as roots and are ready arguments. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset) :
    ∃ (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
      (memory : Memory.State),
      ClosureRootsReached input.program code true allocation.extend.extend
          (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.allocateClosure function 1 []).1 memory
          [.heap ((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.next,
            .heap (GroundStatics.initialSourceOf allocation.sourceNext objects).next] ∧
        CertiLean.Runtime.ArgumentsReady
          [.heap ((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.next,
            .heap (GroundStatics.initialSourceOf allocation.sourceNext objects).next]
          (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
            scalarPair []).1.allocateClosure function 1 []).1 true := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ :=
    (ClosureRootsReached.reached (closures := true)
      (ClosureEntryReached.initial (code := code) initialized world))
    |>.exists_construct (info := scalarPair) (fields := []) (rest := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨memory, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) rfl (by decide) (by decide) codePointer rfl
    (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  exact ⟨allocation, objects, memory, placed, placed.argumentsReady⟩

/-- The layout of a constructor tree and a closure tree from the initial memory: its values are
ready arguments, and a memory is reached with its source state. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset) :
    ∃ state values, InitialLayout input.program
        [.ctor scalarPair [], .closure function 1 []] state values ∧
      CertiLean.Runtime.ArgumentsReady values state true ∧
      ∃ allocation memory, ClosureEntryReached input.program code allocation state memory := by
  obtain ⟨initialMemory, initialized, address, allocation, objects, world⟩ :=
    input.emptyInitialWorld
  have layout : InitialLayout input.program [.ctor scalarPair [], .closure function 1 []] _ _ :=
    ⟨initialMemory, address, allocation, objects, initialized, world, rfl⟩
  refine ⟨_, _, layout, layout.argumentsReady ?_, ?_⟩
  · intro tree member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .ctor _ _ fun _ none => nomatch none
    · exact .closure _ _ _ rfl (by decide) fun _ none => nomatch none
  have builds : ∀ tree ∈ [.ctor scalarPair [], .closure function 1 []],
      CertiLean.Runtime.ArgumentTree.Builds code true tree := by
    intro tree member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .ctor _ _ (by unfold CertiLean.CtorReady; decide) rfl fun _ none => nomatch none
    · exact .closure _ _ _ rfl (by decide) (by decide) _ _ codePointer fun _ none => nomatch none
  obtain ⟨allocation, memory, reached⟩ := layout.exists_reached builds
  exact ⟨allocation, memory, reached.entry⟩

/-- A constructor with two object fields, the second at position 1 (a list cell). -/
def cell : Lean.Compiler.LCNF.CtorInfo :=
  { name := `cell, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The layout of a list cell tree whose tail is a boxed scalar, from the initial memory: the
argument of a parameter with the spine at position 1 is that cell, a spine value at the state after
the layout (`InitialLayout.parametersSpines`). -/
example (input : Closing.Input) (parameter : Lean.Compiler.LCNF.Param .impure) :
    ∃ state values, InitialLayout input.program [.ctor cell [.tagged 3, .tagged 0]] state values ∧
      ParametersSpines [(parameter.fvarId, [1])] state [parameter] values := by
  obtain ⟨initialMemory, initialized, address, allocation, objects, world⟩ :=
    input.emptyInitialWorld
  have layout : InitialLayout input.program [.ctor cell [.tagged 3, .tagged 0]] _ _ :=
    ⟨initialMemory, address, allocation, objects, initialized, world, rfl⟩
  refine ⟨_, _, layout, layout.parametersSpines fun other argument member indices spine => ?_⟩
  simp only [CertiLean.Runtime.ArgumentTree.layoutAll, List.zip_cons_cons, List.zip_nil_right,
    List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  simp only [List.mem_singleton, Prod.mk.injEq] at spine
  obtain ⟨-, rfl⟩ := spine
  refine ⟨0, _, rfl, rfl, .ctor _ _ fun index member tree found => ?_⟩
  simp only [List.mem_singleton] at member
  subst member
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
  subst found
  exact .tagged 0 (by decide)

/-- A closure tree is no spine tree: the argument of a spine parameter is built from constructor
objects and boxed scalars only. -/
example (function : Name) :
    ¬ (CertiLean.Runtime.ArgumentTree.closure function 1 []).Spine [1] :=
  fun spine => nomatch spine

end CertiLeanTest.Closure.ClosureRootsReached

end
