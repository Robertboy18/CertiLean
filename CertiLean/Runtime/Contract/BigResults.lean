/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedDrops
import CertiLean.Runtime.Contract.TaggedBoxDrops

/-!
# The calls whose results are big numbers

A body with checked drops may drop, or pass to a call, a local that a call of a declaration of
its own module binds. This module proves, for every program, state and run (not one example),
that such a call returns a big number at every heap address of its result when the body of the
callee does:

* `BigLet.of_resultsBig`: a full application of a name whose calls return big numbers from big
  arguments, on locals of `drops`, is a `BigLet` for `drops`;
* `countedReturnIds`: the locals that a body of the contract route with count steps returns;
* `CertiLean.Exec.countedResultBig`: a run of a body that passes
  `ContractLine.checkCountedWith`, whose `let`s are `BigLet`s for `drops` and whose returned
  locals are in `drops`, from a state below its heap frontier with `State.DropsBig drops`, ends
  below its heap frontier with a big number at every heap address of its result;
* `bigResultBody P names`: the test of the bodies of the declarations of `names`: the shape of
  `ContractLine.checkCountedWith`, and at each `let` a destination that the body neither drops,
  passes to a call nor returns, a value of `CertiLean.Runtime.bigLetValue P`, or a call of a
  name of `names`;
* `bigResult_closedCall`: when every declaration of `P` named in `names` passes
  `bigResultBody P names`, every closed call of `P` of a name of `names` over the modeled
  externs, from a state below its heap frontier on big arguments, returns a big number at every
  heap address of its result (`Source.closedCall_induction`);
* `bigResult_closedCallWith`, `bigLets_of_results`: the same over every call table whose calls
  return and keep big numbers (such as the source primitives with the calls of the table of the
  exported `Nat` runtime functions), and the `let`s of such bodies are `BigLet`s;
* `countedBigLetsModuleWithBoxes`, `bigLets_of_resultsWithBoxes`: the same test and `let`s when a
  `let` may also box a UInt8, UInt16 or UInt32 (`taggedBoxLetValue`), under the actual
  `BoxingRefinement` (`BigLet.of_taggedBox`); a module that passes `countedBigLetsModule` passes
  `countedBigLetsModuleWithBoxes` (`countedBigLetsModuleWithBoxes_of_countedBigLetsModule`);
* `MpzGhost.Framed.countedDropsCallsRefineOn`: the closed calls of a module with checked drops
  over the source primitives refine from the calls of `countedBigArguments P` (arguments that
  are big numbers at the locals that the body of the callee drops or passes to a call of `P`),
  when each `let` of each body is fresh, a `bigLetValue`, or a call of a declaration whose body
  passes `bigResultBody`.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- **A call whose results are big numbers under a precondition is a `BigLet`.** Under a call
relation `R` whose calls of the names of `names` from a state below its heap frontier under a
precondition `pre` return a big number at every heap address of their result (`results`), a `let`
of a full application of a name of `names` whose argument values satisfy `pre` in every state with
`State.DropsBig drops` (`entered`) is a `BigLet` for `drops`. -/
theorem BigLet.of_results {primitives : Primitives} {names : List Name}
    {pre : Name → List Value → State → Prop} {R : Source.CallRel (model primitives)}
    (results :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        name ∈ names → State.HeapBelowNext state → pre name arguments state →
          ∀ ⦃address : Address⦄, result = .heap address → State.BigAt finalState address)
    {drops : List FVarId} {declaration : LetDecl .impure} {name : Name}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap name arguments)
    (named : name ∈ names)
    (entered :
      ∀ ⦃state : State⦄ ⦃values : List Value⦄, State.DropsBig state drops →
        EvalArgs (model { primitives with call := R }) state arguments.toList values →
          pre name values state) :
    BigLet { primitives with call := R } drops declaration := by
  have main : ∀ {state evaluatedState : (model { primitives with call := R }).State}
      {type : Expr} {value : (model { primitives with call := R }).Value},
      State.HeapBelowNext state ∧ State.DropsBig state drops →
        EvalLet (model { primitives with call := R }) state type (.fap name arguments)
          evaluatedState value →
          ∀ {address : Address}, value = .heap address → State.BigAt evaluatedState address := by
    intro state evaluatedState type value holds evaluation address heap
    cases evaluation with
    | fullApply evaluatedArguments called =>
        exact results _ _ _ _ _ called named holds.1 (entered holds.2 evaluatedArguments) heap
  intro _ _ _ _ _ _ holds evaluation _ _ heap
  rw [value_eq] at evaluation
  exact main holds evaluation heap

/-- **A call whose results are big numbers is a `BigLet`.** Under a call relation `R` whose calls
of the names of `names` from a state below its heap frontier on `State.BigValues` arguments
return a big number at every heap address of their result (`results`), a `let` of a full
application of a name of `names` on locals of `drops` is a `BigLet` for `drops`: its arguments
are `State.BigValues` (`State.DropsBig.evalArgs`; `BigLet.of_results`). -/
theorem BigLet.of_resultsBig {primitives : Primitives} {names : List Name}
    {R : Source.CallRel (model primitives)}
    (results :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        name ∈ names → State.HeapBelowNext state → State.BigValues state arguments →
          ∀ ⦃address : Address⦄, result = .heap address → State.BigAt finalState address)
    {drops : List FVarId} {declaration : LetDecl .impure} {name : Name}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap name arguments)
    (named : name ∈ names)
    (passed : ∀ ⦃fvarId : FVarId⦄, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ drops) :
    BigLet { primitives with call := R } drops declaration :=
  BigLet.of_results (pre := fun _ arguments state => State.BigValues state arguments) results
    value_eq named fun _ _ big evaluated => big.evalArgs passed evaluated

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF

mutual

/-- `countedReturnIds code`: the locals that the `return`s of a body of the contract route with
count steps return, in order: those of its straight line of `let`s, count steps and scalar
setters, and those of the arms of its `cases` blocks. -/
def countedReturnIds : Code .impure → List FVarId
  | .return fvarId => [fvarId]
  | .let _ next | .inc _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _
  | .dec _ _ _ _ _ next _ => countedReturnIds next
  | .cases (.mk _ _ _ ⟨alternatives⟩) => countedReturnIdsList alternatives
  | _ => []

/-- `countedReturnIdsList alternatives`: `countedReturnIds` of the arms of `alternatives`, in
order. -/
def countedReturnIdsList : List (Alt .impure) → List FVarId
  | [] => []
  | .alt _ _ code _ :: alternatives => countedReturnIds code ++ countedReturnIdsList alternatives
  | .ctorAlt _ code _ :: alternatives => countedReturnIds code ++ countedReturnIdsList alternatives
  | .default code :: alternatives => countedReturnIds code ++ countedReturnIdsList alternatives

end

/-- The returned locals of the arm of an alternative of a list are among those of the list
(`countedReturnIdsList`). -/
theorem mem_countedReturnIdsList :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure} {fvarId : FVarId},
      alternative ∈ alternatives → fvarId ∈ countedReturnIds alternative.getCode →
        fvarId ∈ countedReturnIdsList alternatives
  | [], _, _, member, _ => nomatch member
  | head :: tail, alternative, _, member, found => by
      rcases List.mem_cons.1 member with rfl | inTail
      · cases alternative <;> exact List.mem_append_left _ found
      · cases head <;> exact List.mem_append_right _ (mem_countedReturnIdsList inTail found)

mutual

/-- A body that passes `ContractLine.checkCountedWith` has no `del` and no `oset`
(`CertiLean.DelFree`, `CertiLean.SetFree`): the test takes no `del`, no object field write, no
join point and no local function, and the arms of its `cases` blocks pass it. -/
theorem ContractLine.checkCountedWith_free {drops : Bool} {excluded : List Name}
    {checked : List (Decl .impure)} :
    ∀ {code : Code .impure}, ContractLine.checkCountedWith drops excluded checked code = true →
      CertiLean.DelFree code ∧ CertiLean.SetFree code
  | .return _, _ => ⟨.return, .return⟩
  | .unreach _, _ => ⟨.unreach, .unreach⟩
  | .let _ _, line => by
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have free := ContractLine.checkCountedWith_free line.2
      exact ⟨.let free.1, .let free.2⟩
  | .inc .., line => by
      simp only [ContractLine.checkCountedWith] at line
      have free := ContractLine.checkCountedWith_free line
      exact ⟨.inc free.1, .inc free.2⟩
  | .sset .., line => by
      simp only [ContractLine.checkCountedWith] at line
      have free := ContractLine.checkCountedWith_free line
      exact ⟨.sset free.1, .sset free.2⟩
  | .uset .., line => by
      simp only [ContractLine.checkCountedWith] at line
      have free := ContractLine.checkCountedWith_free line
      exact ⟨.uset free.1, .uset free.2⟩
  | .dec .., line => by
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have free := ContractLine.checkCountedWith_free line.2
      exact ⟨.dec free.1, .dec free.2⟩
  | .cases (.mk _ _ _ ⟨_⟩), line => by
      simp only [ContractLine.checkCountedWith] at line
      have free := ContractLine.checkCountedWithAlternativeList_free line
      exact ⟨.cases fun alternative member => (free alternative member).1,
        .cases fun alternative member => (free alternative member).2⟩
  | .fun .., line | .jp .., line | .jmp .., line | .oset .., line | .setTag .., line
  | .del .., line => by
      simp [ContractLine.checkCountedWith] at line

/-- The arm of every alternative of a list that passes
`ContractLine.checkCountedWithAlternativeList` has no `del` and no `oset`. -/
theorem ContractLine.checkCountedWithAlternativeList_free {drops : Bool}
    {excluded : List Name} {checked : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkCountedWithAlternativeList drops excluded checked alternatives = true →
        ∀ alternative ∈ alternatives,
          CertiLean.DelFree alternative.getCode ∧ CertiLean.SetFree alternative.getCode
  | [], _ => fun _ member => nomatch member
  | .alt _ _ code _ :: _, line => by
      simp only [ContractLine.checkCountedWithAlternativeList,
        ContractLine.checkCountedWithAlternative, Bool.and_eq_true] at line
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · exact ContractLine.checkCountedWith_free (code := code) line.1
      · exact ContractLine.checkCountedWithAlternativeList_free line.2 alternative member
  | .ctorAlt _ code _ :: _, line => by
      simp only [ContractLine.checkCountedWithAlternativeList,
        ContractLine.checkCountedWithAlternative, Bool.and_eq_true] at line
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · exact ContractLine.checkCountedWith_free (code := code) line.1
      · exact ContractLine.checkCountedWithAlternativeList_free line.2 alternative member
  | .default code :: _, line => by
      simp only [ContractLine.checkCountedWithAlternativeList,
        ContractLine.checkCountedWithAlternative, Bool.and_eq_true] at line
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · exact ContractLine.checkCountedWith_free (code := code) line.1
      · exact ContractLine.checkCountedWithAlternativeList_free line.2 alternative member

end

/-- A body that passes `ContractLine.checkCountedWith` has no `del` (`CertiLean.DelFree`;
`ContractLine.checkCountedWith_free`). -/
theorem ContractLine.checkCountedWith_delFree {drops : Bool} {excluded : List Name}
    {checked : List (Decl .impure)} :
    ∀ {code : Code .impure}, ContractLine.checkCountedWith drops excluded checked code = true →
      CertiLean.DelFree code :=
  fun line => (ContractLine.checkCountedWith_free line).1

/-- The arm of every alternative of a list that passes
`ContractLine.checkCountedWithAlternativeList` has no `del`
(`ContractLine.checkCountedWithAlternativeList_free`). -/
theorem ContractLine.checkCountedWithAlternativeList_delFree {drops : Bool}
    {excluded : List Name} {checked : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkCountedWithAlternativeList drops excluded checked alternatives = true →
        ∀ alternative ∈ alternatives, CertiLean.DelFree alternative.getCode :=
  fun line alternative member =>
    (ContractLine.checkCountedWithAlternativeList_free line alternative member).1

/-- The arm that a `cases` block of a body that passes `ContractLine.checkCountedWith` selects
passes it too, and its `let`s and returned locals are among those of the block. -/
theorem ContractLine.checkCountedWith_selectAlt {drops : Bool} {excluded : List Name}
    {checked : List (Decl .impure)} {cases : Cases .impure} {tag : Nat} {body : Code .impure}
    (line : ContractLine.checkCountedWith drops excluded checked (.cases cases) = true)
    (selection : selectAlt? tag cases.alts.toList = some body) :
    ContractLine.checkCountedWith drops excluded checked body = true ∧
      (∀ declaration ∈ ContractLine.countedLets body,
        declaration ∈ ContractLine.countedLets (.cases cases)) ∧
      ∀ fvarId ∈ countedReturnIds body, fvarId ∈ countedReturnIds (.cases cases) := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
  simp only [ContractLine.checkCountedWith] at line
  exact ⟨ContractLine.checkCountedWith_of_alternativeList line alternative member,
    fun _ found => ContractLine.countedLets_of_mem_alternatives member found,
    fun _ found => mem_countedReturnIdsList member found⟩

/-- **A body with big `let`s and big returned locals returns big numbers.** Over primitives that
keep the big numbers (`primitivesKeep`), a run of a body that passes
`ContractLine.checkCountedWith` (`line`), whose `let`s are `BigLet`s for `drops` (`lets`) and
whose returned locals are in `drops` (`returns`), from a state below its heap frontier with
`State.DropsBig drops`, returns in a state below its heap frontier with a big number at every
heap address of its result: every step keeps the heap below its frontier and
`State.DropsBig drops` (`State.DropsBig.letPreserves_bigLet`, `State.KeepsBigBelow.dropsBig`),
and a returned local of `drops` reads a big number. -/
theorem _root_.CertiLean.Exec.countedResultBig {primitives : CertiLean.Runtime.Primitives}
    (primitivesKeep : primitives.KeepsBig) {drops : List FVarId} {flag : Bool}
    {excluded : List Name} {checked : List (Decl .impure)} {joins : JoinEnv}
    {state : (CertiLean.Runtime.model primitives).State} {code : Code .impure}
    {result : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code result) :
    ContractLine.checkCountedWith flag excluded checked code = true →
      (∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.BigLet primitives drops declaration) →
      (∀ fvarId ∈ countedReturnIds code, fvarId ∈ drops) →
      CertiLean.Runtime.State.HeapBelowNext state ∧
        CertiLean.Runtime.State.DropsBig state drops →
      ∀ ⦃value : CertiLean.Runtime.Value⦄ ⦃finalState : CertiLean.Runtime.State⦄,
        result = .returned value finalState →
          CertiLean.Runtime.State.HeapBelowNext finalState ∧
            ∀ ⦃address : CertiLean.Runtime.Address⦄, value = .heap address →
              CertiLean.Runtime.State.BigAt finalState address := by
  induction execution with
  | letStep evaluated _ next =>
      intro line lets returns holds
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      exact next line.2 lets.2 returns
        (CertiLean.Runtime.State.DropsBig.letPreserves_bigLet primitivesKeep lets.1 _ _ _ holds
          evaluated)
  | cases _ _ selection _ body =>
      intro line lets returns holds
      obtain ⟨line, letsAmong, returnsAmong⟩ :=
        ContractLine.checkCountedWith_selectAlt line selection
      exact body line (fun declaration found => lets declaration (letsAmong declaration found))
        (fun fvarId found => returns fvarId (returnsAmong fvarId found)) holds
  | «return» read =>
      intro _ _ returns holds _ _ same
      cases same
      refine ⟨holds.1, fun address heap => ?_⟩
      subst heap
      exact holds.2 (returns _ (by simp [countedReturnIds])) read
  | unreachable =>
      intro _ _ _ _ _ _ same
      cases same
  | usizeSet _ _ set _ next =>
      intro line lets returns holds
      simp only [ContractLine.checkCountedWith] at line
      exact next line lets returns
        ((CertiLean.Runtime.USizeSet.keepsBigBelow set).dropsBig holds)
  | scalarSet _ _ set _ next =>
      intro line lets returns holds
      simp only [ContractLine.checkCountedWith] at line
      exact next line lets returns
        ((CertiLean.Runtime.ScalarSet.keepsBigBelow set).dropsBig holds)
  | increment _ step _ next =>
      intro line lets returns holds
      simp only [ContractLine.checkCountedWith] at line
      exact next line lets returns
        ((CertiLean.Runtime.Increment.keepsBigBelow step).dropsBig holds)
  | decrement _ step _ next =>
      intro line lets returns holds
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact next line.2 lets returns ((primitivesKeep.decrement step).dropsBig holds)
  | joinPoint | jump | objectSet | setTag | delete =>
      intro line
      simp [ContractLine.checkCountedWith] at line

/-- `bigResultBody P names code`: the test of the bodies of the declarations of `names` in a
module `P` (`bigResult_closedCall`): `code` passes `ContractLine.checkCountedWith true [] []`
(every full application, of a declaration of `P` too), and each of its `let`s passes
`countedBigLets P names` at the locals that it drops (`countedDecIds`), passes to a call of a
declaration of `P` (`countedCallIds P`) or returns (`countedReturnIds`). -/
def bigResultBody (P : List (Decl .impure)) (names : List Name) (code : Code .impure) : Bool :=
  ContractLine.checkCountedWith true [] [] code &&
    countedBigLets P names (countedDecIds code ++ countedCallIds P code ++ countedReturnIds code)
      code

/--
**The calls of the declarations whose bodies return big numbers return big numbers, at every
precondition of their calls.**

For primitives whose literals are those of the source model (`literal_eq`) and that keep the big
numbers (`primitivesKeep`), a call table `prim` whose calls keep the big numbers (`primKeep`) and
return big numbers from a state below its heap frontier at the names of `plain` (`callsBig`), a
module `P` without `del` (`free`), names `names` of `plain` (`namesPlain`), lists of locals
`ids code` and a precondition `pre` of the calls: when the body `code` of each declaration of `P`
named in `names` passes `ContractLine.checkCountedWith true [] []` and `countedBigLets P names` at
the locals `countedDecIds code ++ ids code ++ countedReturnIds code` (`bodies`), each of its
`let`s with a destination among those locals calls only a name of `plain` (`plainLets`), its calls
satisfy `pre` in every state with `State.DropsBig` at those locals (`calls`, `CallArgumentsPre`),
and arguments under `pre` at its name are `State.BigParams` at those locals
(`entries`), every closed call of `P` over `prim` (`Source.closedCall`) of a name of `names` from a
state below its heap frontier under `pre` returns a big number at every heap address of its
result. By `Source.closedCall_induction`: a call of `prim` is `callsBig`; a call of a declaration
of `P` binds its parameters (`State.DropsBig.of_enter_bindParams`) and runs a body whose `let`s
are `BigLet`s (`BigLet.of_fresh`, `BigLet.of_bigCalls`, and `BigLet.of_results` at the inner
calls) and whose returned locals are big (`CertiLean.Exec.countedResultBig`). It holds for every
program.
-/
theorem bigResult_closedCallOn {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    {plain : Name → Prop}
    (callsBig :
      ∀ ⦃name : Name⦄, plain name → ∀ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name} (namesPlain : ∀ name ∈ names, plain name) {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bodies : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      ContractLine.checkCountedWith true [] [] body = true ∧
        countedBigLets P names (countedDecIds body ++ ids body ++ countedReturnIds body) body =
          true)
    (plainLets : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      ∀ declaration ∈ ContractLine.countedLets body,
        (∀ objectId ∈ countedDecIds body ++ ids body ++ countedReturnIds body,
            objectId.name ≠ declaration.fvarId.name) ∨
          ∀ callee arguments, declaration.value = .fap callee arguments → plain callee)
    (calls : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      CallArgumentsPre pre (countedDecIds body ++ ids body ++ countedReturnIds body) body)
    (entries : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      ∀ ⦃values : List CertiLean.Runtime.Value⦄ ⦃state : CertiLean.Runtime.State⦄,
        pre d.name values state →
          state.BigParams (countedDecIds body ++ ids body ++ countedReturnIds body)
            d.params.toList values)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    name ∈ names → CertiLean.Runtime.State.HeapBelowNext state → pre name arguments state →
      ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
        CertiLean.Runtime.State.BigAt finalState address := by
  refine Source.closedCall_induction (rt := CertiLean.Runtime.model primitives)
    (T := fun name arguments state finalState result =>
      name ∈ names → CertiLean.Runtime.State.HeapBelowNext state → pre name arguments state →
        ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
          CertiLean.Runtime.State.BigAt finalState address) ?_ ?_ called
  · intro name _ _ _ _ primitive named bounded _ _ heap
    exact callsBig (namesPlain name named) primitive bounded heap
  · intro inner closedInner innerResults d member body value_eq _ state entryState _ bodyState
      binding execution named bounded held _ heap
    have innerKeep :
        ({ primitives with call := inner } : CertiLean.Runtime.Primitives).KeepsBig :=
      primitivesKeep.closedCall primKeep free closedInner
    have checked := bodies d member named body value_eq
    have lets :
        ∀ declaration ∈ ContractLine.countedLets body,
          CertiLean.Runtime.BigLet { primitives with call := inner }
            (countedDecIds body ++ ids body ++ countedReturnIds body) declaration := by
      intro declaration found
      rcases plainLets d member named body (by assumption) declaration found with fresh | plainCall
      · exact CertiLean.Runtime.BigLet.of_fresh fresh
      rcases countedBigLets_sound checked.2 declaration found with
        fresh | big | ⟨callee, _, value_eq, calledName⟩
      · exact CertiLean.Runtime.BigLet.of_fresh fresh
      · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closedInner big
          fun name arguments called => callsBig (plainCall name arguments called)
      · cases inModule : P.any fun d => d.name == callee
        · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closedInner
            (by rw [value_eq]; simp only [CertiLean.Runtime.bigLetValue, inModule]; rfl)
            fun name arguments called => callsBig (plainCall name arguments called)
        · exact CertiLean.Runtime.BigLet.of_results innerResults value_eq calledName
            fun _ _ big evaluated =>
              calls d member named body (by assumption) declaration found _ _ value_eq big
                evaluated
    exact (CertiLean.Exec.countedResultBig (primitives := { primitives with call := inner })
      innerKeep execution checked.1 lets (fun _ found => List.mem_append_right _ found)
      (CertiLean.Runtime.State.DropsBig.of_enter_bindParams binding bounded
        (entries d member named body (by assumption) held)) rfl).2 heap

/--
**The calls of the declarations whose bodies return big numbers return big numbers, over every
call table whose calls return big numbers.**

For primitives whose literals are those of the source model (`literal_eq`) and that keep the big
numbers (`primitivesKeep`), a call table `prim` whose calls keep the big numbers (`primKeep`) and
return big numbers from a state below its heap frontier (`callsBig`), a module `P` without `del`
(`free`) each of whose declarations named in `names` has a body that passes
`bigResultBody P names` (`bodies`): every closed call of `P` over `prim` (`Source.closedCall`) of a
name of `names` from a state below its heap frontier on `State.BigValues` arguments returns a big
number at every heap address of its result. It is `bigResult_closedCallOn` at the locals that a
body passes to a call of `P` (`countedCallIds P`) and the precondition of big arguments at the
calls of the declarations of `P` (`State.DropsBig.evalArgs`, `mem_countedCallIds`,
`State.BigParams.of_all`). It holds for every program.
-/
theorem bigResult_closedCallWith {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (callsBig :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name}
    (bodies : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBody P names body = true)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    name ∈ names → CertiLean.Runtime.State.HeapBelowNext state →
      CertiLean.Runtime.State.BigValues state arguments →
        ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
          CertiLean.Runtime.State.BigAt finalState address :=
  fun named bounded big =>
    bigResult_closedCallOn (ids := countedCallIds P)
      (pre := fun name values state =>
        (P.any fun d => d.name == name) = true → CertiLean.Runtime.State.BigValues state values)
      (plain := fun _ => True) literal_eq (fun name _ => @callsBig name) primKeep primitivesKeep
      free (fun _ _ => trivial)
      (fun d member named body value_eq => by
        have checked := bodies d member named body value_eq
        simp only [bigResultBody, Bool.and_eq_true] at checked
        exact checked)
      (fun _ _ _ _ _ _ _ => Or.inr fun _ _ _ => trivial)
      (fun _ _ _ _ _ _ found _ _ value_eq _ _ _ holds evaluated inModule =>
        holds.evalArgs
          (fun _ argument =>
            List.mem_append_left _
              (List.mem_append_right _ (mem_countedCallIds found value_eq inModule argument)))
          evaluated)
      (fun d member _ _ _ _ _ held =>
        CertiLean.Runtime.State.BigParams.of_all
          (held (List.any_eq_true.2 ⟨d, member, beq_self_eq_true _⟩)))
      called named bounded fun _ => big

/--
**The calls of the declarations whose bodies return big numbers return big numbers.**

`bigResult_closedCallWith` at the modeled externs (`call_eq`, `Source.Model.Prim.bigAt`), for
primitives whose literals and calls are those of the source model and that keep the big numbers.
It holds for every program.
-/
theorem bigResult_closedCall {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    (call_eq : primitives.call = Source.Model.Prim) (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name}
    (bodies : ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBody P names body = true)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) :
    name ∈ names → CertiLean.Runtime.State.HeapBelowNext state →
      CertiLean.Runtime.State.BigValues state arguments →
        ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
          CertiLean.Runtime.State.BigAt finalState address :=
  bigResult_closedCallWith literal_eq
    (fun _ _ _ _ _ primitive bounded _ heap => by
      rw [call_eq] at primitive
      exact Source.Model.Prim.bigAt primitive bounded heap)
    (fun called => primitivesKeep.call called) primitivesKeep free bodies called

/-- `bigResultMembers P names`: every declaration of `P` named in `names` whose value is a body
has a body that passes `bigResultBody P names` (`bigResultMembers_sound`). -/
def bigResultMembers (P : List (Decl .impure)) (names : List Name) : Bool :=
  P.all fun d => !names.contains d.name ||
    match d.value with
    | .code body => bigResultBody P names body
    | _ => true

/-- A module that passes `bigResultMembers P names` satisfies the premise `bodies` of
`bigResult_closedCall` and of `MpzGhost.Framed.countedDropsCallsRefineOn` at `names`. -/
theorem bigResultMembers_sound {P : List (Decl .impure)} {names : List Name}
    (checked : bigResultMembers P names = true) :
    ∀ d ∈ P, d.name ∈ names → ∀ body, d.value = .code body →
      bigResultBody P names body = true := by
  intro d member named body value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq, List.contains_iff_mem.mpr named] at test
  simpa using test

/-- `bigResultNamesFrom P fuel names`: removes from `names`, in at most `fuel` rounds, the name of
every declaration of `P` whose body fails `bigResultBody P names`, until no name is removed. -/
def bigResultNamesFrom (P : List (Decl .impure)) : Nat → List Name → List Name
  | 0, names => names
  | fuel + 1, names =>
    let kept := names.filter fun name => P.all fun d =>
      d.name != name ||
        match d.value with
        | .code body => bigResultBody P names body
        | _ => true
    if kept.length == names.length then names else bigResultNamesFrom P fuel kept

/-- The names of the declarations of `P` whose calls `bigResult_closedCall` shows to return big
numbers: from all the names of `P`, `bigResultNamesFrom` in `P.length + 1` rounds, each of which
removes a name or ends (`bigResultNames_members`). -/
def bigResultNames (P : List (Decl .impure)) : List Name :=
  bigResultNamesFrom P (P.length + 1) (P.map (·.name))

/-- `bigResultNamesFrom P fuel names` passes `bigResultMembers P` when `fuel` exceeds the length
of `names`: a round that removes no name ends at names that pass, and every other round removes
a name. -/
theorem bigResultNamesFrom_members (P : List (Decl .impure)) :
    ∀ (fuel : Nat) (names : List Name), names.length < fuel →
      bigResultMembers P (bigResultNamesFrom P fuel names) = true
  | 0, _, bound => absurd bound (Nat.not_lt_zero _)
  | fuel + 1, names, bound => by
    simp only [bigResultNamesFrom]
    split
    · next same =>
      have all := List.length_filter_eq_length_iff.mp (beq_iff_eq.mp same)
      refine List.all_eq_true.mpr fun d member => ?_
      cases contains : names.contains d.name
      · rfl
      · have test := all d.name (List.contains_iff_mem.mp contains)
        simp only [List.all_eq_true] at test
        simpa using test d member
    · next differ =>
      refine bigResultNamesFrom_members P fuel _ ?_
      simp only [beq_iff_eq] at differ
      have shorter := List.length_filter_le (fun name => P.all fun d =>
        d.name != name ||
          match d.value with
          | .code body => bigResultBody P names body
          | _ => true) names
      omega

/-- **Every module passes `bigResultMembers` at `bigResultNames`**: the declarations that
`bigResultNames P` names satisfy the premise `bodies` of `bigResult_closedCall`
(`bigResultMembers_sound`), for every module, with no evaluation of the test. -/
theorem bigResultNames_members (P : List (Decl .impure)) :
    bigResultMembers P (bigResultNames P) = true :=
  bigResultNamesFrom_members P _ _ (by simp)

/-- `countedBigLetsModule P names`: every body of the module `P` passes `countedBigLets P names`
at the locals that it drops or passes to a call (`countedBigLetsModule_sound`). -/
def countedBigLetsModule (P : List (Decl .impure)) (names : List Name) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code => countedBigLets P names (countedDecIds code ++ countedCallIds P code) code
    | _ => true

/-- A module that passes `countedBigLetsModule P names` satisfies the premise `bigLets` of
`MpzGhost.Framed.countedDropsCallsRefineOn` at `names`. -/
theorem countedBigLetsModule_sound {P : List (Decl .impure)} {names : List Name}
    (checked : countedBigLetsModule P names = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        (∀ objectId ∈ countedDecIds code ++ countedCallIds P code,
          objectId.name ≠ declaration.fvarId.name) ∨
          CertiLean.Runtime.bigLetValue P declaration.value = true ∨
          ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names := by
  intro d member code value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  exact countedBigLets_sound test

/-- A box whose source type has a tagged representation under concrete boxing. -/
def taggedBoxLetValue : LetValue .impure → Bool
  | .box sourceType _ => taggedBoxType? sourceType
  | _ => false

/-- The accepted type is the source type carried by `.box`, not the let result type. -/
theorem taggedBoxLetValue_sound {value : LetValue .impure}
    (tagged : taggedBoxLetValue value = true) :
    ∃ sourceType sourceId, value = .box sourceType sourceId ∧
      taggedBoxType? sourceType = true := by
  cases value with
  | box sourceType sourceId => exact ⟨sourceType, sourceId, rfl, tagged⟩
  | _ => simp [taggedBoxLetValue] at tagged

/-- Every counted let is fresh for `drops`, passes the generic big-value test, calls a selected
name, or boxes one of the concrete tagged scalar types. -/
def countedBigLetsWithBoxes (P : List (Decl .impure)) (names : List Name)
    (drops : List FVarId) (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    (drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
      CertiLean.Runtime.bigLetValue P declaration.value ||
      (match declaration.value with
      | .fap name _ => names.contains name
      | _ => false)) ||
      taggedBoxLetValue declaration.value

/-- The box-aware test exposes its four alternatives without making a runtime assumption. -/
theorem countedBigLetsWithBoxes_sound {P : List (Decl .impure)} {names : List Name}
    {drops : List FVarId} {code : Code .impure}
    (checked : countedBigLetsWithBoxes P names drops code = true) :
    ∀ declaration ∈ ContractLine.countedLets code,
      (∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) ∨
        CertiLean.Runtime.bigLetValue P declaration.value = true ∨
        (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
        ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
          taggedBoxType? sourceType = true := by
  intro declaration member
  have test := List.all_eq_true.mp checked declaration member
  simp only [Bool.or_eq_true] at test
  rcases test with ((fresh | big) | call) | boxed
  · exact .inl fun objectId found => of_decide_eq_true (List.all_eq_true.mp fresh objectId found)
  · exact .inr (.inl big)
  · refine .inr (.inr (.inl ?_))
    split at call
    · next callee arguments value_eq =>
        exact ⟨callee, arguments, value_eq, List.contains_iff_mem.mp call⟩
    · cases call
  · exact .inr (.inr (.inr (taggedBoxLetValue_sound boxed)))

/-- Check every body at the locals it drops or passes to a declaration of `P`. -/
def countedBigLetsModuleWithBoxes (P : List (Decl .impure)) (names : List Name) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code =>
        countedBigLetsWithBoxes P names (countedDecIds code ++ countedCallIds P code) code
    | _ => true

/-- Each actual counted let of an accepted module satisfies one of the four local conditions. -/
theorem countedBigLetsModuleWithBoxes_sound {P : List (Decl .impure)} {names : List Name}
    (checked : countedBigLetsModuleWithBoxes P names = true) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        (∀ objectId ∈ countedDecIds code ++ countedCallIds P code,
          objectId.name ≠ declaration.fvarId.name) ∨
          CertiLean.Runtime.bigLetValue P declaration.value = true ∨
          (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
          ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
            taggedBoxType? sourceType = true := by
  intro d member code value_eq
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  exact countedBigLetsWithBoxes_sound test

/-- A module that passes `countedBigLetsModule P names` passes `countedBigLetsModuleWithBoxes P
names`, whose test adds the tagged boxes to the three alternatives of `countedBigLets`. -/
theorem countedBigLetsModuleWithBoxes_of_countedBigLetsModule {P : List (Decl .impure)}
    {names : List Name} (checked : countedBigLetsModule P names = true) :
    countedBigLetsModuleWithBoxes P names = true := by
  refine List.all_eq_true.mpr fun d member => ?_
  have test := List.all_eq_true.mp checked d member
  split
  · next code value_eq =>
      rw [value_eq] at test
      exact List.all_eq_true.mpr fun declaration found =>
        Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp test declaration found))
  · rfl

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
**The `let`s of the bodies of a module with big results are `BigLet`s.**

For primitives whose literals are those of the source model (`literal_eq`) and that keep the big
numbers (`primitivesKeep`), a call table `prim` whose calls keep the big numbers (`primKeep`) and
return big numbers (`callsBig`), a module `P` without `del` (`free`), a list `names` of
declarations whose bodies pass `bigResultBody P names` (`bodies`), lists `ids code` of locals that
take every local that a body passes to a call of a declaration of `P` named in `names`
(`results`), and `let`s each with a destination that the body neither drops nor names in
`ids code`, a value of `bigLetValue P` or a full application of a name of `names` (`bigLets`):
under every call relation `R` within the closed calls of `P` over `prim` (`closed`), each `let` of
each body is a `BigLet` at the locals that the body drops or that `ids code` names
(`BigLet.of_fresh`, `BigLet.of_bigCalls`, and `BigLet.of_resultsBig` at the calls of the
declarations of `names`, `bigResult_closedCallWith`). It holds for every program.
-/
theorem bigLets_of_results {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (callsBig :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (R : Source.CallRel (CertiLean.Runtime.model primitives))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds code ++ ids code) declaration := by
  intro d member code value declaration found
  rcases bigLets d member code value declaration found with
    fresh | big | ⟨callee, _, value_eq, named⟩
  · exact CertiLean.Runtime.BigLet.of_fresh fresh
  · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed big
      fun name _ _ => @callsBig name
  · cases inModule : P.any fun d => d.name == callee
    · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed
        (by rw [value_eq]; simp only [CertiLean.Runtime.bigLetValue, inModule]; rfl)
        fun name _ _ => @callsBig name
    · exact CertiLean.Runtime.BigLet.of_resultsBig
        (fun _ _ _ _ _ called =>
          bigResult_closedCallWith literal_eq callsBig primKeep primitivesKeep free bodies
            (closed _ _ _ _ _ called))
        value_eq named fun fvarId argument =>
          List.mem_append_right _
            (results d member code value declaration found callee _ value_eq named inModule
              fvarId argument)

/-- The local big-result argument also admits tagged boxes when the actual primitive boxing
fields refine the concrete runtime. The existing `bigResultBody` premise is unchanged. -/
theorem bigLets_of_resultsWithBoxes {primitives : CertiLean.Runtime.Primitives}
    (literal_eq : primitives.literal = CertiLean.Runtime.LiteralEvaluation
      CertiLean.RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {prim : Source.CallRel (CertiLean.Runtime.model primitives)}
    (callsBig :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state later : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        prim name values state later result →
          CertiLean.Runtime.State.HeapBelowNext state →
            ∀ ⦃address : CertiLean.Runtime.Address⦄, result = .heap address →
              CertiLean.Runtime.State.BigAt later address)
    (primKeep :
      ∀ {name arguments} {state state' : CertiLean.Runtime.State} {result},
        prim name arguments state state' result →
          CertiLean.Runtime.State.KeepsBigBelow state state')
    (primitivesKeep : primitives.KeepsBig)
    {P : List (Decl .impure)}
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
            ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
              taggedBoxType? sourceType = true)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (R : Source.CallRel (CertiLean.Runtime.model primitives))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds code ++ ids code) declaration := by
  intro d member code value declaration found
  rcases bigLets d member code value declaration found with
    fresh | big | ⟨callee, _, value_eq, named⟩ | ⟨sourceType, sourceId, value_eq, tagged⟩
  · exact CertiLean.Runtime.BigLet.of_fresh fresh
  · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed big
      fun name _ _ => @callsBig name
  · cases inModule : P.any fun d => d.name == callee
    · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed
        (by rw [value_eq]; simp only [CertiLean.Runtime.bigLetValue, inModule]; rfl)
        fun name _ _ => @callsBig name
    · exact CertiLean.Runtime.BigLet.of_resultsBig
        (fun _ _ _ _ _ called =>
          bigResult_closedCallWith literal_eq callsBig primKeep primitivesKeep free bodies
            (closed _ _ _ _ _ called))
        value_eq named fun fvarId argument =>
          List.mem_append_right _
            (results d member code value declaration found callee _ value_eq named inModule
              fvarId argument)
  · exact CertiLean.Runtime.BigLet.of_taggedBox
      (primitives := { primitives with call := R })
      ⟨boxing.box, boxing.unbox⟩ value_eq tagged

/-- Concrete tagged boxing supplies the fourth local `BigLet` case, preserving the same
counted body relation and the existing big-result hypotheses. -/
theorem MpzGhost.Framed.countedDropsBigBodiesRefineOnWithBoxes
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true [] []
          false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
            ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
              taggedBoxType? sourceType = true)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (dropsPre : DropsPre P ids pre) :
    BodiesRefineOnEntries pre (WithCounts 0 (MpzTied ghost.headed entry))
      program runtime projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
      functions :=
  have free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body :=
    fun d member body value => ContractLine.checkCountedWith_delFree (lines d member body value)
  framed.countedDropsBodiesRefineOn checkedProgramInput callees lines
    (bigLets_of_resultsWithBoxes rfl
      ⟨fun _ _ _ _ _ step => step, fun _ _ _ _ _ step => step⟩
      (fun _ _ _ _ _ step bounded _ heap => Source.Model.Prim.bigAt step bounded heap)
      (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls P)).call
      (Source.Model.prims_keepsBig.withPartialApply _) free bodies bigLets results)
    dropsPre (Source.Model.prims_keepsBig.withPartialApply _) free

/--
**The bodies of a module with checked drops and big `let`s refine from the calls on big
numbers at the dropped locals.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations has a generated callee emitted in the context of `resolved`, whose lowered
function `functions` maps its name to, with a body certified at `counted = true` over the source
primitives with the partial applications of `P`, with no once read and no self tail call, at the
same `drops` (`callees`), that passes `ContractLine.checkCountedWith drops excluded checked`
(`lines`, which also gives a module without `del`, `ContractLine.checkCountedWith_delFree`), a
list `names` of declarations whose bodies pass `bigResultBody P names` (`bodies`), lists `ids code`
of locals of each body `code` with a precondition `pre` of the drops at them (`dropsPre`,
`DropsPre`) that take every local that a body passes to a call of a declaration of `P` named in
`names` (`results`), `let`s each with a destination that the body neither drops nor names in
`ids code`, a value of `bigLetValue P` (a literal other than a string, or a full application of a
name that no declaration of `P` has) or a full application of a name of `names` (`bigLets`), and a
ghost with the frame law: the bodies of `P` refine under `WithCounts 0 (MpzTied ghost.headed
entry)` from the calls of `pre`, from the arguments of their parameters that are not void
(`BodiesRefineOnEntries`). At `ids = countedCallIds P` and `pre = countedBigArguments P`,
`dropsPre` is `countedBigArguments_dropsPre`, `results` is `mem_countedCallIds` and
`countedBigLetsModule_sound` is the test of `bigLets`. It is
`MpzGhost.Framed.countedDropsBigBodiesRefineOnWithBoxes`, whose premise `bigLets` also admits the
box of a tagged scalar type. It holds for every program.
-/
theorem MpzGhost.Framed.countedDropsBigBodiesRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true [] []
          false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (dropsPre : DropsPre P ids pre) :
    BodiesRefineOnEntries pre (WithCounts 0 (MpzTied ghost.headed entry))
      program runtime projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
      functions :=
  framed.countedDropsBigBodiesRefineOnWithBoxes checkedProgramInput callees lines bodies
    (fun d member code value declaration found =>
      (bigLets d member code value declaration found).imp_right (Or.imp_right Or.inl))
    results dropsPre

/--
**The closed calls of a module with checked drops refine from the calls on big numbers at the
dropped locals.**

At the premises of `MpzGhost.Framed.countedDropsBigBodiesRefineOn`: if the typed calls of the
source primitives refine under `WithCounts 0 (MpzTied ghost.headed entry)` (`primitiveRuns`),
every typed closed call of `P` (`Primitives.closeCalls`) refines under it from the calls of
`pre` (`CallsRefineOn`), when no declaration of `P` has the name of a modeled extern
(`notExtern`). It is `callsRefineEntriesOn_closeCalls` at the bodies of
`MpzGhost.Framed.countedDropsBigBodiesRefineOn`, from the primitive calls, which are of names that
no declaration of `P` has (`primsCall_outside`). It holds for every program.
-/
theorem MpzGhost.Framed.countedDropsCallsRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds P
        functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true [] []
          false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (dropsPre : DropsPre P ids pre)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames) :
    CallsRefineOn pre (WithCounts 0 (MpzTied ghost.headed entry)) program
      runtime projectionIds P functions (Source.Model.prims.closeCalls P).call :=
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  CallsRefineOn.ofEntries length
    (callsRefineEntriesOn_closeCalls
      ((CallsRefineAt.on (pre := pre) primitiveRuns).entries (primsCall_outside notExtern))
      length
      (framed.countedDropsBigBodiesRefineOn checkedProgramInput callees lines bodies bigLets
        results dropsPre))

end CertiLean.CompCert.V318.Concrete.Runtime
