/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.BodyReady

/-!
# The closed calls of a module whose callees apply closures

A body certified by `ClosureBodyReady … paps closures` may call the functions that `closures`
maps, the callees whose bodies apply closures (`ClosureBodyReadyOn.call`). Its simulation
(`ClosureBodyReady.closureCountedRecursive`) asks that the typed calls of those functions be the
call runs of `ClosureCallsRefine … closures code`, from the callers whose memory holds the closure
blocks of the source heap at `code`. This module closes that premise for the closed calls of a
module:

* `ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
  closures code paps signatures callees`: the counted callees of the module `P` have ready
  signatures (`ReadySignaturesAt`), and `callees` maps names to generated callees of declarations
  of `P`, emitted in the context of the function section, whose bodies are certified by
  `ClosureBodyReady … paps closures`, with a callee of every name that `closures` maps whose
  lowered function is the one `closures` maps it to; no primitive call answers the name of such a
  callee, and the closure applications of the primitives refine `lean_apply_n` at `code` with an
  object result;
* `ClosureSignaturesAt.closureCallsRefineTo`: the knot `Source.closedCall_induction` at every final
  premise `after`: when, under every call relation within the closed calls of `P` whose typed calls
  of the functions that `closures` maps are call runs at `after`, the body of every callee of
  `callees` runs to `after`, the typed closed calls of those functions are such call runs
  (`ClosureCallsRefineTo … closures code after`);
* `ClosureSignaturesAt.callsRefine`: then, when every primitive call at the name of a declaration
  of `P` is at declarations without void parameters (`DeclaredNonvoid`), the typed closed calls of
  `P` over `primitives.call` (`Source.closedCall`) are `CountedCallsRefine … functions 0`, also
  from the arguments that the C functions take, and `ClosureCallsRefine … closures code`: by
  `Source.closedCall_induction`, under inner calls that are such runs, the body of a callee of
  `callees` is the run of `ClosureBodyReady.closureCountedCallRunTo`;
* `ClosureSignaturesAt.exists_of_callees`: ready counted signatures and a certified callee of each
  declaration of `P` whose name `closures` maps give `ClosureSignaturesAt`, at the callee map that
  sends each such name to such a callee.

All results hold for every program, runtime, module, function map, closure map and code map.
Compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
closures code paps signatures callees`: the callees of the module `P` over `primitives` whose
bodies apply closures, `callees`, next to the counted ones, `signatures`:

* the signatures are ready (`signaturesReady`, `ReadySignaturesAt … counted`);
* `callees` has a callee of every name that `closures` maps, whose lowered function is the one
  `closures` maps the name to (`lookup`);
* the declaration of a callee of `callees` is a declaration of `P` with its name (`member`,
  `name_eq`) and every declaration of `P` with that name (`declaration_eq`); the callee is
  emitted in the context of the function section of `certified` (`baseContext_eq`) and its body
  is certified by `ClosureBodyReady … paps closures` (`ready`);
* no primitive call answers the name of a callee of `callees` (`primitive`);
* `code` maps every function of `paps` to the block of its emitted C function
  (`codePointers`), every closure application of `primitives` refines the external call of
  `lean_apply_n` at `code` and headroom 0 (`applications`) and returns an object
  (`resultsObjects`).

A definition of the interface, no compilation claim.
-/
structure ClosureSignaturesAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (counted : Bool) (closures : Name → Option Clight.Function) (code : Name → Value)
    (paps : List Name) (signatures : Name → Option (CallSignature program runtime))
    (callees : Name → Option (GeneratedCallee program runtime)) : Prop where
  /-- The signatures of the counted callees are ready. -/
  signaturesReady :
    ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
      signatures
  /-- Every name that `closures` maps has a callee lowered to the function it is mapped to. -/
  lookup :
    ∀ {name function}, closures name = some function →
      ∃ callee, callees name = some callee ∧ callee.lowered.function = function
  /-- The declaration of a callee is a declaration of `P`. -/
  member : ∀ {name callee}, callees name = some callee → callee.declaration ∈ P
  /-- The declaration of a callee has the callee's name. -/
  name_eq : ∀ {name callee}, callees name = some callee → callee.declaration.name = name
  /-- Every declaration of `P` with the name of a callee is the callee's declaration. -/
  declaration_eq :
    ∀ name callee, callees name = some callee →
      ∀ d ∈ P, d.name = name → d = callee.declaration
  /-- A callee is emitted in the context of the function section. -/
  baseContext_eq :
    ∀ {name callee}, callees name = some callee →
      callee.baseContext = resolved.context runtimeBoundary
  /-- The body of a callee is certified by `ClosureBodyReady`. -/
  ready :
    ∀ {name callee}, callees name = some callee →
      ClosureBodyReady certified program runtime projectionIds P primitives functions callee paps
        closures callee.code
  /-- No primitive call answers the name of a callee. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → callees name = none
  /-- `code` maps every function of `paps` to the block of its emitted C function. -/
  codePointers :
    ∀ {name callee}, callees name = some callee → ∀ {f : Name}, f ∈ paps →
      ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero
  /-- The closure applications refine `lean_apply_n` at `code` and headroom 0. -/
  applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0
  /-- The closure applications return objects. -/
  resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject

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
    {counted : Bool} {closures : Name → Option Clight.Function} {code : Name → Value}
    {paps : List Name} {signatures : Name → Option (CallSignature program runtime)}
    {callees : Name → Option (GeneratedCallee program runtime)}

/--
**The closed calls of the functions that `closures` maps, at every final premise.**

For the callees of `ClosureSignaturesAt` and a final premise `after`, let, under every call
relation `R` within the closed calls of the module `P` over `primitives.call` whose typed calls of
the functions that `closures` maps are call runs at `after` (`ClosureCallsRefineTo … after R`),
every terminating run of the body of a callee of `callees`, entered with arguments of its parameter
types, be a call run of its lowered function from headroom 0 to headroom 0 from the callers whose
memory holds the closure blocks of the source heap at `code`, to `after` (`bodies`). Then the typed
closed calls of the functions that `closures` maps are such call runs (`ClosureCallsRefineTo …
after` at `Source.closedCall`). The knot `Source.closedCall_induction`: a call of the name of a
callee keeps the caller's reads and is the run of its body under inner calls that are such runs,
and a primitive call answers no such name (`primitive`).
-/
theorem closureCallsRefineTo
    (readies :
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees)
    {after : BlockAllocation → Runtime.State → Memory.State → Prop}
    (bodies :
      ∀ {R : Source.CallRel (Runtime.model primitives)},
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        ClosureCallsRefineTo program runtime projectionIds P closures code after R →
        ∀ {name callee}, callees name = some callee →
          ∀ {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
            {result : Runtime.Value},
            ParametersTyped callee.declaration.params.toList arguments →
            bindParams (Runtime.model { primitives with call := R })
                callee.declaration.params.toList arguments (Source.Model.enter state) =
              some entryState →
            Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
                (.returned result bodyState) →
              CountedClightCallRunAboveTo (fun _ _ _ => True)
                (fun allocation sourceState memory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                after program runtime projectionIds callee.lowered.function
                (GeneratedValueType · callee.declaration.type) 0 0
                (nonvoidEntries callee.declaration.params.toList arguments) state
                (Source.Model.leave state bodyState) result) :
    ClosureCallsRefineTo program runtime projectionIds P closures code after
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  have closing :
      ∀ {R : Source.CallRel (Runtime.model primitives)},
        (∀ name arguments state finalState result, R name arguments state finalState result →
          ∀ callee, callees name = some callee →
            ParametersTyped callee.declaration.params.toList arguments →
              (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
                CountedClightCallRunAboveTo (fun _ _ _ => True)
                  (fun allocation sourceState memory =>
                    EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
                  after program runtime projectionIds callee.lowered.function
                  (GeneratedValueType · callee.declaration.type) 0 0 arguments state finalState
                  result) →
        ClosureCallsRefineTo program runtime projectionIds P closures code after R := by
    intro R runs name arguments state finalState result typedCall function mapped
    obtain ⟨typed, call⟩ := typedCall
    obtain ⟨callee, callee_eq, rfl⟩ := readies.lookup mapped
    obtain ⟨reads, run⟩ :=
      runs _ _ _ _ _ call callee callee_eq
        (typed _ (readies.member callee_eq) (readies.name_eq callee_eq))
    exact
      ⟨reads,
        run.mono
          (fun typedResult _ =>
            ⟨_, readies.member callee_eq, readies.name_eq callee_eq, typedResult⟩)
          (Nat.le_refl _) (Nat.le_refl _)⟩
  refine closing fun name arguments state finalState result call => ?_
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name arguments state finalState result =>
      ∀ callee, callees name = some callee →
        ParametersTyped callee.declaration.params.toList arguments →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            CountedClightCallRunAboveTo (fun _ _ _ => True)
              (fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              after program runtime projectionIds callee.lowered.function
              (GeneratedValueType · callee.declaration.type) 0 0 arguments state finalState
              result)
    ?_ ?_ call
  · intro name arguments state finalState result primitive callee callee_eq
    rw [readies.primitive _ _ _ _ _ primitive] at callee_eq
    cases callee_eq
  · intro R closed inner d member body value arguments state entryState result bodyState binding
      execution callee callee_eq typed
    obtain rfl := readies.declaration_eq _ callee callee_eq d member rfl
    have code_eq : DeclValue.code body = .code callee.code :=
      value.symm.trans callee.value
    injection code_eq with body_eq
    subst body_eq
    exact
      ⟨fun _ => rfl,
        CountedClightCallRunAboveTo.allArguments (bindParams_length_eq_of_some binding)
          callee.parameters_length
          (bodies closed (closing inner) callee_eq typed
            ((Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding)
            execution)⟩

/--
**The closed calls of a module whose callees apply closures refine (compiler IR → C refinement).**

For the callees of `ClosureSignaturesAt`, when every primitive call at the name of a declaration
of `P` is at declarations without void parameters (`nonvoid`), the typed closed calls of the module
`P` over `primitives.call` (`Source.closedCall`) are counted runs at headroom 0 of the functions
that `functions` maps (`CountedCallsRefine`, by `ReadySignaturesAt.countedCallsRefine`), also from the
arguments that the C functions take (`ReadySignaturesAt.countedCallsRefineEntries`), and the call
runs from headroom 0 to headroom 0 of the functions that `closures` maps, from the callers whose
memory relates the closure objects of the source heap to their blocks by `code`
(`ClosureCallsRefine`). The second is `closureCallsRefineTo` at the final premise `True`: under
inner calls that are such runs, which are closed calls, the run of the body of a callee of
`callees` is `ClosureBodyReady.closureCountedCallRunTo`.
-/
theorem callsRefine
    (readies :
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees)
    (nonvoid : DeclaredNonvoid P primitives.call) :
    CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) ∧
      ClosureCallsRefine program runtime projectionIds P closures code
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave) := by
  have refined :=
    readies.signaturesReady.countedCallsRefine nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl
  have entries :=
    readies.signaturesReady.countedCallsRefineEntries nonvoid (show 1 + 0 < 2 ^ 31 by decide)
      fun _ => rfl
  exact
    ⟨refined, entries,
      readies.closureCallsRefineTo (after := fun _ _ _ => True)
        fun {_} closed inner {_ _} callee_eq {_ _ _ _ _} typed bound execution =>
          ClosureBodyReady.closureCountedCallRunTo _ readies.signaturesReady.checkedProgramInput
            closed
            (fun name arguments state finalState result typedCall =>
              refined name arguments state finalState result
                ⟨typedCall.1, closed _ _ _ _ _ typedCall.2⟩)
            (fun name arguments state finalState result typedCall =>
              entries name arguments state finalState result
                ⟨typedCall.1, closed _ _ _ _ _ typedCall.2⟩)
            inner readies.applications readies.resultsObjects _ (readies.baseContext_eq callee_eq)
            (readies.codePointers callee_eq) (readies.ready callee_eq) typed bound execution⟩

/--
**A module whose closure callees are certified has closure signatures.**

Let the counted signatures be ready (`signaturesReady`), the names of the declarations of `P`
distinct (`nodup`), no primitive call answer the name of a declaration of `P` (`primitive`),
`closures` map only names of declarations of `P` (`declared`), and let every declaration `d` of
`P` whose name `closures` maps have a generated callee of `d` emitted in the context of the
function section, whose lowered function `closures` maps the name of `d` to, whose body is
certified by `ClosureBodyReady … paps closures` and whose partially applied functions `code`
points to (`callees`). With applications that refine `lean_apply_n` at `code` and headroom 0
(`applications`) and return objects (`resultsObjects`), the callee map that sends the name of each
such declaration to such a callee of it, and no other name, gives `ClosureSignaturesAt`. No claim
level: the interface holds.
-/
theorem exists_of_callees
    (signaturesReady :
      ReadySignaturesAt certified program runtime projectionIds P primitives functions counted
        signatures)
    (callees :
      ∀ d ∈ P, closures d.name ≠ none → ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          closures d.name = some callee.lowered.function ∧
          ClosureBodyReady certified program runtime projectionIds P primitives functions callee
            paps closures callee.code ∧
          ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
            (source :
              PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f
                info)
            block, (clightModel program runtime).findSymbol source.identifier = some block →
              code f = .pointer block Offset.zero)
    (declared : ∀ {name function}, closures name = some function → ∃ d ∈ P, d.name = name)
    (nodup : (P.map (·.name)).Nodup)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject) :
    ∃ callees,
      ClosureSignaturesAt certified program runtime projectionIds P primitives functions counted
        closures code paps signatures callees := by
  classical
  have choice := fun d (mem : d ∈ P) (mapped : closures d.name ≠ none) =>
    Classical.choose_spec (callees d mem mapped)
  obtain ⟨found, found_eq⟩ :
      ∃ found : Name → Option (GeneratedCallee program runtime), ∀ name,
        found name =
          if named : ∃ d, d ∈ P ∧ d.name = name ∧ closures d.name ≠ none then
            some
              (Classical.choose
                (callees _ (Classical.choose_spec named).1 (Classical.choose_spec named).2.2))
          else none :=
    ⟨_, fun _ => rfl⟩
  have callee_eq : ∀ {name callee}, found name = some callee →
      ∃ (d : Decl .impure) (mem : d ∈ P) (mapped : closures d.name ≠ none), d.name = name ∧
        callee = Classical.choose (callees d mem mapped) := by
    intro name callee some_eq
    rw [found_eq] at some_eq
    split at some_eq
    · next named =>
        exact ⟨Classical.choose named, (Classical.choose_spec named).1,
          (Classical.choose_spec named).2.2, (Classical.choose_spec named).2.1,
          (Option.some.inj some_eq).symm⟩
    · cases some_eq
  refine ⟨found,
    { signaturesReady := signaturesReady
      lookup := ?_
      member := ?_
      name_eq := ?_
      declaration_eq := ?_
      baseContext_eq := ?_
      ready := ?_
      primitive := ?_
      codePointers := ?_
      applications := applications
      resultsObjects := resultsObjects }⟩
  · intro name function some_eq
    obtain ⟨d, mem, rfl⟩ := declared some_eq
    have mapped : closures d.name ≠ none := by
      rw [some_eq]
      exact Option.some_ne_none _
    refine ⟨_, (found_eq _).trans (dite_eq_left ⟨d, mem, rfl, mapped⟩), ?_⟩
    have named : ∃ other, other ∈ P ∧ other.name = d.name ∧ closures other.name ≠ none :=
      ⟨d, mem, rfl, mapped⟩
    have lowered :=
      (congrArg closures (Classical.choose_spec named).2.1).symm.trans
        (choice _ (Classical.choose_spec named).1 (Classical.choose_spec named).2.2).2.2.1
    rw [some_eq] at lowered
    exact (Option.some.inj lowered).symm
  · intro name callee some_eq
    obtain ⟨d, mem, mapped, -, rfl⟩ := callee_eq some_eq
    rw [(choice d mem mapped).1]
    exact mem
  · intro name callee some_eq
    obtain ⟨d, mem, mapped, rfl, rfl⟩ := callee_eq some_eq
    rw [(choice d mem mapped).1]
  · intro name callee some_eq other otherMem named
    obtain ⟨d, mem, mapped, rfl, rfl⟩ := callee_eq some_eq
    rw [(choice d mem mapped).1]
    exact Source.eq_of_mem_of_name_eq nodup otherMem mem named
  · intro name callee some_eq
    obtain ⟨d, mem, mapped, -, rfl⟩ := callee_eq some_eq
    exact (choice d mem mapped).2.1
  · intro name callee some_eq
    obtain ⟨d, mem, mapped, -, rfl⟩ := callee_eq some_eq
    exact (choice d mem mapped).2.2.2.1
  · intro name arguments state finalState result call
    rw [found_eq, dite_eq_right]
    rintro ⟨d, mem, named, -⟩
    exact primitive name arguments state finalState result call d mem named
  · intro name callee some_eq
    obtain ⟨d, mem, mapped, -, rfl⟩ := callee_eq some_eq
    exact (choice d mem mapped).2.2.2.2

end ClosureSignaturesAt

end CertiLean.CompCert.V318.Concrete.Runtime
