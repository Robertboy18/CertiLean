/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Wrapper
public import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun
public import CertiLean.Source.Closed.Transfer

/-!
# The wrapper route over a module of several declarations

Lean compiles a function with type parameters, such as `Std.DTreeMap.Internal.Impl.iterOfTree`,
as a wrapper `f` of `f._redArg`, and the body of `f._redArg` calls a third function `h`. The
claim of the wrapper route for `g = f._redArg` is at the module `Q` of the declarations it calls
(`CountedShapedModuleCallRefines … Q`), and the module of `f` is `g :: Q`:

* `CountedShapedModuleCallRefines.of_restrict`: a claim at the module `Q` is a claim at every
  module `P` whose declarations of the names `S` are declarations of `Q`, when the body and the
  bodies of the declarations of `Q` named by `S` call only names of `S` and partially apply only
  names `T` at which the arities of `P` and `Q` agree (`Source.closedCall_transfer`);
* `letCallsBesides callee` and `bodiesCallBesides callee Q`: the Boolean checks that a `let` is
  no partial application and calls no `callee`, at every `let` of a body (`letsAll`) and of the
  bodies of the declarations of `Q`;
* `CountedShapedModuleCallRefines.cons_of_letsAll`: a claim at `Q` is a claim at `g :: Q` when
  the body and the bodies of `Q` pass these checks at the name of `g`;
* `CountedShapedModuleCallRefines.countedCallsRefine_cons`: from the claim of `g` at `g :: Q`, when
  no declaration of `Q` has the name of `g` and no parameter of `g` is void, the typed calls of
  `moduleShapedCalls` for `g` are counted runs at headroom `0`;
* `CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons`: the lowered function of a
  `ReadyCallee` of the module `g :: Q` whose body is the wrapper, named by no declaration of
  `g :: Q`, refines its body in the model of the closed calls of `g :: Q`, through the run of the
  wrapper body under `moduleShapedCalls` (`exec_moduleShapedCalls_of_wrapper`).

The theorems hold for every module and body of these forms.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (LetsHold)

/-- **A claim at a module is a claim at a module that agrees with it on the names it calls.** Let
`function` refine `code` with the counts at the module `Q` (`CountedShapedModuleCallRefines`).
When every declaration of `P` with a name of `S` is a declaration of `Q`, the body `code` and the
bodies of the declarations of `Q` with a name of `S` call only names of `S` and partially apply
only names of `T` (`Source.LetCallsIn S T`), and the modules `P` and `Q` give the names of `T` the
same arity, `function` refines `code` with the counts at the module `P`: every run of `code` in
the model of the closed calls of `P` is a run in the model of the closed calls of `Q`
(`Source.exec_transfer`, `Source.closedCall_transfer`). -/
theorem CountedShapedModuleCallRefines.of_restrict
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {P Q : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {S T : Name → Prop}
    (claim :
      CountedShapedModuleCallRefines program runtime projectionIds primitives shapes Q function
        declaration code)
    (declarations : ∀ d ∈ P, S d.name → d ∈ Q)
    (bodies : ∀ d ∈ Q, S d.name → ∀ body, d.value = .code body →
      LetsHold (Source.LetCallsIn S T) body)
    (calls : LetsHold (Source.LetCallsIn S T) code)
    (arities : ∀ name, T name →
      (GlobalInfo.ofDecls P).functionArity name = (GlobalInfo.ofDecls Q).functionArity name) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P function
      declaration code := by
  intro arguments state entryState bodyState result typed shaped bound execution
  have applies : ∀ name, T name → ∀ values (state state' : Runtime.State) value,
      Runtime.closurePartialApply (GlobalInfo.ofDecls P) name values state state' value →
        Runtime.closurePartialApply (GlobalInfo.ofDecls Q) name values state state' value := by
    intro name named values state state' value applied
    obtain ⟨n, arity, rest⟩ := applied
    exact ⟨n, (arities name named).symm.trans arity, rest⟩
  have moved :=
    Source.exec_transfer (rt := Runtime.model (primitives.closeCalls P)) (S := S) (T := T)
      (pa := Runtime.closurePartialApply (GlobalInfo.ofDecls Q)) applies execution
      (fun _ _ found => by simp [JoinEnv.empty] at found) calls
  have transferred : ∀ name values (state state' : Runtime.State) value,
      (Runtime.model (primitives.closeCalls P)).call name values state state' value ∧ S name →
        (primitives.closeCalls Q).call name values state state' value :=
    fun _ _ _ _ _ call =>
      Source.closedCall_transfer
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (pa := Runtime.closurePartialApply (GlobalInfo.ofDecls Q)) declarations bodies applies
        call.2 call.1
  have closed :=
    Source.exec_mono
      (rt := Source.withCall
        ((Runtime.model (primitives.closeCalls P)).withEffects
          { (Runtime.model (primitives.closeCalls P)).effects with
            partialApply := Runtime.closurePartialApply (GlobalInfo.ofDecls Q) })
        fun name (values : List Runtime.Value) (state state' : Runtime.State)
            (value : Runtime.Value) =>
          (Runtime.model (primitives.closeCalls P)).call name values state state' value ∧ S name)
      (c := (primitives.closeCalls Q).call) transferred moved
  have bound' :
      bindParams (Runtime.model (primitives.closeCalls Q)) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState :=
    (Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls Q)))
      (primitives.closeCalls Q).call _ _ _).trans
      ((Source.bindParams_withEffects
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        { (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))).effects with
          partialApply := Runtime.closurePartialApply (GlobalInfo.ofDecls Q) } _ _ _).trans
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound))
  exact claim arguments state entryState bodyState result typed shaped bound' closed

/-- `letCallsBesides callee declaration`: the `let` `declaration` is no partial application and,
when it is a full application, of a name other than `callee`. The Boolean form of
`Source.LetCallsIn (· ≠ callee) fun _ => False` (`letCallsBesides_sound`). -/
def letCallsBesides (callee : Name) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap f _ => !decide (f = callee)
  | .pap .. => false
  | _ => true

/-- A `let` that `letCallsBesides callee` accepts calls only names other than `callee` and
partially applies none. -/
theorem letCallsBesides_sound {callee : Name} {declaration : LetDecl .impure}
    (checked : letCallsBesides callee declaration = true) :
    Source.LetCallsIn (· ≠ callee) (fun _ => False) declaration := by
  unfold letCallsBesides at checked
  constructor
  · intro f arguments value
    rw [value] at checked
    simpa using checked
  · intro f arguments value
    rw [value] at checked
    simp at checked

/-- `bodiesCallBesides callee Q`: every `let` of the body of every declaration of `Q` that has a
body passes `letCallsBesides callee` (`letsAll`). -/
def bodiesCallBesides (callee : Name) (Q : List (Decl .impure)) : Bool :=
  Q.all fun d => match d.value with
    | .code body => letsAll (letCallsBesides callee) body
    | _ => true

/-- **A claim at a module is a claim with one more declaration in front.** When the body `code`
and the bodies of the declarations of `Q` call no function named as `callee` and partially apply
none (`letsAll (letCallsBesides callee.name)`, `bodiesCallBesides`), a claim at `Q` is a claim at
`callee :: Q` (`of_restrict` at the names other than that of `callee`). -/
theorem CountedShapedModuleCallRefines.cons_of_letsAll
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {Q : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} (callee : Decl .impure)
    (claim : CountedShapedModuleCallRefines program runtime projectionIds primitives shapes Q
      function declaration code)
    (bodies : bodiesCallBesides callee.name Q = true)
    (calls : letsAll (letCallsBesides callee.name) code = true) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives shapes (callee :: Q)
      function declaration code :=
  claim.of_restrict (S := (· ≠ callee.name)) (T := fun _ => False)
    (fun d member named =>
      (List.mem_cons.mp member).resolve_left fun same => named (congrArg (·.name) same))
    (fun d member _ body value => by
      have checked := List.all_eq_true.mp bodies d member
      simp only [value] at checked
      exact Source.Ownership.Invariant.LetsHold.imp (fun _ => letCallsBesides_sound) body
        (letsAll_sound body checked))
    (Source.Ownership.Invariant.LetsHold.imp (fun _ => letCallsBesides_sound) code
      (letsAll_sound code calls))
    (fun _ none => none.elim)

/-- The typed calls of `moduleShapedCalls primitives shapes (g :: Q) g` are counted runs at
headroom `0` (`CountedCallsRefine`) over a call table `functions` that maps the name of `g` to
`function`, when `function` refines the body `code` of `g` with the counts at the module `g :: Q`,
no declaration of `Q` has the name of `g`, no parameter of `g` is void (so that the arguments of
the C function are all the arguments, `nonvoidEntries_of_nonvoid`), and no primitive call answers
a name that `functions` maps. -/
theorem CountedShapedModuleCallRefines.countedCallsRefine_cons
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {g : Decl .impure}
    {Q : List (Decl .impure)} {code : Code .impure}
    (claim :
      CountedShapedModuleCallRefines program runtime projectionIds primitives shapes (g :: Q)
        function g code)
    (value : g.value = .code code)
    (distinct : ∀ d ∈ Q, d.name ≠ g.name)
    (nonvoid : ∀ parameter ∈ g.params.toList, parameter.type.isVoid = false)
    {functions : Name → Option Clight.Function}
    (lookup : functions g.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds (g :: Q) functions 0
      (moduleShapedCalls primitives shapes (g :: Q) g) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, rfl, shaped, below⟩ := typedCall
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, named, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · have d_eq : d = g := by
      rcases List.mem_cons.1 member with same | inQ
      · exact same
      · exact absurd named (distinct d inQ)
    subst d_eq
    cases Option.some.inj (lookup.symm.trans mapped)
    cases value.symm.trans bodyValue
    refine ⟨fun _ => rfl, ?_⟩
    have run := claim arguments state entryState bodyState result
      (typed d (List.mem_cons.2 (Or.inl rfl)) rfl) shaped
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls (d :: Q))))
        (primitives.closeCalls (d :: Q)).call _ _ _).trans bound)
      execution
    rw [nonvoidEntries_of_nonvoid nonvoid] at run
    exact CountedClightCallRun.mono
      (fun resultTyped _ => ⟨d, List.mem_cons.2 (Or.inl rfl), rfl, resultTyped⟩)
      (Nat.le_refl 0) (Nat.le_refl 0) run

/-- **A wrapper of a declaration of a module refines in the model of the closed calls of the module,
with the counts (compiler IR → C refinement).** Let `function` refine the body `code` of `g` with the counts at
the module `g :: Q` from arguments with the parameter shapes `calleeShapes`
(`CountedShapedModuleCallRefines`, from a claim at `Q` by
`CountedShapedModuleCallRefines.of_restrict`), let no declaration of `Q` have the name of `g` and no
parameter of `g` be void, let `functions` map the name of `g` to `function` and no primitive call
answer a name that `functions` maps, and let `ready` be a `ReadyCallee` of `declaration` for the
module `g :: Q`, whose name no declaration of `g :: Q` has, over a checked program assembled from
its certificate, whose body is `let y := g arguments; return x`, with arguments that fit the
parameters of `g` from the shapes `callerShapes` (`argumentsFit`). Then the lowered function of
`ready` refines its body in the model of the closed calls of `g :: Q`, from typed arguments with the
parameter shapes of `callerShapes`, from every caller memory
with `CountsReady 0`: the counted simulation of the body at headroom `0`
(`CalleeBodyReadyAt.countedClightCallRun_zero`) under the calls of `g` on shaped arguments
(`exec_moduleShapedCalls_of_wrapper`), whose typed calls are counted runs
(`CountedShapedModuleCallRefines.countedCallsRefine_cons`); the calls from the arguments that the C
functions take are asked only when a declaration of the module has the name of the body's
declaration, which none has. -/
theorem CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {calleeShapes callerShapes : ShapeContext} {function : Clight.Function}
    {g declaration : Decl .impure} {Q : List (Decl .impure)} {code : Code .impure}
    (claim :
      CountedShapedModuleCallRefines program runtime projectionIds primitives calleeShapes
        (g :: Q) function g code)
    (value : g.value = .code code)
    (distinct : ∀ d ∈ Q, d.name ≠ g.name)
    (nonvoid : ∀ parameter ∈ g.params.toList, parameter.type.isVoid = false)
    {functions : Name → Option Clight.Function}
    (lookup : functions g.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none)
    (checkedProgramInput : program.input = certified.program)
    (ready :
      ReadyCallee certified program runtime projectionIds (g :: Q)
        (primitives.withPartialApply (GlobalInfo.ofDecls (g :: Q))) functions declaration)
    (outside : ∀ d ∈ g :: Q, d.name ≠ declaration.name)
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    (code_eq : ready.callee.code = .let decl (.return x))
    (call_eq : decl.value = .fap g.name arguments)
    (fit : argumentsFit callerShapes calleeShapes g.params.toList arguments.toList = true) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives callerShapes (g :: Q)
      ready.callee.lowered.function declaration ready.callee.code := by
  intro values state entryState bodyState result typed shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  obtain ⟨callee, rfl, baseContext_eq, _, bodyReady⟩ := ready
  dsimp only at code_eq ⊢
  have invariant := HeapInvariant.bindParams_enter shaped below bound
  rw [code_eq] at execution
  have restricted := exec_moduleShapedCalls_of_wrapper call_eq fit invariant execution
  rw [← code_eq] at restricted
  exact CalleeBodyReadyAt.countedClightCallRun_zero checkedProgramInput
    (fun _ _ _ _ _ call => call.1)
    (claim.countedCallsRefine_cons value distinct nonvoid lookup primitiveCalls) callee
    (fun ⟨d, member, same⟩ _ => (outside d member same).elim)
    baseContext_eq bodyReady typed
    ((Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls (g :: Q))))
      (moduleShapedCalls primitives calleeShapes (g :: Q) g) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls (g :: Q))))
        (primitives.closeCalls (g :: Q)).call _ _ _).symm.trans bound))
    restricted

end CertiLean.CompCert.V318.Concrete.Runtime
