/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Call
public import CertiLean.Simulation.Concrete.Heap.Covered.LeafModule

/-!
# The check of a covered body with extern `let`s in front

* `LeafExternsChecked … extern`: every `let` that the extern check `extern` accepts has the
  premises of the `primLet` constructor of `CoveredLeafReady` that do not read the owned locals:
  an `ExternCallLet` that is not a self tail call, on the locals the check returns, with the
  parameter types and the result type of the module, `Prim` steps that keep the state or
  allocate one big number and return no scalar, no declaration of the module with a body, and,
  at every owned locals, frame and headroom with room above the count 1, call runs under the
  counts, `LeafCovered` and `extra`.
* `checkLeafBodyAt projections … fuel budget steps owned code`: at most `steps` `let`s, each
  binding a local whose name no owned local has, that `extern` accepts at a positive `budget` or,
  when `projections` is `true`, that project a field at an object type, followed by a body that
  passes `checkCoveredBody` with `fuel` and `budget`. `checkLeafBody` is `checkLeafBodyAt false`.
* `checkLeafBodyAt_sound`: every body that passes `checkLeafBodyAt projections`, with an extern
  check that is `LeafExternsChecked` and a covered check whose accepted bodies are
  `CoveredRunReady` from a headroom `start` at least `budget` (the conclusion of
  `checkCoveredBody_sound`, raised), is `CoveredLeafReady` from `start`, when `projections` is
  `false` or the projection facts of `CoveredLeafReady.projection` hold. `checkLeafBody_sound`
  is the case `false`.
* `leafExtern profile module P directContext caller`: the extern check that accepts a `let` of a
  full application `f xs` on locals whose type is represented as `lean_object *`, where the
  emitter calls `f` as a standard extern and the `let` passes `BodyModule.checkCallAt` at the
  first call target named `f`, with the locals `xs`. `leafExtern_elim`: every `let` it accepts is an
  `ExternCallLet` that is not a self tail call, on those locals, with the parameter types of the
  module, `Prim` steps of the source model and a type emitted as `lean_object *`.

* `ModuleCallRunAt.of_lookup`: a call run reads the function map only at the called name.

* `CoveredLeafModule.of_checked projections`: at the premises of `CoveredModule.of_checked`, a
  module whose every body passes `checkLeafBodyAt projections` within the cost of its signature,
  with a call check that is `CoveredCallsChecked` and an extern check that is
  `LeafExternsChecked`, is a `CoveredLeafModule`; the projection facts come from the premises
  `lets` and the generated callees.
* `CoveredLeafModule.exists_of_callees projections`: a module whose every declaration has a
  generated callee whose body passes `checkLeafBodyAt projections` within its cost, with the call
  check of a call table and an extern check per callee that is `LeafExternsChecked`, has
  signatures that make it a `CoveredLeafModule` (as `CoveredModule.exists_of_callees`).

It covers every program, every extern check with the premises and every body of that shape.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `LeafExternsChecked program runtime projectionIds primitives directContext caller P functions
extra extern`: every `let y := f xs; next` that `extern` accepts with the locals `ids` has the
premises of the `primLet` constructor of `CoveredLeafReady` that do not read the owned locals:
an extern call of the generated function `caller` (`ExternCallLet`) that is not a self tail call,
on the locals `ids`, with the parameter types of the declarations of `P` named `f`, results of
the `let`'s type at the result types of `P`, `Prim` steps that do not return their only argument,
keep the state with a result that names no heap address or allocate one big number and return a
scalar only into a local of no object type, no declaration of `P` named `f` with a body, and, at
every owned locals `owned`, frame `frame` and `headroom` with room above the count 1, typed calls
that are call runs under the counts at `headroom`, `LeafCovered` and `extra`. -/
def LeafExternsChecked (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (extern : LetDecl .impure → Code .impure → Option (List FVarId)) : Prop :=
  ∀ {declaration : LetDecl .impure} {next : Code .impure} {ids : List FVarId},
    extern declaration next = some ids →
    ∃ call : ExternCallLet program directContext caller functions declaration,
      Direct.isTailCall directContext (.let declaration next) = false ∧
        call.arguments.toList = ids.map (fun id => (.fvar id : Arg .impure)) ∧
        (∀ d ∈ P, d.name = call.name →
          CallParameterTypes directContext call.arguments.toList d.params.toList) ∧
        (∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            ModuleResultTyped P call.name result → GeneratedValueType result declaration.type) ∧
        (∀ (values : List CertiLean.Runtime.Value)
            (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
            primitives.call call.name values state finalState result →
              CertiLean.Source.Model.Prim call.name values state finalState result ∧
                ¬ (finalState = state ∧ values = [result])) ∧
        (∀ (values : List CertiLean.Runtime.Value)
            (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
            primitives.call call.name values state finalState result →
              (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
                ∃ n, (finalState, result) =
                  state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) ∧
        (∀ (values : List CertiLean.Runtime.Value)
            (state finalState : CertiLean.Runtime.State) (scalar : CertiLean.Runtime.Scalar),
            primitives.call call.name values state finalState (.scalar scalar) →
              ScalarLocal directContext declaration.fvarId) ∧
        (∀ d ∈ P, d.name = call.name → ∀ body, d.value ≠ .code body) ∧
        ∀ (owned : List FVarId) (frame : List CertiLean.Runtime.Value) (headroom : Nat),
          1 + headroom < 2 ^ 31 → ∀ arguments state finalState result,
            typedCalls P primitives.call call.name arguments state finalState result →
              ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
                  CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
                    extra allocation state memory)
                program runtime projectionIds P functions call.name arguments state finalState
                result

/-- The extern check that accepts no `let` is `LeafExternsChecked`, at every module, function
map and premise `extra`. -/
theorem LeafExternsChecked.none {caller : Clight.Function} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} :
    LeafExternsChecked program runtime projectionIds primitives directContext caller P functions
      extra fun _ _ => none :=
  fun found => nomatch found

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq

/-- The check of a covered body with extern and projection `let`s in front, in the direct context
`context`, with the call check `call` and the extern check `extern`: at most `steps` `let`s, each
binding a local whose name no owned local has (compared by the UTF-8 bytes of the names), that
`extern` accepts at a positive `budget`, the local then owned, or, when `projections` is `true`,
that project a field (`oproj`) at an object type, the local then borrowed; followed by a body that
passes `checkCoveredBody` with `fuel` and `budget` on the owned locals. -/
def checkLeafBodyAt (projections : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (extern : LetDecl .impure → Code .impure → Option (List FVarId)) (fuel budget : Nat) :
    Nat → List FVarId → Code .impure → Bool
  | 0, owned, code => checkCoveredBody context call fuel budget owned code
  | steps + 1, owned, code =>
      (match code with
        | .let declaration next =>
            ((extern declaration next).isSome && decide (0 < budget) &&
                decide (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) &&
                checkLeafBodyAt projections context call extern fuel budget steps
                  (declaration.fvarId :: owned) next) ||
              (projections &&
                match declaration.value with
                | .oproj _ _ =>
                    Direct.isObjectType declaration.type &&
                      decide (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) &&
                      checkLeafBodyAt projections context call extern fuel budget steps owned
                        next
                | _ => false)
        | _ => false) ||
        checkCoveredBody context call fuel budget owned code

/-- The check of a covered body with extern `let`s in front, in the direct context `context`, with
the call check `call` and the extern check `extern`: at most `steps` `let`s that `extern` accepts,
at a positive `budget`, each binding a local whose name no owned local has (compared by the UTF-8
bytes of the names), the local then owned, followed by a body that passes `checkCoveredBody` with
`fuel` and `budget` on the owned locals. It is `checkLeafBodyAt false`. -/
def checkLeafBody (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (extern : LetDecl .impure → Code .impure → Option (List FVarId)) (fuel budget : Nat) :
    Nat → List FVarId → Code .impure → Bool :=
  checkLeafBodyAt false context call extern fuel budget

end ByteComparisons

/-- **Soundness of `checkLeafBodyAt`, for all programs.** For every extern check `extern` that is
`LeafExternsChecked` (`externs`) and every call check `call` whose accepted bodies are
`CoveredRunReady` from a headroom `start` at least `budget` (`covered`, `within`; the conclusion
of `checkCoveredBody_sound` raised by `CoveredRunReady.mono`), every body with the result
representation that passes `checkLeafBodyAt projections` on `owned` is `CoveredLeafReady` on
`owned` from `start`: each accepted extern `let` is a `primLet` with the premises of `externs`,
the positive headroom from `0 < budget` and the fresh local from the name check; each accepted
projection `let` is a `projection` with the facts of `projectionFacts` (asked only when
`projections` is `true`); and the body after them is `covered`. -/
theorem checkLeafBodyAt_sound {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {extern : LetDecl .impure → Code .impure → Option (List FVarId)}
    {projections : Bool} {fuel budget finalHeadroom start : Nat}
    (externs :
      LeafExternsChecked program runtime projectionIds primitives directContext caller P
        functions extra extern)
    (covered :
      ∀ {owned : List FVarId} {code : Code .impure},
        ReturnTypeReadiness.CodeReady directContext returnType code →
        checkCoveredBody directContext call fuel budget owned code = true →
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom start owned code)
    (within : budget ≤ start)
    (projectionFacts :
      projections = true →
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
          Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
          program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
          Nonempty
            (OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
              (model := clightModel program runtime)
              (clightContext := LP64ClightContext.context)
              directContext caller) ∧
          RuntimeRefinement.NatLiteralTargetCompatibility directContext
            LP64ClightContext.context) :
    ∀ {steps : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkLeafBodyAt projections directContext call extern fuel budget steps owned code = true →
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra start owned code
  | 0, _, _, ready, checked =>
      .covered (covered ready (by simpa only [checkLeafBodyAt] using checked))
  | steps + 1, owned, code, ready, checked => by
      simp only [checkLeafBodyAt, Bool.or_eq_true] at checked
      rcases checked with front | rest
      · cases code with
        | «let» declaration next =>
          cases ready with
          | letDecl nextReady =>
            simp only [Bool.or_eq_true] at front
            rcases front with front | front
            · simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at front
              obtain ⟨⟨⟨⟨ids, accepted⟩, positive⟩, fresh⟩, nextChecked⟩ := front
              obtain ⟨externCall, notTail, arguments_eq, parameterTypes, resultTyped, prim, grows,
                  resultBoxed, noBody, calls⟩ := externs accepted
              exact .primLet externCall notTail arguments_eq parameterTypes resultTyped prim grows
                resultBoxed (Nat.lt_of_lt_of_le positive within) noBody
                (calls owned frame _) fresh
                (checkLeafBodyAt_sound externs covered within projectionFacts nextReady
                  nextChecked)
            · simp only [Bool.and_eq_true] at front
              obtain ⟨enabled, shaped⟩ := front
              obtain ⟨projectionIds_eq, certificate, composites_eq, ⟨functionNames⟩,
                  compatibility⟩ := projectionFacts enabled
              split at shaped
              · rename_i valueShape
                simp only [Bool.and_eq_true, decide_eq_true_eq] at shaped
                obtain ⟨⟨objectType, fresh⟩, nextChecked⟩ := shaped
                exact .projection projectionIds_eq certificate composites_eq functionNames
                  compatibility valueShape objectType fresh
                  (checkLeafBodyAt_sound externs covered within projectionFacts nextReady
                    nextChecked)
              · cases shaped
        | _ => simp at front
      · exact .covered (covered ready rest)

/-- **Soundness of `checkLeafBody`, for all programs.** For every extern check `extern` that is
`LeafExternsChecked` (`externs`) and every call check `call` whose accepted bodies are
`CoveredRunReady` from a headroom `start` at least `budget` (`covered`, `within`; the conclusion
of `checkCoveredBody_sound` raised by `CoveredRunReady.mono`), every body with the result
representation that passes `checkLeafBody` on `owned` is `CoveredLeafReady` on `owned` from
`start`: `checkLeafBodyAt_sound` at `projections = false`, which takes no projection fact. -/
theorem checkLeafBody_sound {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {extern : LetDecl .impure → Code .impure → Option (List FVarId)}
    {fuel budget finalHeadroom start : Nat}
    (externs :
      LeafExternsChecked program runtime projectionIds primitives directContext caller P
        functions extra extern)
    (covered :
      ∀ {owned : List FVarId} {code : Code .impure},
        ReturnTypeReadiness.CodeReady directContext returnType code →
        checkCoveredBody directContext call fuel budget owned code = true →
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom start owned code)
    (within : budget ≤ start) :
    ∀ {steps : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkLeafBody directContext call extern fuel budget steps owned code = true →
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra start owned code :=
  fun ready checked =>
    checkLeafBodyAt_sound externs covered within
      (fun enabled => absurd enabled Bool.false_ne_true) ready checked

/-- `ModuleCallRunAt` reads the function map only at the called name: a run over `functions` is
a run over every map `functions'` with the same entry at the name. -/
theorem ModuleCallRunAt.of_lookup
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {P : List (Decl .impure)} {functions functions' : Name → Option Clight.Function} {name : Name}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (same : functions' name = functions name)
    (run :
      ModuleCallRunAt good program runtime projectionIds P functions name arguments state
        finalState result) :
    ModuleCallRunAt good program runtime projectionIds P functions' name arguments state
      finalState result := by
  intro function lookup
  exact run function (same.symm.trans lookup)

/-- The locals of a list of arguments that are all locals. -/
def argumentLocals : List (Arg .impure) → Option (List FVarId)
  | [] => some []
  | .fvar id :: rest => (argumentLocals rest).map (id :: ·)
  | _ :: _ => none

/-- The arguments whose locals `argumentLocals` finds are those locals. -/
theorem argumentLocals_eq {arguments : List (Arg .impure)} {ids : List FVarId}
    (found : argumentLocals arguments = some ids) :
    arguments = ids.map fun id => (.fvar id : Arg .impure) := by
  induction arguments generalizing ids with
  | nil => cases found; rfl
  | cons argument rest ih =>
    cases argument with
    | fvar id =>
      simp only [argumentLocals, Option.map_eq_some_iff] at found
      obtain ⟨tail, tailFound, rfl⟩ := found
      rw [ih tailFound, List.map_cons]
    | _ => simp [argumentLocals] at found

/-- Whether the emitter calls `name` as a standard extern in the direct context `directContext`. -/
def externMode (directContext : Direct.Context) (name : Name) : Bool :=
  match Direct.requireFunction directContext name with
  | .ok info =>
      match info.callMode with
      | .standardExtern _ => true
      | _ => false
  | .error _ => false

/-- A `let` of a call that passes `BodyModule.checkCallAt` is not a self tail call. -/
theorem BodyModule.checkCallAt_notTail {runtimeHeader : Program.HeaderBoundary}
    {functions : Name → Option Clight.Function}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)} {caller : Clight.Function}
    {index : Nat} {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkCallAt profile P directContext caller index declaration next = true) :
    Direct.isTailCall directContext (.let declaration next) = false := by
  unfold BodyModule.checkCallAt BodyModule.checkCallUsing at checked
  split at checked
  · split at checked
    · split at checked
      · split at checked
        · split at checked
          · simp only [Bool.and_eq_true] at checked
            obtain ⟨⟨⟨⟨⟨⟨⟨_, notTail⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
            simpa using notTail
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- The extern check of the leaf `let`s at the profile `profile` and the call table `module`: a
`let` of a full application `f xs` whose type is represented as `lean_object *`, where the emitter
calls `f` as a standard extern, every argument is a local and the `let` passes
`BodyModule.checkCallAt` at the first call target named `f` (names compared by their UTF-8 bytes),
is accepted with the locals `xs`. -/
def leafExtern {runtimeHeader : Program.HeaderBoundary} {functions : Name → Option Clight.Function}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (declaration : LetDecl .impure)
    (next : Code .impure) : Option (List FVarId) :=
  match declaration.value with
  | .fap name arguments =>
      match module.targets.findIdx? fun target => Utf8.Name.bytesEq target.name name with
      | some index =>
          if Direct.isObjectType declaration.type && externMode directContext name &&
              module.checkCallAt profile P directContext caller index declaration next then
            argumentLocals arguments.toList
          else none
      | none => none
  | _ => none

/-- **The facts of a `let` that `leafExtern` accepts, for all programs.** A `let` that `leafExtern`
accepts with the locals `ids` is an `ExternCallLet` that is not a self tail call, on the locals
`ids`, with the parameter types of the declarations of `P` with its name, extern steps that are
`Prim` steps of the source model, and a type emitted as `lean_object *`
(`BodyModule.checkCallAt_elim`; the ordinary call is excluded by `externMode`). -/
theorem leafExtern_elim {runtimeHeader : Program.HeaderBoundary}
    {functions : Name → Option Clight.Function}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)} {caller : Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {ids : List FVarId}
    (found : leafExtern profile module P directContext caller declaration next = some ids) :
    ∃ call : ExternCallLet program directContext caller functions declaration,
      Direct.isTailCall directContext (.let declaration next) = false ∧
        call.arguments.toList = ids.map (fun id => (.fvar id : Arg .impure)) ∧
        (∀ d ∈ P, d.name = call.name →
          CallParameterTypes directContext call.arguments.toList d.params.toList) ∧
        (∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            CertiLean.Source.Model.Prim call.name arguments state finalState result) ∧
        Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer := by
  unfold leafExtern at found
  split at found
  · rename_i name arguments valueShape
    split at found
    · split at found
      · rename_i checked
        simp only [Bool.and_eq_true] at checked
        obtain ⟨⟨objectType, mode⟩, callChecked⟩ := checked
        refine BodyModule.checkCallAt_elim callChecked (fun call _ _ _ => ?_)
          (fun call parameterTypes _ modeled _ => ?_)
        · have same : call.name = name :=
            (LetValue.fap.inj (call.value_eq.symm.trans valueShape)).1
          unfold externMode at mode
          rw [← same, call.infoRequired] at mode
          simp [call.callMode] at mode
        · obtain ⟨-, sameArguments⟩ := LetValue.fap.inj (call.value_eq.symm.trans valueShape)
          exact ⟨call, BodyModule.checkCallAt_notTail callChecked,
            by rw [sameArguments]; exact argumentLocals_eq found,
            CallParameterTypes.of_checkModule parameterTypes, modeled,
            Direct.ofImpureType_of_isObjectType _ objectType⟩
      · cases found
    · cases found
  · cases found

/-- **A module whose bodies pass the check with extern `let`s in front is a `CoveredLeafModule`,
for all programs.** At the premises of `CoveredModule.of_checked`, when the body of every
signature passes `checkLeafBodyAt projections` on its owned parameters within a budget at most the
cost of the signature, with a call check that is `CoveredCallsChecked` and an extern check that is
`LeafExternsChecked` at its generated function (`checked`), the module is a `CoveredLeafModule`
at the function map `functions` and the premise `extra` (`checkLeafBodyAt_sound`, whose body after
the `let`s in front is `CoveredRunReady` by `checkCoveredBody_sound` raised to the cost by
`CoveredRunReady.mono`, and whose projection facts are the first three of `lets`, the emitted
function names of the generated callee and the Nat literal target compatibility of its
declaration). -/
theorem CoveredLeafModule.of_checked (projections : Bool) {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (input_eq : program.input = certified.program)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none)
    (distinct : ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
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
    (checked : ∀ name signature, signatures name = some signature →
      ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (extern : LetDecl .impure → Code .impure → Option (List FVarId))
        (fuel budget steps : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures call ∧
        LeafExternsChecked program runtime projectionIds primitives
          signature.callee.directContext signature.callee.lowered.function P functions extra
          extern ∧
        checkLeafBodyAt projections signature.callee.directContext call extern fuel budget steps
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    CoveredLeafModule projectionIds primitives P functions extra signatures where
  input_eq := input_eq
  declaration_eq := declaration_eq
  primitive := primitive
  distinct := distinct
  ready name signature signature_eq frame headroom := by
    obtain ⟨call, extern, fuel, budget, steps, within, calls, externs, body⟩ :=
      checked name signature signature_eq
    have directContext_eq :
        signature.callee.directContext = {
          resolved.context runtimeBoundary with
          currentFunction := signature.callee.declaration.name
          currentParameters := signature.callee.declaration.params } := by
      rw [signature.callee.context_eq, signature.baseContext_eq]
    exact checkLeafBodyAt_sound externs
      (fun ready accepted =>
        (checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
          decrementHeader lets ⟨⟨_, directContext_eq⟩, literals.1, literals.2⟩ constructors calls
          headroom ready accepted).mono (Nat.add_le_add_left within headroom))
      (Nat.le_trans within (Nat.le_add_left _ _))
      (fun _ => ⟨lets.1, lets.2.1, lets.2.2.1, ⟨signature.callee.functionNames⟩,
        programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl⟩)
      signature.callee.returnTypesReady body

/-- **A module whose declarations have generated callees whose bodies pass the check with extern
`let`s in front has signatures that make it a `CoveredLeafModule`, for all programs.** As
`CoveredModule.exists_of_callees`, with `checkLeafBodyAt projections` in place of
`checkCoveredBody`: every declaration `d` of `P` has a generated callee whose body passes
`checkLeafBodyAt projections` with the call check of the call table `module` and the extern check
`extern callee` within a budget at most `costs d.name` (`callees`), and every extern check
`extern callee` is `LeafExternsChecked` at the generated function of `callee`, the function map
`externFunctions` and the premise `extra` (`externs`). Then the signatures of
`CountedSignature.exists_of_callees` make `P` a `CoveredLeafModule` at `externFunctions` and
`extra` (`CoveredLeafModule.of_checked projections`). -/
theorem CoveredLeafModule.exists_of_callees (projections : Bool) {P : List (Decl .impure)}
    {functions externFunctions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (callProfile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (costs : Name → Nat)
    (extern :
      GeneratedCallee program runtime → LetDecl .impure → Code .impure → Option (List FVarId))
    (externs : ∀ callee : GeneratedCallee program runtime,
      LeafExternsChecked program runtime projectionIds primitives callee.directContext
        callee.lowered.function P externFunctions extra (extern callee))
    (input_eq : program.input = certified.program)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        ∃ fuel budget steps, budget ≤ costs d.name ∧
          checkLeafBodyAt projections callee.directContext
            (module.coveredCall callProfile P callee costs) (extern callee) fuel budget steps
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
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
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little) :
    ∃ signatures : Name → Option (CountedSignature certified program runtime),
      CoveredLeafModule projectionIds primitives P externFunctions extra signatures ∧
        (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function) ∧
        ∀ name signature, signatures name = some signature →
          (∃ d ∈ P, d.name = name) ∧ signature.cost = costs name := by
  obtain ⟨signatures, declaration_eq, primitive, distinct, good, covers, members, member⟩ :=
    CountedSignature.exists_of_callees (certified := certified) costs
      (fun callee => ∃ fuel budget steps, budget ≤ costs callee.declaration.name ∧
        checkLeafBodyAt projections callee.directContext
          (module.coveredCall callProfile P callee costs) (extern callee) fuel budget steps
          (CertiLean.Runtime.ownedArguments
            (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) callee.code = true)
      (fun d mem => by
        obtain ⟨callee, rfl, base, lookup, checked⟩ := callees d mem
        exact ⟨callee, rfl, base, lookup, checked⟩)
      nodup mapped primitive distinct
  refine ⟨signatures, CoveredLeafModule.of_checked projections input_eq declaration_eq primitive
    distinct includes decrementRefinement incrementHeader decrementHeader lets literals
    constructors ?_,
    members, fun name signature some_eq => ⟨⟨_, member name signature some_eq,
      (good name signature some_eq).2.1⟩, (good name signature some_eq).1⟩⟩
  intro name signature some_eq
  obtain ⟨cost_eq, name_eq, fuel, budget, steps, within, body⟩ := good name signature some_eq
  refine ⟨module.coveredCall callProfile P signature.callee costs, extern signature.callee, fuel,
    budget, steps, ?_, BodyModule.coveredCallsChecked covers declaration_eq
      fun name signature some_eq => (good name signature some_eq).1,
    externs signature.callee, body⟩
  rw [cost_eq, ← name_eq]
  exact within

end CertiLean.CompCert.V318.Concrete.Runtime
