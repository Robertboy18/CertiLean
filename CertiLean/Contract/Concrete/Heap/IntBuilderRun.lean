/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Concrete.Heap.IntBuilderSite
public import CertiLean.Contract.Concrete.Heap.WarmCountedSuffix
public import CertiLean.Simulation.Concrete.Heap.Int.BuilderEntry

/-!
# The warm call rule for a caller of an arithmetic constructor builder

`Site.callRun` proves that the generated function of `callee` runs as a Clight call at warm
statics (`ClightCallRunAtWarm (WithCounts 0 good) warm`) from `image.source` to
`Model.leave image.source bodyState` with the result `result`, when `callee.code = s.code` for a
site `s` whose call is `.fap builder.name args` of a code declaration `builder` of `P`, and:

* `program.input = certified.program` for a `Program.Certificate` `certified` at
  `LP64ClightContext.context`, and `callee.baseContext = resolved.context runtimeBoundary`;
* `good` satisfies `DropsKeeps projectionIds good` and `KeepsLetAssign good`, and every state that
  `good` relates ties the mpz ghost (`ties`);
* `Retaining.split? s.call.fvarId s.body = some (s.fields, s.rest)`, `s.sourceCheck` and
  `s.targetCheck` hold, the names of `P` are distinct and its bodies are `DelFree`;
* the names with a stored value are in `reads` and are neither standard externs nor in
  `functions`;
* `warm` is transported and monotone (`WarmTransport`, `WarmMono`), the statics are placed and the
  once cells warm in every world that satisfies `warm`, the static and once reads of the closed
  primitives keep the state and return the values `value`, and the values of the cells have their
  generated types;
* the calls of `P` through `functions` refine their source calls (`length`, `entries`);
* `image` is a well-formed `HeapImage` in which no object is referenced twice by the fields of the
  image (`ImageUnshared image []`), the arguments are typed, and from `Model.enter image.source` the
  source binds the parameters and runs `callee.code` to `.returned result bodyState` under the
  closed primitives `(Source.Model.prims.withWarmCells stored).closeCalls P`.

The proof joins `BodyModule.intBuilderPrefix` for the inputs,
`BodyModule.retainedPresentApplication` for the call, the optional release and the retained
fields, and `CalleeBodyReadyWith.warmCountedSuffix` for the suffix.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement
open CertiLean.EndToEnd

/-- The warm call rule for a non-recursive caller of an arithmetic
builder. The helper runs in its own closed module. The input image supplies
the ownership facts for the prefix, and the ordinary counted simulation
takes over after the last projected field is retained. -/
theorem Site.callRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {module : BodyModule program functions}
    {profile : BodyProfile program runtime projectionIds runtimeHeader
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))}
    {good : BlockAllocation → Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) (extraLet : KeepsLetAssign good) {ghost : MpzGhost}
    (ties : ∀ {allocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State},
      good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {s : Site} {builder : Decl .impure} {m : Code .impure} {reads : List Name}
    {args : Array (Arg .impure)} {index : Nat} {indices : Name → Nat} {w : BodyWitness}
    (shape : callee.code = s.code)
    (callEq : s.call.value = .fap builder.name args)
    (parsed : Retaining.split? s.call.fvarId s.body = some (s.fields, s.rest))
    (mem : builder ∈ P) (unique : (P.map (·.name)).Nodup) (isCode : builder.value = .code m)
    (source : s.sourceCheck P reads callee.declaration.params.toList builder m = true)
    (target : s.targetCheck profile module P callee indices index w = true)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → DelFree body)
    {stored : Name → Option Runtime.Value}
    (storedReads : ∀ f, (stored f).isSome = true → f ∈ reads)
    (externs : ∀ name info cName, (stored name).isSome = true →
      Direct.requireFunction callee.directContext name = .ok info →
        info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    {value : Name → Runtime.Value}
    (placed : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
      (StaticValues.mk module.statics value).PlacedAt callee.directContext program.input reserved
        allocation memory)
    (staticReads : ∀ entry ∈ module.statics, ∀ {args s t v},
      ((Source.Model.prims.withWarmCells stored).closeCalls P).call entry.1 args s t v →
        t = s ∧ v = value entry.1)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
      (OnceStatics.mk (module.cells.map fun entry => (entry.1, entry.2.2)) value).Warm
        program.input reserved allocation memory)
    (onceReads : ∀ entry ∈ module.cells, ∀ {args s t v},
      ((Source.Model.prims.withWarmCells stored).closeCalls P).call entry.1 args s t v →
        t = s ∧ v = value entry.1)
    (length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (entries : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        countedBigArguments P name arguments state →
          EntriesRun (ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds)
            P name function resultTyped arguments state finalState result) P functions
          ((Source.Model.prims.withWarmCells stored).closeCalls P).call)
    {image : HeapImage} (wellFormed : image.WellFormed)
    (unshared : Source.Ownership.Invariant.ImageUnshared image [])
    {arguments : List Runtime.Value} {entryState bodyState : Runtime.State} {result : Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound : bindParams (Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
      callee.declaration.params.toList arguments (Source.Model.enter image.source) = some entryState)
    (execution : Exec (Runtime.model ((Source.Model.prims.withWarmCells stored).closeCalls P))
      .empty entryState callee.code (.returned result bodyState)) :
    ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) image.source
      (Source.Model.leave image.source bodyState) result := by
  simp only [sourceCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at source
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨outside, unread⟩, builderCheck⟩, borrowed⟩, fresh⟩, limit⟩,
    params⟩, prefixOK⟩, ordered⟩, line⟩, big⟩ := source
  simp only [targetCheck, Bool.and_eq_true] at target
  obtain ⟨⟨⟨⟨inputs, present⟩, holes⟩, cont⟩, noHoles⟩ := target
  obtain ⟨checked, dropReady⟩ := Site.continuationReady (certified := certified) cont noHoles
  have returns := callee.returnTypesReady
  rw [shape] at returns
  have suffixReturns := Site.returns parsed returns
  have directContext_eq : callee.directContext = {
      resolved.context runtimeBoundary with currentFunction := callee.declaration.name,
                                             currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [directContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  let p := (Source.Model.prims.withWarmCells stored).closeCalls P
  have preserve : p.KeepsBig := by
    have base := (Source.Model.prims_keepsBig.withWarmCells stored).withPartialApply
      (GlobalInfo.ofDecls P)
    exact base.closedCall base.call free (fun _ _ _ _ _ h => h)
  have smaller : 1 + (s.fields.length + s.fields.length) < 2 ^ 31 := by omega
  have site := IntBuilder.member storedReads mem unique outside unread isCode builderCheck
    borrowed preserve (fun h => h) callEq
    (fun z mem => of_decide_eq_true (List.all_eq_true.mp fresh z mem)) smaller
  have boundHeap : entryState.heap = image.source.heap := (Runtime.State.heap_next_of_bindParams bound).1
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  refine ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := p)
    (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
    (warm := fun reserved allocation memory =>
      warm reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
    (invariant := some (Before none (s.drops P)
      (s.fields.length + s.fields.length + s.temp.toList.length)))
    ?_ bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext image.source) bound)
    (fun _ _ _ _ _ => Before.ofImageBinding wellFormed unshared bound limit params)
    (fun _ _ _ _ _ relation both extension preserved =>
      ⟨both.1.of_bindParams relation bound extension preserved,
        keeps.keeps.heap (keeps.keeps.preserve both.2 relation extension preserved) boundHeap⟩)
    execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary relation holds
    reservedValid ⟨warmed, reservedValid⟩ related casted
  rintro reserved _ memory _ ⟨callerWarm, valid⟩ entryLocals _ rootAllocation extension
  have rootWarm : warm reserved rootAllocation memory :=
    transport _ _ _ _ _ callerWarm extension (Memory.State.PreservesReservedBlocks.refl _ _)
  have warmEntries :=
    CallsRefineWith.imp
      (run' := fun name function resultTyped arguments state finalState result =>
        countedBigArguments P name arguments state →
          EntriesRun (ClightCallRunAt
            (fun callAllocation callState callMemory =>
              WithCounts 0 good callAllocation callState callMemory ∧
                RootFrame.WarmWithin warm reserved memory callee.declaration.type
                  entryLocals rootAllocation callAllocation callState callMemory)
            program runtime projectionIds) P name function resultTyped arguments state
            finalState result)
      entries fun _ _ _ _ _ _ _ ran held =>
        (ran held).imp fun _ run => ClightCallRunAtWarm.within transport mono run
  have filled : ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident},
      (name, type, slot, cell) ∈ module.cells → ∀ {init : Clight.Ident} {initBlock : Block},
        (Global.ofProgram program.input).findSymbol init = some initBlock →
          RootFrame.OnceFilled (some ⟨reserved, memory, callee.declaration.type⟩) program.input
            rootAllocation (value name) slot cell init :=
    fun mem => fun symbol => RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
      (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) mem) valid symbol
  rw [shape]
  refine BodyModule.intBuilderPrefix checkedProgramInput compatibility (calls_closed storedReads)
    smaller prefixOK inputs valueTyped filled onceReads keeps.keeps rootWarm
    (CallsRefineOn.ofEntries length warmEntries) ?_
  refine BodyModule.retainedPresentApplication (profile := profile) (witness := w)
    checkedProgramInput compatibility directTarget
    rfl rfl present dropReady ties keeps.keeps rootWarm warmEntries site parsed ordered checked
    (fun hole mem => False.elim (by simp [List.isEmpty_iff.mp holes] at mem)) keeps extraLet ?_
  intro ready
  exact CalleeBodyReadyWith.warmCountedSuffix keeps ties checkedProgramInput baseContext_eq
    storedReads line big suffixReturns (ready.withWarmCells externs unmapped) rootWarm
    (placed rootWarm) staticReads valueTyped filled onceReads preserve length warmEntries

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
