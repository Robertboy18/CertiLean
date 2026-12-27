/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Results
public import CertiLean.Contract.Deep.FieldsRun

/-!
# Bodies with checked drops and per-body lists of locals and depths

The local checks of `MpzGhost.Framed.deepSetsBodiesRefineOn` at a list `sets.deep d code` of
locals and depths chosen for each declaration `d` with a body `code`, decided by one Bool check of
the module (`deepSetsModule`):

* `deepZero`, `mem_deepZero`: the locals of depth `0`;
* `deepSetsBigLet`, `deepSetsBigLet_sound`: a `let` whose destination is no local of a list, of a
  big value, or of a call of a name of `names` on locals of the list;
* `deepSetsLet`, `deepSetsLet_sound`: every pair at the destination of a `let` has depth `0` and
  the `let` passes `deepSetsBigLet` at the locals of depth `0`, or the `let` projects a local
  with the depth plus one (`DeepFieldLet.of_depths`);
* `deepArgumentsAt`, `deepSetsCalls`, `deepSetsArguments_of_calls`: the calls of a body pass, at
  each parameter of the callee with a depth, a local of the caller with that depth
  (`State.DeepBig.deepParams`);
* `DeepSets`, `deepSetsModule`, `deepSetsModule_sound`: the check of a module;
* `deepSetsModule_deepFieldLets`: the `let`s of a module that passes the check are
  `DeepFieldLet` under every call relation of closed calls of the module;
* `MpzGhost.Framed.deepSetsModuleBodiesRefineOn`: the bodies of a module that passes the check
  refine from the calls of `deepSetsArguments`. It holds for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The locals of the pairs of `deep` at depth `0`. -/
def deepZero (deep : List (FVarId × Nat)) : List FVarId :=
  deep.filterMap fun pair => if pair.2 = 0 then some pair.1 else none

/-- A local is in `deepZero deep` exactly when it has the pair `(objectId, 0)` in `deep`. -/
theorem mem_deepZero {deep : List (FVarId × Nat)} {objectId : FVarId} :
    objectId ∈ deepZero deep ↔ (objectId, 0) ∈ deep := by
  simp only [deepZero, List.mem_filterMap]
  constructor
  · rintro ⟨⟨written, depth⟩, member, found⟩
    by_cases zero : depth = 0
    · subst zero
      simp only [ite_true, Option.some.injEq] at found
      exact found ▸ member
    · simp only [zero, ite_false, reduceCtorEq] at found
  · intro member
    exact ⟨(objectId, 0), member, rfl⟩

/-- `deepSetsBigLet P names drops declaration`: the `let` `declaration` has a destination whose
name no local of `drops` has, a value of `CertiLean.Runtime.bigLetValue P`, or a full
application of a name of `names` whose local arguments have the names of locals of `drops`. -/
def deepSetsBigLet (P : List (Decl .impure)) (names : List Name) (drops : List FVarId)
    (declaration : LetDecl .impure) : Bool :=
  drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
    CertiLean.Runtime.bigLetValue P declaration.value ||
    match declaration.value with
    | .fap name arguments =>
        names.contains name && arguments.toList.all fun argument =>
          match argument with
          | .fvar fvarId => drops.any fun objectId => decide (objectId.name = fvarId.name)
          | _ => true
    | _ => false

/-- A `let` that passes `deepSetsBigLet P names drops` has a destination whose name no local of
`drops` has, or a value that `CertiLean.Runtime.bigLetValue P` accepts, or a value
`.fap callee arguments` with `callee` in `names` and every local argument in `drops`. -/
theorem deepSetsBigLet_sound {P : List (Decl .impure)} {names : List Name} {drops : List FVarId}
    {declaration : LetDecl .impure} (checked : deepSetsBigLet P names drops declaration = true) :
    (∀ objectId ∈ drops, objectId.name ≠ declaration.fvarId.name) ∨
      CertiLean.Runtime.bigLetValue P declaration.value = true ∨
      ∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names ∧
        ∀ ⦃fvarId : FVarId⦄, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ drops := by
  simp only [deepSetsBigLet, Bool.or_eq_true] at checked
  rcases checked with (unread | value) | call
  · exact .inl fun objectId found => of_decide_eq_true (List.all_eq_true.mp unread objectId found)
  · exact .inr (.inl value)
  · refine .inr (.inr ?_)
    split at call
    · next callee arguments value_eq =>
      rw [Bool.and_eq_true] at call
      refine ⟨callee, arguments, value_eq, List.contains_iff_mem.mp call.1, fun fvarId found => ?_⟩
      have entry : (drops.any fun objectId => decide (objectId.name = fvarId.name)) = true :=
        List.all_eq_true.mp call.2 _ found
      obtain ⟨local_, localFound, localSame⟩ := List.any_eq_true.1 entry
      have local_eq : local_ = fvarId := by
        cases local_; cases fvarId; cases of_decide_eq_true localSame; rfl
      exact local_eq ▸ localFound
    · cases call

/-- `deepSetsLet P names deep declaration`: every pair of `deep` at the name of the destination of
`declaration` has depth `0` and the `let` passes `deepSetsBigLet` at the locals of depth `0`, or
the `let` projects a local whose pair in `deep` has the depth plus one. -/
def deepSetsLet (P : List (Decl .impure)) (names : List Name) (deep : List (FVarId × Nat))
    (declaration : LetDecl .impure) : Bool :=
  deep.all fun pair =>
    !decide (pair.1.name = declaration.fvarId.name) ||
      (decide (pair.2 = 0) && deepSetsBigLet P names (deepZero deep) declaration) ||
      match declaration.value with
      | .oproj _ objectId =>
          deep.any fun other =>
            decide (other.1.name = objectId.name) && decide (other.2 = pair.2 + 1)
      | _ => false

/-- If a `let` passes `deepSetsLet P names deep`, then for each pair `(written, depth)` of `deep`
whose local has the name of the destination, either `depth = 0` and the `let` passes
`deepSetsBigLet` at `deepZero deep`, or the value is `.oproj index objectId` with
`(objectId, depth + 1)` in `deep`. -/
theorem deepSetsLet_sound {P : List (Decl .impure)} {names : List Name}
    {deep : List (FVarId × Nat)} {declaration : LetDecl .impure}
    (checked : deepSetsLet P names deep declaration = true) :
    ∀ ⦃written : FVarId⦄ ⦃depth : Nat⦄, (written, depth) ∈ deep →
      written.name = declaration.fvarId.name →
        (depth = 0 ∧ deepSetsBigLet P names (deepZero deep) declaration = true) ∨
          ∃ index objectId, declaration.value = .oproj index objectId ∧
            (objectId, depth + 1) ∈ deep := by
  intro written depth member same
  have test := List.all_eq_true.mp checked (written, depth) member
  simp only [Bool.or_eq_true, Bool.and_eq_true] at test
  rcases test with (unnamed | ⟨zero, big⟩) | projection
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at unnamed
    exact absurd same unnamed
  · exact .inl ⟨of_decide_eq_true zero, big⟩
  · right
    split at projection
    · next index objectId value_eq =>
      obtain ⟨⟨other, otherDepth⟩, otherFound, otherSame⟩ := List.any_eq_true.1 projection
      rw [Bool.and_eq_true] at otherSame
      have other_eq : other = objectId := by
        cases other; cases objectId; cases of_decide_eq_true otherSame.1; rfl
      have depth_eq : otherDepth = depth + 1 := of_decide_eq_true otherSame.2
      exact ⟨index, objectId, value_eq, other_eq ▸ depth_eq ▸ otherFound⟩
    · cases projection

/-- `deepArgumentsAt callee caller parameters arguments`: every local argument at a parameter with
the name of the local of a pair `(objectId, depth)` of `callee` is a local with a pair of that
depth in `caller`. -/
def deepArgumentsAt (callee caller : List (FVarId × Nat)) (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) : Bool :=
  (parameters.zip arguments).all fun pair =>
    callee.all fun entry =>
      !decide (entry.1.name = pair.1.fvarId.name) ||
        match pair.2 with
        | .fvar fvarId =>
            caller.any fun other =>
              decide (other.1.name = fvarId.name) && decide (other.2 = entry.2)
        | _ => true

/-- If `deepArgumentsAt callee caller parameters arguments` holds, then for each pair of
`parameters.zip arguments` whose parameter has the name of the local of a pair `(objectId, depth)`
of `callee`, if the argument of the pair is a local `fvarId`, then `(fvarId, depth)` is in
`caller`. -/
theorem deepArgumentsAt_sound {callee caller : List (FVarId × Nat)}
    {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
    (checked : deepArgumentsAt callee caller parameters arguments = true) :
    ∀ pair ∈ parameters.zip arguments, ∀ ⦃objectId : FVarId⦄ ⦃depth : Nat⦄,
      (objectId, depth) ∈ callee → objectId.name = pair.1.fvarId.name →
        ∀ ⦃fvarId : FVarId⦄, pair.2 = .fvar fvarId → (fvarId, depth) ∈ caller := by
  intro pair inZip objectId depth found same fvarId argument_eq
  have entry := List.all_eq_true.mp (List.all_eq_true.mp checked pair inZip) (objectId, depth) found
  simp only [Bool.or_eq_true] at entry
  rcases entry with unnamed | local_
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at unnamed
    exact absurd same unnamed
  · rw [argument_eq] at local_
    obtain ⟨⟨other, otherDepth⟩, otherFound, otherSame⟩ := List.any_eq_true.1 local_
    rw [Bool.and_eq_true] at otherSame
    have other_eq : other = fvarId := by
      cases other; cases fvarId; cases of_decide_eq_true otherSame.1; rfl
    have depth_eq : otherDepth = depth := of_decide_eq_true otherSame.2
    exact other_eq ▸ depth_eq ▸ otherFound

/-- `deepSetsCalls P deep caller code`: at every full application of the name of a declaration `d`
of `P` with a body `body` among the `let`s of `code` (`ContractLine.countedLets`), the arguments
pass `deepArgumentsAt` from `deep d body` to `deep caller code`. -/
def deepSetsCalls (P : List (Decl .impure))
    (deep : Decl .impure → Code .impure → List (FVarId × Nat)) (caller : Decl .impure)
    (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    match declaration.value with
    | .fap name arguments =>
        P.all fun d =>
          match d.value with
          | .code body =>
              if d.name = name then
                deepArgumentsAt (deep d body) (deep caller code) d.params.toList arguments.toList
              else true
          | _ => true
    | _ => true

/-- **The calls of a body that passes `deepSetsCalls` are calls of `deepSetsArguments`.** -/
theorem deepSetsArguments_of_calls {P : List (Decl .impure)}
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)} {caller : Decl .impure}
    {code : Code .impure} {primitives : CertiLean.Runtime.Primitives}
    (checked : deepSetsCalls P deep caller code = true)
    {declaration : LetDecl .impure} (member : declaration ∈ ContractLine.countedLets code)
    {name : Name} {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fap name arguments)
    {source : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (big : source.DeepBig (deep caller code))
    (evaluated :
      EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values) :
    deepSetsArguments P deep name values source := by
  have test := List.all_eq_true.mp checked declaration member
  rw [value_eq] at test
  intro d found same body body_eq
  have test := List.all_eq_true.mp test d found
  rw [body_eq] at test
  simp only [ite_eq_left same] at test
  exact big.deepParams (deepArgumentsAt_sound test) evaluated

/-- Per declaration name, its locals with a depth each: a certificate that `deepSetsModule` checks
locally, body by body. -/
abbrev DeepSets := List (Name × List (FVarId × Nat))

/-- The locals and depths of `sets` at the declaration `d`. -/
def DeepSets.deep (sets : DeepSets) (d : Decl .impure) (_ : Code .impure) :
    List (FVarId × Nat) :=
  (List.lookup d.name sets).getD []

/-- `deepSetsModule P sets names`: every body `code` of a declaration `d` of `P` has every local of
`countedDecIds code` at depth `0` in `sets.deep d code`, passes `deepSetsCalls` and has `let`s
(`ContractLine.countedLets`) that pass `deepSetsLet` at `names` and `sets.deep d code`. -/
def deepSetsModule (P : List (Decl .impure)) (sets : DeepSets) (names : List Name) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code =>
        (countedDecIds code).all (fun objectId =>
            (sets.deep d code).any fun pair =>
              decide (pair.1.name = objectId.name) && decide (pair.2 = 0)) &&
          deepSetsCalls P sets.deep d code &&
          (ContractLine.countedLets code).all (deepSetsLet P names (sets.deep d code))
    | _ => true

/-- A module that passes `deepSetsModule P sets names` has the locals of the checked drops at
depth `0`, and its bodies pass `deepSetsCalls` and `deepSetsLet`. -/
theorem deepSetsModule_sound {P : List (Decl .impure)} {sets : DeepSets} {names : List Name}
    (checked : deepSetsModule P sets names = true) :
    (∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds code → (objectId, 0) ∈ sets.deep d code) ∧
      (∀ d ∈ P, ∀ code, d.value = .code code → deepSetsCalls P sets.deep d code = true) ∧
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          deepSetsLet P names (sets.deep d code) declaration = true := by
  have test : ∀ d ∈ P, ∀ code, d.value = .code code →
      ((countedDecIds code).all (fun objectId =>
            (sets.deep d code).any fun pair =>
              decide (pair.1.name = objectId.name) && decide (pair.2 = 0)) &&
          deepSetsCalls P sets.deep d code &&
          (ContractLine.countedLets code).all (deepSetsLet P names (sets.deep d code))) = true := by
    intro d member code value_eq
    have test := List.all_eq_true.mp checked d member
    rw [value_eq] at test
    exact test
  refine ⟨fun d member code value_eq objectId found => ?_, fun d member code value_eq => ?_,
    fun d member code value_eq => ?_⟩
  · have parts := test d member code value_eq
    simp only [Bool.and_eq_true] at parts
    obtain ⟨⟨local_, depth⟩, localFound, localSame⟩ :=
      List.any_eq_true.1 (List.all_eq_true.mp parts.1.1 objectId found)
    rw [Bool.and_eq_true] at localSame
    have local_eq : local_ = objectId := by
      cases local_; cases objectId; cases of_decide_eq_true localSame.1; rfl
    have depth_eq : depth = 0 := of_decide_eq_true localSame.2
    exact local_eq ▸ depth_eq ▸ localFound
  · have parts := test d member code value_eq
    simp only [Bool.and_eq_true] at parts
    exact parts.1.2
  · have parts := test d member code value_eq
    simp only [Bool.and_eq_true] at parts
    exact List.all_eq_true.mp parts.2

/-- **The `let`s of a module that passes `deepSetsModule` are `DeepFieldLet`, over every call table
whose calls return big numbers.** For primitives whose literals are those of the source model
(`literal_eq`) and that keep the big numbers (`primitivesKeep`), a call table `prim` whose calls
keep the big numbers (`primKeep`) and return big numbers from a state below its heap frontier
(`callsBig`), a module `P` whose bodies have no `del` (`free`) and whose bodies of the names
`names` return big numbers (`bigResultBody`, `bodies`): if `P` passes `deepSetsModule P sets
names`, then under every call relation `R` of closed calls of `P` over `prim` (`closed`) every `let`
of a body `code` of a declaration `d` of `P` is `DeepFieldLet` at `sets.deep d code`:
`DeepFieldLet.of_depths`, with `BigLet.of_fresh`, `BigLet.of_bigCalls` and `BigLet.of_resultsBig`
(over `bigResult_closedCallWith`) at depth `0`. It holds for every module, every `sets` and every
such table. -/
theorem deepSetsModule_deepFieldLetsWith {primitives : CertiLean.Runtime.Primitives}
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
    (primitivesKeep : primitives.KeepsBig) {P : List (Decl .impure)} {sets : DeepSets}
    {names : List Name} (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (checked : deepSetsModule P sets names = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.DeepFieldLet { primitives with call := R } (sets.deep d code)
          declaration := by
  have sound := deepSetsModule_sound checked
  intro d member code value declaration found
  exact
    CertiLean.Runtime.DeepFieldLet.of_depths (drops := deepZero (sets.deep d code))
      (fun _ zero => mem_deepZero.mp zero)
      (fun written depth pair same => by
        rcases deepSetsLet_sound (sound.2.2 d member code value declaration found) pair same with
          ⟨zero, big⟩ | projection
        · refine .inl ⟨zero, mem_deepZero.mpr (zero ▸ pair), ?_⟩
          rcases deepSetsBigLet_sound big with
            unread | bigValue | ⟨callee, _, value_eq, named, passed⟩
          · exact CertiLean.Runtime.BigLet.of_fresh unread
          · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed bigValue
              fun name _ _ => @callsBig name
          · cases inModule : P.any fun d => d.name == callee
            · exact CertiLean.Runtime.BigLet.of_bigCalls literal_eq closed
                (by rw [value_eq]; simp only [CertiLean.Runtime.bigLetValue, inModule]; rfl)
                fun name _ _ => @callsBig name
            · exact CertiLean.Runtime.BigLet.of_resultsBig
                (fun _ _ _ _ _ called =>
                  bigResult_closedCallWith literal_eq callsBig primKeep primitivesKeep free bodies
                    (closed _ _ _ _ _ called))
                value_eq named passed
        · exact .inr projection)

/-- **The `let`s of a module that passes `deepSetsModule` are `DeepFieldLet`.** For a module `P`
whose bodies have no `del` (`free`) and whose bodies of the names `names` return big numbers
(`bigResultBody`, `bodies`), if `P` passes `deepSetsModule P sets names`, then under every call
relation `R` of closed calls of `P` over the source primitives with the partial applications of
`P` (`closed`) every `let` of a body `code` of a declaration `d` of `P` is `DeepFieldLet` at
`sets.deep d code`: `deepSetsModule_deepFieldLetsWith` at the modeled externs
(`Source.Model.Prim.bigAt`). It holds for every module and every `sets`. -/
theorem deepSetsModule_deepFieldLets {P : List (Decl .impure)} {sets : DeepSets}
    {names : List Name} (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (checked : deepSetsModule P sets names = true)
    {R :
      Source.CallRel
        (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
          P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ d ∈ P, ∀ code, d.value = .code code →
      ∀ declaration ∈ ContractLine.countedLets code,
        CertiLean.Runtime.DeepFieldLet
          { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R }
          (sets.deep d code) declaration :=
  deepSetsModule_deepFieldLetsWith rfl
    (fun _ _ _ _ _ primitive bounded _ heap => Source.Model.Prim.bigAt primitive bounded heap)
    (fun called =>
      (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls P)).call called)
    (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls P)) free bodies checked closed

/-- **The bodies of a module that passes `deepSetsModule` refine from the calls of
`deepSetsArguments`.** For a checked program assembled from `certified` (`checkedProgramInput`),
a module `P` whose declarations have generated callees over the source primitives with the partial
applications of `P` (`callees`), bodies that pass `ContractLine.checkCountedWith` (`lines`) and,
at `names`, `bigResultBody` (`bodies`): a module that passes `deepSetsModule P sets names`
refines under `WithCounts 0 (MpzTied ghost.headed entry)` from the calls of
`deepSetsArguments P sets.deep`. It is `MpzGhost.Framed.deepSetsBodiesRefineOn` with
`deepSetsArguments_of_calls` at its calls and `DeepFieldLet.of_depths` at its `let`s
(`BigLet.of_fresh`, `BigLet.of_bigLetValue`, `BigLet.of_resultsBig` at depth `0`). It holds for
every program and every `sets`. -/
theorem MpzGhost.Framed.deepSetsModuleBodiesRefineOn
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
    {sets : DeepSets} {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (checked : deepSetsModule P sets names = true) :
    BodiesRefineOnEntries (deepSetsArguments P sets.deep)
      (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds P
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions :=
  have sound := deepSetsModule_sound checked
  have free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body :=
    fun d member body value => (ContractLine.checkCountedWith_free (lines d member body value)).1
  framed.deepSetsBodiesRefineOn checkedProgramInput callees lines sound.1
    (fun d member code value _ found _ _ value_eq _ _ _ big evaluated =>
      deepSetsArguments_of_calls (sound.2.1 d member code value) found value_eq big evaluated)
    (fun _ closed => deepSetsModule_deepFieldLets free bodies checked closed)
    (Source.Model.prims_keepsBig.withPartialApply _)
    (Source.Model.prims_keepsBigFields.withPartialApply _)
    fun d member body value => ContractLine.checkCountedWith_free (lines d member body value)

/-- `deepSetsRound P names bound sets`: for every declaration `d` of `P` with a body `code`, the
pairs of `sets` at `d` with the pairs added that `deepSetsModule P · names` asks for
(`List.eraseDups`, depths at most `bound`): the locals of `countedDecIds code` at depth `0`, the
local arguments of a call at a parameter of depth `k` of the callee at depth `k`, the local
arguments of a call of a name of `names` into a local of depth `0` that is not
`CertiLean.Runtime.bigLetValue P` at depth `0`, and the object of a projection into a local of
depth `k` at depth `k + 1`. -/
def deepSetsRound (P : List (Decl .impure)) (names : List Name) (bound : Nat) (sets : DeepSets) :
    DeepSets :=
  P.filterMap fun d =>
    match d.value with
    | .code code =>
        let lets := ContractLine.countedLets code
        let depths (locals : List (FVarId × Nat)) (fvarId : FVarId) : List Nat :=
          locals.filterMap fun pair => if pair.1.name == fvarId.name then some pair.2 else none
        let passed := lets.flatMap fun declaration =>
          match declaration.value with
          | .fap name arguments =>
              P.flatMap fun callee =>
                match callee.value with
                | .code body =>
                    if callee.name == name then
                      (callee.params.toList.zip arguments.toList).flatMap fun pair =>
                        match pair.2 with
                        | .fvar fvarId =>
                            (depths (sets.deep callee body) pair.1.fvarId).map (fvarId, ·)
                        | _ => []
                    else []
                | _ => []
          | _ => []
        let deep := sets.deep d code ++ (countedDecIds code).map (·, 0) ++ passed
        let written := lets.flatMap fun declaration =>
          let found := depths deep declaration.fvarId
          match declaration.value with
          | .oproj _ objectId => found.map fun depth => (objectId, depth + 1)
          | .fap name arguments =>
              if found.contains 0 && names.contains name &&
                  !CertiLean.Runtime.bigLetValue P declaration.value then
                arguments.toList.filterMap fun
                  | .fvar fvarId => some (fvarId, 0)
                  | _ => none
              else []
          | _ => []
        some (d.name, ((deep ++ written).filter fun pair => pair.2 ≤ bound).eraseDups)
    | _ => none

/-- `deepSetsOf P names`: `deepSetsRound P names` from empty lists for the declarations of `P`
with a body, at depths up to the number of `let`s of `P`, repeated until the lists do not
change, at most once more than the number of pairs that a round can add. A recursive call can
ask for deeper and deeper locals (a function that projects a list and passes the tail to
itself); the bound stops the search there, and `deepSetsModule` rejects the result. The kernel
evaluates `deepSetsModule` at the result, never this search. -/
def deepSetsOf (P : List (Decl .impure)) (names : List Name) : DeepSets :=
  let start : DeepSets := P.filterMap fun d =>
    match d.value with
    | .code _ => some (d.name, [])
    | _ => none
  let bound := P.foldl (init := 0) fun count d =>
    match d.value with
    | .code code => count + (ContractLine.countedLets code).length
    | _ => count
  let locals := P.foldl (init := 1) fun count d =>
    match d.value with
    | .code code =>
        count + (countedDecIds code).length +
          (ContractLine.countedLets code).foldl (init := 0) fun count declaration =>
            count + match declaration.value with
              | .fap _ arguments => arguments.size
              | _ => 1
    | _ => count
  go bound ((bound + 1) * locals) start
where
  /-- At most `fuel` rounds of `deepSetsRound P names bound` from `sets`, until a fixed point. -/
  go (bound : Nat) : Nat → DeepSets → DeepSets
    | 0, sets => sets
    | fuel + 1, sets =>
        let next := deepSetsRound P names bound sets
        if next == sets then sets else go bound fuel next

end CertiLean.CompCert.V318.Concrete.Runtime
