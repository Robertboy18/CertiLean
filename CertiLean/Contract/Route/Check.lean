/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Body
public import CertiLean.Contract.Route.FillCheck
public import CertiLean.Simulation.Concrete.Body.ApplyCheck
public import CertiLean.Simulation.Concrete.Body.SelfTailCheck
public import CertiLean.Simulation.Concrete.Jump.Check
public import CertiLean.Simulation.Concrete.Jump.Data

/-!
# The check of the bodies of the counted route

`RouteWitness.check` decides `RouteBodyReady` against a witness with one node per construct, and the
kernel evaluates it on a closed body. The nodes that have a certificate of the base route are
checked by the body validator on the node alone, before `return` (`RouteWitness.nodeCheck`), so
every value that the validator takes and the route simulates is taken here without a second check.

* `RouteWitness`: the witness.
* `RouteProfile`: the facts of the module that the check reads, those of the body validator with
  those of the nodes that only the route takes.
* `RouteWitness.check`: the check, under the join declarations in scope.
* `RouteWitness.check_sound`: a body that passes it is `RouteBodyReady`.

A node outside `RouteBodyReady` fails the check at every witness.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The witness of a body of the counted route, one node per construct: `leaf` for `return x` and
`unreach`, `tail` for a self tail call, `step node next` for a node that the body validator takes
alone with the witness `node`, `filled` for a constructor with its setters,
`plain next` for a node that the route checks itself (`plainCheck`),
`join` for a join declaration with the witnesses of its body and of the code after it, `jump` for a
jump, and `cases` with one witness per arm. For a shared setter prefix, `fillJoin` checks
the reuse arm and the continuation after the prefix once for both arms. -/
inductive RouteWitness : Type where
  | leaf
  | tail
  | step (node : BodyWitness) (next : RouteWitness)
  | filled (next : RouteWitness)
  | plain (next : RouteWitness)
  | join (body next : RouteWitness)
  | jump
  | cases (arms : List RouteWitness)
  | fillJoin (reuse next : RouteWitness)
  deriving Inhabited

/-- The facts of a module that the check of the counted route reads: those of the body validator
(`BodyProfile`) and those of the nodes that only the route takes. A fact that is `none` rejects the
nodes that need it. -/
structure RouteProfile (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (runtimeHeader : Program.HeaderBoundary)
    (primitives : CertiLean.Runtime.Primitives) : Type
    extends BodyProfile program runtime projectionIds runtimeHeader primitives where
  /-- The layer of `lean_obj_tag` (used by a `cases` on objects). -/
  objectTags : Option (ObjectTagLayer program runtime) := none
  /-- The header certificate of `lean_del_object` (used by `del`). -/
  deleteHeader :
    Option
      (PLift
        (Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))) :=
    none
  /-- The scalar getters of the inline header are functions of the program (used by `sproj` and
  `uproj`). -/
  getters : Option (PLift (GetterMembers program)) := none
  /-- The four external unbox helpers are declared and their contracts are available. -/
  objectUnboxes : Option (PLift (UnboxMembers program ∧
    ∃ ghost, ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)) := none
  /-- The inline function `lean_uint64_to_nat` of the header is a function of the program (used by a
  natural literal `n`, `2 ^ 32 ≤ n < 2 ^ 63`). -/
  words : Option (WordProgramBoundary program) := none
  /-- A `cases` of `primitives` reads only tags below `2 ^ 32` (used by a `cases` on objects with a
  default arm). -/
  smallTags : Option (PLift (primitives.smallTags = true)) := none

/-- The profile of the same module over the primitives with the bound on the tags of a `cases`
(`Primitives.withSmallTags`), which changes no other fact of the profile: at `small = true` the
check also takes a `cases` on objects with a default arm. The presented primitive is left out; it
is set over the primitives with the bound. -/
def RouteProfile.withSmallTags {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives) (small : Bool) :
    RouteProfile program runtime projectionIds runtimeHeader (primitives.withSmallTags small) where
  literal := profile.literal
  boxing := profile.boxing.map fun ⟨steps⟩ => ⟨⟨steps.box, steps.unbox⟩⟩
  littleEndian := profile.littleEndian
  boxHeader := profile.boxHeader
  literalHeader := profile.literalHeader
  scalarBoxHeader := profile.scalarBoxHeader
  setterHeader := profile.setterHeader
  unreachableHeader := profile.unreachableHeader
  scalarBoxingLayer := profile.scalarBoxingLayer
  constructorLayer := profile.constructorLayer
  projectionHeader := profile.projectionHeader
  emittedProgram := profile.emittedProgram
  composites := profile.composites
  externCalls := profile.externCalls
  applications := profile.applications
  decrement := profile.decrement.map fun ⟨steps⟩ => ⟨⟨steps.decrement, steps.delete⟩⟩
  release := profile.release
  setterLayer := profile.setterLayer
  setters := profile.setters
  counts := profile.counts
  closure := profile.closure
  partialApplications := profile.partialApplications
  arrayCallees := profile.arrayCallees
  natCalls := profile.natCalls
  rowResults := profile.rowResults
  exclusive := profile.exclusive
  setTagHeader := profile.setTagHeader
  decrementHeader := profile.decrementHeader
  exactCalls := profile.exactCalls
  tableCalls := profile.tableCalls
  mixedDec := profile.mixedDec
  objectTags := profile.objectTags
  deleteHeader := profile.deleteHeader
  getters := profile.getters
  objectUnboxes := profile.objectUnboxes
  words := profile.words
  smallTags := match small with
    | true => some ⟨primitives.withSmallTags_smallTags true⟩
    | false => none

namespace RouteWitness

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}

/-- The code after a node that is checked alone. -/
def stop : Code .impure := .return ⟨.anonymous⟩

/-- `nodeCheck profile module P callee drops node code`: the body validator takes `code`, a node
before `stop`, with the witness `node` and no hole, in a counted body. -/
def nodeCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (drops : Bool) (node : BodyWitness)
    (code : Code .impure) : Bool :=
  module.validateAtWith profile.toBodyProfile P callee true drops node code

/-- Use the unpacking rule only at a profile with tagged unboxes and checked decrements. -/
private def unpacking (p : RouteProfile program runtime projectionIds runtimeHeader primitives) :
    Bool :=
  p.projectionHeader.isSome && p.emittedProgram.isSome && p.boxing.isSome &&
    p.counts.isSome && p.decrementHeader.isSome && p.decrement.isSome

/-- Extract all the runtime facts used by the unpacking rule from the checked profile. -/
private theorem unpacking_sound
    {p : RouteProfile program runtime projectionIds runtimeHeader primitives}
    (valid : unpacking p = true) :
    FillSupport program runtime projectionIds runtimeHeader primitives := by
  simp only [unpacking, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨ids, emitted⟩, boxing⟩, counts⟩, header⟩, decrement⟩ := valid
  obtain ⟨⟨ids⟩, _⟩ := Option.isSome_iff_exists.mp ids
  obtain ⟨⟨emitted⟩, _⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨⟨boxing⟩, _⟩ := Option.isSome_iff_exists.mp boxing
  obtain ⟨⟨counts, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
  obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp header
  obtain ⟨⟨decrement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
  exact ⟨ids, emitted, boxing, counts, header, decrement⟩

/-- Whether the route takes the `let` `declaration` before `next` once the body validator takes it
alone: an exclusiveness test, at `closures` a partial application, or a value that passes
`ContractLine.checkValue excluded checked` and is no self tail call, before `next` and before
`stop`. At `scalars` a constructor also passes `smallCheck`. -/
def letCheck (callee : JoinedCallee program runtime) (scalars closures : Bool)
    (excluded : List Name) (checked : List (Decl .impure)) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  match declaration.value with
  | .isShared _ => true
  | .pap _ _ => closures
  | value =>
      !Direct.isTailCall callee.directContext (.let declaration stop) &&
        !Direct.isTailCall callee.directContext (.let declaration next) &&
        ContractLine.checkValue excluded checked value && (!scalars || smallCheck value)

/-- Whether the profile has what a decrement at a known layout with `objects` object fields needs:
the reference-count layer, the header of `lean_dec_ref_known` and the decrement steps of the
primitives. -/
def knownCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (objects : Nat) : Bool :=
  profile.counts.isSome && profile.decrementHeader.isSome && profile.decrement.isSome &&
    decide (objects < 2 ^ 32)

/-- Whether the profile has what a read of a scalar or a `size_t` field needs, for every field: the
projection identifiers and the helpers of the inline header, its composites and its getters. -/
def readCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives) :
    Bool :=
  profile.projectionHeader.isSome && profile.emittedProgram.isSome && profile.composites.isSome &&
    profile.getters.isSome

/-- Whether the route takes a node `code` of straight-line code that it checks itself, `false` at
every other node:
* a boxing or unboxing at any of the seven boxed types, with `scalars` for heap reads;
* at `scalars`, a read of a scalar field at an aligned offset that fits an `unsigned int`, or of a
  `size_t` field at an index below `2 ^ 31` (`readCheck`);
* at `closures`, the application of a closure (`checkApply`);
* a natural literal `n` with `2 ^ 32 ≤ n < 2 ^ 63`;
* a count step of a persistent object, or a decrement at a known layout (`knownCheck`);
* a tag update, or a store of a scalar field at an offset that fits an `unsigned int` and is aligned
  for its type;
* a deletion. That its object is a counted constructor is no part of this check: `declsInPlace`
  checks it on the whole module. -/
def plainCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (callee : JoinedCallee program runtime) (drops scalars closures : Bool) :
    Code .impure → Bool
  | .let declaration _ =>
      match declaration.value with
      | .box _ _ =>
          profile.scalarBoxingLayer.isSome && profile.scalarBoxHeader.isSome &&
            profile.boxing.isSome && profile.littleEndian.isSome
      | .unbox _ =>
          profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
            profile.boxing.isSome && (ScalarUnbox.check declaration.type ||
              (objectUnboxType declaration.type && scalars && profile.littleEndian.isSome &&
                profile.objectUnboxes.isSome))
      | .sproj wordIndex offset _ =>
          scalars && readCheck profile && profile.littleEndian.isSome &&
            decide (8 * wordIndex + offset < UInt32.size) &&
            (scalarFieldTypeOf? declaration.type).any fun fieldType =>
              decide (offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      | .uproj index _ =>
          scalars && readCheck profile && decide (index < 2 ^ 31) &&
            isUSizeType declaration.type
      | .fvar _ _ =>
          closures && profile.applications.isSome &&
            checkApply profile.boxHeader.isSome callee.directContext declaration
      | .lit (.nat value) =>
          profile.words.isSome && profile.literal.isSome && !decide (value < UInt32.size) &&
            decide (value < 2 ^ 63) && Direct.isObjectType declaration.type
      | _ => false
  | .inc _ _ _ true _ => true
  | .dec _ _ _ true _ _ => profile.decrement.isSome
  | .dec _ 1 _ false (some objects) _ => drops && knownCheck profile objects
  | .setTag _ _ _ => profile.setterLayer.isSome && profile.setTagHeader.isSome
  | .sset _ wordIndex offset _ type _ =>
      profile.setterLayer.isSome && profile.setters.isSome && profile.littleEndian.isSome &&
        decide (8 * wordIndex + offset < UInt32.size) &&
        decide (Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type = 0)
  | .uset _ index _ _ =>
      profile.setterLayer.isSome && profile.setters.isSome && decide (index < UInt32.size)
  | .del _ _ =>
      profile.counts.isSome && profile.deleteHeader.isSome && profile.decrement.isSome
  | _ => false

/-- The code after a node of straight-line code. -/
def rest? : Code .impure → Option (Code .impure)
  | .let _ rest | .inc _ _ _ _ rest | .dec _ _ _ _ _ rest | .oset _ _ _ rest | .uset _ _ _ rest
  | .sset _ _ _ _ _ rest | .setTag _ _ rest | .del _ rest => some rest
  | _ => none

/-- Whether the route takes a `cases` on `discriminant` with `alternatives`: on a `UInt8` (that the
emitter lowers to an `if` or to a `switch`), or at `tags`, with the layer of `lean_obj_tag`, on a
local of object type: its arms all name constructors, or, at `small`, they are any arms, since then
a `cases` reads only tags below `2 ^ 32`, which `lean_obj_tag` returns unchanged. -/
def casesCheck (layer : Option (ObjectTagLayer program runtime))
    (callee : JoinedCallee program runtime) (tags small : Bool) (discriminant : FVarId)
    (alternatives : List (Alt .impure)) : Bool :=
  match callee.directContext.localType discriminant with
  | some type =>
      isConstType ``UInt8 type ||
        tags && layer.isSome && Direct.isObjectType type &&
          (constructorArms alternatives || small)
  | none => false

/-- A call of a function of the module at the arguments that its C function takes: those at the
parameters that are not void, so the world token of `BaseIO` is not among them. Each of them is a
variable, or an erased argument when the profile has the header of `lean_box`, since the C passes
`lean_box(0)` there. The function may be that of `callee` itself. The body validator takes only calls
of other functions, with variables. -/
def memberCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (node : BodyWitness) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  match node with
  | .call index .leaf =>
      module.checkPresentCallUsing
        (fun arguments => profile.boxHeader.isSome || arguments.all isVariableArgument) P
        callee.directContext callee.lowered.function index declaration next
  | _ => false

/-- A shared path runs twice in the proof. On the reuse arm, ordinary field
operations need a drop-enabled profile and the target's byte order. -/
@[no_expose] def joinLoads (p : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (drops : Bool) : Bool := drops && unpacking p && p.littleEndian.isSome

/-- A fresh constructor can jump to its remaining setters. Track writes in the
allocation arm and at the join on one mask. Both parts must target the right local. -/
def joinFill? (decl : FunDecl .impure) (code : Code .impure)
    (loads : Bool := false) (boxes : Bool := false) : Option (Code .impure) :=
  match decl.params.toList, code with
  | [p], .let d rest =>
    match d.value with
    | .ctor info args =>
      if smallCheck (.ctor info args) then none else
        match toJump? decl.fvarId d.fvarId info (.initial info.ssize) rest with
        | some m => scanFill? loads p.fvarId info m decl.value boxes
        | none => none
    | _ => none
  | _, _ => none

/-- The recognized jump enters the checked setters with the newly allocated object. -/
theorem joinFill?_sound {decl : FunDecl .impure} {code tail : Code .impure}
    {loads boxes : Bool} (h : joinFill? decl code loads boxes = some tail) :
    JoinFill decl tail loads boxes code := by
  unfold joinFill? at h
  split at h <;> try contradiction
  rename_i p d rest param
  split at h <;> try contradiction
  rename_i info args shape
  split at h <;> try contradiction
  rename_i wide
  split at h <;> try contradiction
  rename_i m found
  refine .mk param shape ?_ (toJump?_sound _ _ _ _ _ found) (scanFill?_sound _ _ _ _ _ _ h)
  intro empty
  simp only [Bool.and_eq_true, decide_eq_true_eq] at empty
  simp [smallCheck, empty.1.2, empty.2] at wide

/-- Skip a complete constructor initialization. The returned suffix may
use the ordinary counted calls or a checked table of additional calls. -/
@[no_expose] def fillNext? (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (scalars : Bool) (d : LetDecl .impure) (rest : Code .impure) : Option (Code .impure) :=
  if profile.constructorLayer.isSome && profile.setterHeader.isSome &&
    profile.setterLayer.isSome && profile.setters.isSome && profile.littleEndian.isSome then
    afterFill? (unpacking profile) d rest (scalars && profile.objectUnboxes.isSome)
  else none

/-- Check the shared branch and the headers needed to fill a fresh object
across a jump. Both ordinary and table-call bodies use this check. -/
def joinCheck (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (callee : JoinedCallee program runtime) (joins : Bool) (env : JoinEnv)
    (decl : FunDecl .impure) (discr : FVarId) (reuse fresh : Alt .impure) : Bool :=
  (joins && (env decl.fvarId).isNone &&
    (callee.directContext.localType discr).any (isConstType ``UInt8 ·) &&
    !caseAlternativesUseSwitch [reuse, fresh]) &&
  (profile.boxHeader.isSome && profile.constructorLayer.isSome &&
    profile.setterHeader.isSome && profile.setterLayer.isSome && profile.setters.isSome &&
    profile.littleEndian.isSome)

/-- Expose the branch type and runtime capabilities checked at a shared join. -/
theorem joinCheck_elim {profile : RouteProfile program runtime projectionIds runtimeHeader primitives}
    {callee : JoinedCallee program runtime} {joins : Bool} {env : JoinEnv}
    {decl : FunDecl .impure} {discr : FVarId} {reuse fresh : Alt .impure} {p : Prop}
    (ok : joinCheck profile callee joins env decl discr reuse fresh = true)
    (go : joins = true → env decl.fvarId = none →
      callee.directContext.localType discr = some ImpureType.uint8 →
      caseAlternativesUseSwitch [reuse, fresh] = false →
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader →
      ConstructorRuntimeLayer.Includes runtime program projectionIds →
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader →
      ScalarSetRuntimeLayer.Includes runtime program → ScalarSetters program runtimeHeader →
      primitives.byteOrder = .little → p) : p := by
  simp only [joinCheck, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨on, free⟩, typed⟩, route⟩, support⟩ := ok
  have lookup : callee.directContext.localType discr = some ImpureType.uint8 := by
    cases h : callee.directContext.localType discr <;> rw [h] at typed
    · contradiction
    · exact congrArg some (eq_of_isConstType typed)
  obtain ⟨⟨⟨⟨⟨box, ctor⟩, header⟩, includes⟩, setters⟩, little⟩ := support
  obtain ⟨⟨⟨box⟩⟩, _⟩ := Option.isSome_iff_exists.mp box
  obtain ⟨⟨ctor⟩, _⟩ := Option.isSome_iff_exists.mp ctor
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp header
  obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp includes
  obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp setters
  obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp little
  exact go on free lookup route box ctor header includes setters little

mutual

/-- `witness.check profile module P callee tails joins drops tags scalars closures excluded checked
env code`: the witness matches the body `code` node by node, and every node is one that the counted
route simulates under the join declarations `env`, the innermost first (`RouteBodyReady`). -/
@[no_expose] def check (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime)
    (tails joins drops tags scalars closures : Bool) (excluded : List Name)
    (checked : List (Decl .impure)) :
    RouteWitness → List (FunDecl .impure) → Code .impure → Bool
  | .leaf, _, code =>
      match code with
      | .return _ | .unreach _ => true
      | _ => false
  | .tail, _, code =>
      match code with
      | .let declaration next =>
          tails &&
            (profile.boxHeader.isSome && OrderedTail.check callee.directContext declaration next ||
              selfTailBufferedCheck callee.directContext declaration next)
      | _ => false
  | .filled next, env, code =>
      match code with
      | .let declaration rest =>
        match fillNext? profile scalars declaration rest with
        | some suffix =>
          check profile module P callee tails joins drops tags scalars closures excluded checked
            next env suffix
        | none => false
      | _ => false
  | .step node next, env, code =>
      match code with
      | .let declaration rest =>
          (nodeCheck profile module P callee drops node (.let declaration stop) ||
            memberCheck profile module P callee node declaration rest) &&
            letCheck callee scalars closures excluded checked declaration rest &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next env rest
      | .inc objectId count check? false rest =>
          nodeCheck profile module P callee drops node (.inc objectId count check? false stop) &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next env rest
      | .dec objectId 1 check? false none rest =>
          drops &&
            nodeCheck profile module P callee drops node
              (.dec objectId 1 check? false none stop) &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next env rest
      | .oset objectId index value rest =>
          nodeCheck profile module P callee drops node (.oset objectId index value stop) &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next env rest
      | _ => false
  | .plain next, env, code =>
      match rest? code with
      | some rest =>
          plainCheck profile callee drops scalars closures code &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next env rest
      | none => false
  | .join body next, env, code =>
      match code with
      | .jp declaration rest =>
          joins && (JoinEnv.ofList env declaration.fvarId).isNone &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              body env declaration.value &&
            check profile module P callee tails joins drops tags scalars closures excluded checked
              next (declaration :: env) rest
      | _ => false
  | .fillJoin again next, env, code =>
    match code with
    | .jp decl (.cases (.mk _ _ discr ⟨[reuse, fresh]⟩)) =>
      match joinFill? decl fresh.getCode (joinLoads profile drops)
          (scalars && profile.objectUnboxes.isSome) with
      | some suffix =>
        joinCheck profile callee joins (JoinEnv.ofList env) decl discr reuse fresh &&
        check profile module P callee tails joins drops tags scalars closures excluded checked
          again (decl :: env) reuse.getCode &&
        check profile module P callee tails joins drops tags scalars closures excluded checked
          next env suffix
      | none => false
    | _ => false
  | .jump, env, code =>
      match code with
      | .jmp target _ =>
          joins && profile.boxHeader.isSome && (JoinEnv.ofList env target).isSome
      | _ => false
  | .cases arms, env, code =>
      match code with
      | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
          casesCheck profile.objectTags callee tags profile.smallTags.isSome discriminant
              alternatives &&
            checkArms profile module P callee tails joins drops tags scalars closures excluded
              checked arms env alternatives
      | _ => false
  termination_by structural witness => witness

/-- `check` of every arm of `alternatives` against its witness of `arms`. -/
@[no_expose] def checkArms (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime)
    (tails joins drops tags scalars closures : Bool) (excluded : List Name)
    (checked : List (Decl .impure)) :
    List RouteWitness → List (FunDecl .impure) → List (Alt .impure) → Bool
  | [], _, [] => true
  | arm :: arms, env, alternative :: alternatives =>
      check profile module P callee tails joins drops tags scalars closures excluded checked arm env
          alternative.getCode &&
        checkArms profile module P callee tails joins drops tags scalars closures excluded checked
          arms env alternatives
  | _, _, _ => false
  termination_by structural arms => arms

end

variable {profile : RouteProfile program runtime projectionIds runtimeHeader primitives}
  {module : BodyModule program functions} {P : List (Decl .impure)}
  {callee : JoinedCallee program runtime}
  {tails joins drops tags scalars closures : Bool} {excluded : List Name}
  {checked : List (Decl .impure)}

variable {other : CertiLean.Runtime.Primitives}

/-- A checker for single nodes can also justify those nodes with a different
call relation. The ordinary route checks one node followed by `stop`. -/
def Validates (certified : Program.Certificate moduleName declarationNames output resolved
    runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (tails drops : Bool) (other : CertiLean.Runtime.Primitives) :
    Prop :=
  ∀ ⦃node code⦄, rest? code = some stop → nodeCheck profile module P callee drops node code = true →
    CalleeBodyReadyWith certified program runtime projectionIds P other functions callee
      true module.statics module.cells tails drops code

/-- The ordinary body validator proves exactly the node judgments it checks. -/
theorem validates : Validates certified profile module P callee tails drops primitives :=
  fun _ _ _ valid => BodyModule.validateAtWith_sound valid

/-- Replacing calls and closure applications leaves the other operations
of the primitive model unchanged. -/
theorem plainCheck_sound_for (same : other =
    { primitives with call := other.call, applyClosure := other.applyClosure }) {env : JoinEnv} {code rest : Code .impure}
    (valid : plainCheck profile callee drops scalars closures code = true)
    (after : rest? code = some rest)
    (ready :
      RouteBodyReady certified program runtime projectionIds P other functions callee
        module.statics module.cells tails joins drops tags scalars closures excluded checked env
        rest) :
    RouteBodyReady certified program runtime projectionIds P other functions callee
      module.statics module.cells tails joins drops tags scalars closures excluded checked env
      code := by
  rw [same] at ready ⊢
  unfold plainCheck at valid
  split at valid
  · obtain rfl := Option.some.inj after
    split at valid
    · rename_i shape
      simp only [Bool.and_eq_true] at valid
      obtain ⟨⟨⟨layer, header⟩, boxing⟩, order⟩ := valid
      obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp layer
      obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp header
      obtain ⟨⟨boxing⟩, _⟩ := Option.isSome_iff_exists.mp boxing
      obtain ⟨⟨littleEndian⟩, _⟩ := Option.isSome_iff_exists.mp order
      exact .box includes (fun type => Classical.choice (header type))
        ⟨boxing.box, boxing.unbox⟩ littleEndian shape ready
    · rename_i shape
      simp only [Bool.and_eq_true] at valid
      obtain ⟨⟨⟨projection, emitted⟩, boxing⟩, scalar⟩ := valid
      obtain ⟨⟨projectionIds_eq⟩, _⟩ := Option.isSome_iff_exists.mp projection
      obtain ⟨⟨certificate⟩, _⟩ := Option.isSome_iff_exists.mp emitted
      obtain ⟨⟨boxing⟩, _⟩ := Option.isSome_iff_exists.mp boxing
      rw [Bool.or_eq_true] at scalar
      rcases scalar with tagged | heap
      · obtain ⟨_, _, ⟨scalar⟩⟩ := ScalarUnbox.nonempty_of_check tagged
        exact .unbox projectionIds_eq certificate ⟨boxing.box, boxing.unbox⟩ scalar shape ready
      · simp only [objectUnboxType, Bool.and_eq_true, Bool.not_eq_true'] at heap
        obtain ⟨⟨⟨⟨supported, object⟩, on⟩, order⟩, helpers⟩ := heap
        obtain ⟨type, typed⟩ := Correspondence.ScalarBoxingType.of_boxingScalarType supported
        obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp order
        obtain ⟨⟨members, _, includes⟩, _⟩ := Option.isSome_iff_exists.mp helpers
        exact .unboxObject on projectionIds_eq certificate members includes
          ⟨boxing.box, boxing.unbox⟩ little (typed.symm ▸ object) shape typed.symm ready
    · rename_i shape
      simp only [readCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨⟨⟨on, ⟨⟨projection, emitted⟩, composites⟩, getters⟩, order⟩, fit⟩, typed⟩ := valid
      obtain ⟨⟨projectionIds_eq⟩, _⟩ := Option.isSome_iff_exists.mp projection
      obtain ⟨⟨certificate⟩, _⟩ := Option.isSome_iff_exists.mp emitted
      obtain ⟨⟨composites_eq⟩, _⟩ := Option.isSome_iff_exists.mp composites
      obtain ⟨⟨getters⟩, _⟩ := Option.isSome_iff_exists.mp getters
      obtain ⟨⟨littleEndian⟩, _⟩ := Option.isSome_iff_exists.mp order
      obtain ⟨fieldType, found, aligned⟩ := (Option.any_eq_true _ _).mp typed
      exact .scalarProjection on projectionIds_eq certificate composites_eq getters littleEndian
        shape (scalarFieldTypeOf?_sound found) (of_decide_eq_true aligned) fit ready
    · rename_i shape
      simp only [readCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨⟨on, ⟨⟨projection, emitted⟩, composites⟩, getters⟩, bound⟩, typed⟩ := valid
      obtain ⟨⟨projectionIds_eq⟩, _⟩ := Option.isSome_iff_exists.mp projection
      obtain ⟨⟨certificate⟩, _⟩ := Option.isSome_iff_exists.mp emitted
      obtain ⟨⟨composites_eq⟩, _⟩ := Option.isSome_iff_exists.mp composites
      obtain ⟨⟨getters⟩, _⟩ := Option.isSome_iff_exists.mp getters
      exact .usizeProjection on projectionIds_eq certificate composites_eq getters shape
        (isUSizeType_sound typed) bound ready
    · simp only [Bool.and_eq_true] at valid
      obtain ⟨⟨on, headers⟩, taken⟩ := valid
      obtain ⟨⟨headers⟩, _⟩ := Option.isSome_iff_exists.mp headers
      obtain ⟨_, _, _, ⟨header⟩, valueShape, size_eq, objectType, bounded, argumentTypes,
          erasedBox⟩ := checkApply_facts headers
        (fun boxed => by
          obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp boxed
          exact header) taken
      exact .apply on header valueShape size_eq objectType bounded argumentTypes erasedBox ready
    · rename_i shape
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        at valid
      obtain ⟨⟨⟨⟨words, literals⟩, notSmall⟩, small⟩, object⟩ := valid
      obtain ⟨boundary, _⟩ := Option.isSome_iff_exists.mp words
      obtain ⟨⟨literals⟩, _⟩ := Option.isSome_iff_exists.mp literals
      exact .wordLiteral boundary literals shape notSmall small object ready
    · cases valid
  · obtain rfl := Option.some.inj after
    exact .persistentInc ready
  · obtain rfl := Option.some.inj after
    obtain ⟨⟨refinement⟩, _⟩ := Option.isSome_iff_exists.mp valid
    exact .persistentDec ⟨refinement.decrement, refinement.delete⟩ ready
  · obtain rfl := Option.some.inj after
    simp only [Bool.and_eq_true, knownCheck, decide_eq_true_eq] at valid
    obtain ⟨on, ⟨⟨counts, header⟩, decrement⟩, fit⟩ := valid
    obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp header
    obtain ⟨⟨refinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
    exact .decKnown on includes header ⟨refinement.decrement, refinement.delete⟩ fit ready
  · obtain rfl := Option.some.inj after
    rw [Bool.and_eq_true] at valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp valid.1
    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp valid.2
    exact .setTag includes header ready
  · obtain rfl := Option.some.inj after
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨layer, setters⟩, order⟩, fit⟩, aligned⟩ := valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp layer
    obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp setters
    obtain ⟨⟨littleEndian⟩, _⟩ := Option.isSome_iff_exists.mp order
    exact .scalarSet includes setters littleEndian fit aligned ready
  · obtain rfl := Option.some.inj after
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.1
    obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp valid.1.2
    exact .usizeSet includes setters valid.2 ready
  · obtain rfl := Option.some.inj after
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.1
    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.2
    obtain ⟨⟨refinement⟩, _⟩ := Option.isSome_iff_exists.mp valid.2
    exact .delete includes header ⟨refinement.decrement, refinement.delete⟩ ready
  · cases valid

/-- `plainCheck` is sound: a node that passes it is a node of the route when the code after it is
certified. -/
theorem plainCheck_sound {env : JoinEnv} {code rest : Code .impure}
    (valid : plainCheck profile callee drops scalars closures code = true)
    (after : rest? code = some rest)
    (ready :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee
        module.statics module.cells tails joins drops tags scalars closures excluded checked env
        rest) :
    RouteBodyReady certified program runtime projectionIds P primitives functions callee
      module.statics module.cells tails joins drops tags scalars closures excluded checked env
      code :=
  plainCheck_sound_for rfl valid after ready

/-- A reused object no longer needs a partial readback, so the same unbox can be
executed by the ordinary rule for a single step. -/
theorem joinUnbox {info : CtorInfo} {d : LetDecl .impure} {y : FVarId} {k : Code .impure}
    (on : joinLoads profile drops = true)
    (typed : unpackType (scalars && profile.objectUnboxes.isSome) info d.type = true)
    (shape : d.value = .unbox y) :
    plainCheck profile callee drops scalars closures (.let d k) = true := by
  simp only [joinLoads, unpacking, Bool.and_eq_true] at on
  obtain ⟨⟨_, ⟨⟨⟨facts, _⟩, _⟩, _⟩⟩, order⟩ := on
  simp only [plainCheck, shape, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨facts, ?_⟩
  simp only [unpackType, Bool.or_eq_true, Bool.and_eq_true] at typed
  rcases typed with tagged | ⟨⟨⟨enabled, helpers⟩, _⟩, object⟩
  · exact .inl tagged
  · exact .inr ⟨⟨⟨object, enabled⟩, order⟩, helpers⟩

/-- The profile supplies each unbox and decrement during the fresh allocation. -/
theorem joinSupport (same : other =
    { primitives with call := other.call, applyClosure := other.applyClosure })
    (on : joinLoads profile drops = true) :
    FillSupport program runtime projectionIds runtimeHeader other := by
  simp only [joinLoads, Bool.and_eq_true] at on
  exact (unpacking_sound on.1.2).change same

/-- The reused path can release the same box as the fresh path. -/
theorem joinDrops (on : joinLoads profile drops = true) : drops = true := by
  simp only [joinLoads, Bool.and_eq_true] at on
  exact on.1.1

/-- The decrement in a checked shared path requires no additional call witness. -/
theorem joinDec {pointers cells y check}
    (same : other = { primitives with call := other.call, applyClosure := other.applyClosure })
    (on : joinLoads profile drops = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P other functions callee
      true pointers cells tails drops (.dec y 1 check false none stop) := by
  have pack := joinSupport same on
  obtain ⟨header⟩ := pack.decHeader
  exact .externalDec (joinDrops on) rfl pack.counts header pack.decrement (.return _)

/-- A heap box can be read only when the four unbox helpers are present. -/
theorem boxSupport (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (scalars : Bool) :
    BoxSupport program runtime scalars (scalars && profile.objectUnboxes.isSome) := by
  intro enabled
  rw [Bool.and_eq_true] at enabled
  obtain ⟨on, helpers⟩ := enabled
  obtain ⟨⟨members, ghost, includes⟩, _⟩ := Option.isSome_iff_exists.mp helpers
  exact ⟨on, members, ghost, includes⟩

/-- The same setters also work on a reused constructor, whose scalar fields
were already readable. Check the shared continuation only once. -/
private theorem readyOfFill {x info suffix mask code env}
    (same : other = { primitives with call := other.call, applyClosure := other.applyClosure })
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (little : other.byteOrder = .little)
    (chain : FillPath (joinLoads profile drops) x info suffix mask code
      (scalars && profile.objectUnboxes.isSome))
    (ready : RouteBodyReady certified program runtime projectionIds P other functions callee
      module.statics module.cells tails joins drops tags scalars closures excluded checked env
      suffix) :
    RouteBodyReady certified program runtime projectionIds P other functions callee
      module.statics module.cells tails joins drops tags scalars closures excluded checked env
      code := by
  induction chain with
  | done => exact ready
  | scalar fit aligned _ ih => exact .scalarSet includes setters little fit aligned ih
  | usize fit _ ih => exact .usizeSet includes setters fit ih
  | unbox on shape typed _ _ drop _ ih =>
    refine plainCheck_sound_for same (joinUnbox on typed shape) rfl ?_
    rcases drop with rfl | ⟨check, rfl⟩
    · exact ih
    · exact .dec (joinDrops on) (joinDec same on) ih

/-- Expose all writes checked by `fillNext?`. The suffix proof is
independent of how the caller handles subsequent calls and branches. -/
theorem fillNext?_elim {d : LetDecl .impure} {rest tail : Code .impure} {C : Prop}
    (same : other = { primitives with call := other.call, applyClosure := other.applyClosure })
    (found : fillNext? profile scalars d rest = some tail)
    (finish : ∀ {info : CtorInfo} {args : Array (Arg .impure)},
      ConstructorRuntimeLayer.Includes runtime program projectionIds →
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader →
      ScalarSetRuntimeLayer.Includes runtime program → ScalarSetters program runtimeHeader →
      other.byteOrder = .little → d.value = .ctor info args →
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) →
      (FillChain d.fvarId info tail (.initial info.ssize) rest ∨
        ∃ boxes, FillSupport program runtime projectionIds runtimeHeader other ∧
          BoxSupport program runtime scalars boxes ∧
          FillPath true d.fvarId info tail (.initial info.ssize) rest boxes) → C) : C := by
  unfold fillNext? at found
  split at found
  · rename_i valid
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨ctor, header⟩, layer⟩, setters⟩, little⟩ := valid
    obtain ⟨⟨ctor⟩, _⟩ := Option.isSome_iff_exists.mp ctor
    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp header
    obtain ⟨⟨layer⟩, _⟩ := Option.isSome_iff_exists.mp layer
    obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp setters
    obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp little
    unfold afterFill? at found
    split at found
    · rename_i info args shape
      split at found
      · cases found
      · rename_i wide
        refine finish ctor header layer setters (by rw [same]; exact little) shape ?_ ?_
        · simp only [smallCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at wide ⊢
          omega
        have path := scanFill?_sound _ _ _ _ _ _ found
        cases allowed : unpacking profile with
        | false =>
          rw [allowed] at path
          exact .inl path.consecutive
        | true =>
          rw [allowed] at path
          exact .inr ⟨_, (unpacking_sound allowed).change same, boxSupport profile scalars, path⟩
    · cases found
  · cases found

mutual

/-- A checked body is valid at another call relation when the isolated nodes
of the body validator have proofs there. -/
theorem check_sound_for (same : other =
    { primitives with call := other.call, applyClosure := other.applyClosure })
    (nodes : Validates certified profile module P callee tails drops other) :
    ∀ (witness : RouteWitness) (env : List (FunDecl .impure)) (code : Code .impure),
      witness.check profile module P callee tails joins drops tags scalars closures excluded checked
          env code = true →
        RouteBodyReady certified program runtime projectionIds P other functions callee
          module.statics module.cells tails joins drops tags scalars closures excluded checked
          (JoinEnv.ofList env) code
  | .leaf, env, code, valid => by
      cases code with
      | «return» fvarId => exact .return fvarId
      | unreach type => exact .unreachable type
      | _ => simp [check] at valid
  | .tail, env, code, valid => by
      cases code with
      | «let» declaration next =>
          simp only [check, Bool.and_eq_true, Bool.or_eq_true] at valid
          rcases valid.2 with ⟨boxHeader, inPlace⟩ | buffered
          · obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp boxHeader
            exact .orderedTail valid.1 (OrderedTail.ofCheck inPlace) header
          · exact .tail valid.1 (.inr ⟨SelfTailBufferedSite.ofCheck buffered⟩)
      | _ => simp [check] at valid
  | .filled next, env, code, valid => by
      unfold check at valid
      split at valid
      · rename_i d rest
        split at valid
        · rename_i tail found
          have later := check_sound_for same nodes next env tail valid
          refine fillNext?_elim same found fun ctor header layer setters little shape reference path => ?_
          rcases path with chain | ⟨_, support, helpers, chain⟩
          · exact .filled ctor header layer setters little shape reference chain later
          · exact .unpacked ctor header layer setters little support helpers shape reference chain later
        · cases valid
      · cases valid
  | .step node next, env, code, valid => by
      unfold check at valid
      split at valid
      · rename_i declaration rest
        simp only [Bool.and_eq_true] at valid
        have nextReady := check_sound_for same nodes next env rest valid.2
        rcases Bool.or_eq_true_iff.mp valid.1.1 with standard | present
        case inr =>
          unfold memberCheck at present
          split at present
          · refine BodyModule.checkPresentCallUsing_elim present fun call _ found internal notTail
              params accepted declared mask result => ?_
            have taken := valid.1.2
            simp only [letCheck, call.value_eq, Bool.and_eq_true, Bool.not_eq_true'] at taken
            refine .memberCall call found internal notTail params (fun erased => ?_) declared mask
              result (by rw [call.value_eq]; exact taken.1.2) nextReady
            rcases Bool.or_eq_true_iff.mp accepted with boxed | variables
            · obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp boxed
              exact header
            · exact absurd (List.all_eq_true.mp variables _ erased) Bool.false_ne_true
          · cases present
        have ready := nodes rfl standard
        have taken := valid.1.2
        unfold letCheck at taken
        split at taken
        · rename_i objectId shared
          exact .isShared ready shared nextReady
        · rename_i shape
          exact .pap taken ready shape nextReady
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at taken
          exact .letStep ready taken.1.1.1 taken.1.1.2 taken.1.2
            (fun on => smallCheck_sound (by simpa [on] using taken.2)) nextReady
      · simp only [Bool.and_eq_true] at valid
        exact .inc (nodes rfl valid.1) (check_sound_for same nodes next env _ valid.2)
      · simp only [Bool.and_eq_true] at valid
        exact .dec valid.1.1 (nodes rfl valid.1.2)
          (check_sound_for same nodes next env _ valid.2)
      · simp only [Bool.and_eq_true] at valid
        exact .objectSet (nodes rfl valid.1) (check_sound_for same nodes next env _ valid.2)
      · cases valid
  | .plain next, env, code, valid => by
      unfold check at valid
      split at valid
      · rename_i rest after
        rw [Bool.and_eq_true] at valid
        exact plainCheck_sound_for same valid.1 after (check_sound_for same nodes next env rest valid.2)
      · cases valid
  | .join body next, env, code, valid => by
      cases code with
      | jp declaration rest =>
          simp only [check, Bool.and_eq_true, Option.isNone_iff_eq_none] at valid
          exact .jp valid.1.1.1 valid.1.1.2 (check_sound_for same nodes body env _ valid.1.2)
            (check_sound_for same nodes next (declaration :: env) rest valid.2)
      | _ => simp [check] at valid
  | .fillJoin again next, env, code, valid => by
      unfold check at valid
      split at valid <;> try contradiction
      rename_i decl name ty discr reuse fresh
      split at valid <;> try contradiction
      rename_i suffix found
      simp only [Bool.and_eq_true] at valid
      obtain ⟨⟨test, left⟩, right⟩ := valid
      refine joinCheck_elim test fun on free lookup route box ctor header includes setters little => ?_
      have final := check_sound_for same nodes next env _ right
      have fill := joinFill?_sound found
      refine .fillJoin on free lookup route box ctor header includes setters
        (by rw [same]; exact little) (joinSupport same) (boxSupport profile scalars) fill ?_
        (check_sound_for same nodes again (decl :: env) _ left) final
      generalize fresh.getCode = code at fill
      obtain ⟨_, _, _, _, chain⟩ := fill
      exact readyOfFill same includes setters (by rw [same]; exact little) chain final
  | .jump, env, code, valid => by
      cases code with
      | jmp target arguments =>
          simp only [check, Bool.and_eq_true] at valid
          obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.2
          obtain ⟨declaration, declared⟩ := Option.isSome_iff_exists.mp valid.2
          exact .jmp arguments valid.1.1 header declared
      | _ => simp [check] at valid
  | .cases arms, env, code, valid => by
      unfold check at valid
      split at valid
      · rename_i typeName resultType discriminant alternatives
        simp only [Bool.and_eq_true] at valid
        have armsReady := checkArms_sound_for same nodes arms env alternatives valid.2
        have taken := valid.1
        unfold casesCheck at taken
        split at taken
        · rename_i type lookup
          simp only [Bool.or_eq_true, Bool.and_eq_true] at taken
          rcases taken with uint8 | ⟨⟨⟨on, hasLayer⟩, objectType⟩, bounded⟩
          · obtain rfl := eq_of_isConstType uint8
            by_cases route : caseAlternativesUseSwitch alternatives = true
            · exact .scalarSwitch lookup rfl route armsReady
            · exact .scalarIf lookup (by simpa using route) armsReady
          · obtain ⟨layer, _⟩ := Option.isSome_iff_exists.mp hasLayer
            refine .objectCases on layer lookup objectType (bounded.imp_right fun small => ?_)
              armsReady
            obtain ⟨⟨small⟩, _⟩ := Option.isSome_iff_exists.mp small
            rw [same]
            exact small
        · cases taken
      · cases valid
  termination_by structural witness => witness

/-- `check_sound_for` for every arm of a `cases`. -/
theorem checkArms_sound_for (same : other =
    { primitives with call := other.call, applyClosure := other.applyClosure })
    (nodes : Validates certified profile module P callee tails drops other) :
    ∀ (arms : List RouteWitness) (env : List (FunDecl .impure))
      (alternatives : List (Alt .impure)),
      checkArms profile module P callee tails joins drops tags scalars closures excluded checked
          arms env alternatives = true →
        ∀ alternative ∈ alternatives,
          RouteBodyReady certified program runtime projectionIds P other functions callee
            module.statics module.cells tails joins drops tags scalars closures excluded checked
            (JoinEnv.ofList env) alternative.getCode
  | [], _, alternatives, valid => by
      cases alternatives with
      | nil => exact fun _ member => nomatch member
      | cons => simp [checkArms] at valid
  | arm :: arms, env, alternatives, valid => by
      cases alternatives with
      | nil => exact fun _ member => nomatch member
      | cons head tail =>
          simp only [checkArms, Bool.and_eq_true] at valid
          intro alternative member
          rcases List.mem_cons.mp member with rfl | member
          · exact check_sound_for same nodes arm env _ valid.1
          · exact checkArms_sound_for same nodes arms env tail valid.2 alternative member
  termination_by structural arms => arms

end

/-- **The check of the counted route is sound.** A body `code` that passes `RouteWitness.check`
under the join declarations `env` is `RouteBodyReady` under their join environment, at the closed
terms of the call table `module`, for every program, module `P` and callee. -/
theorem check_sound :
    ∀ (witness : RouteWitness) (env : List (FunDecl .impure)) (code : Code .impure),
      witness.check profile module P callee tails joins drops tags scalars closures excluded checked
          env code = true →
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          module.statics module.cells tails joins drops tags scalars closures excluded checked
          (JoinEnv.ofList env) code :=
  check_sound_for rfl validates

/-- `check_sound` for every arm of a `cases`. -/
theorem checkArms_sound :
    ∀ (arms : List RouteWitness) (env : List (FunDecl .impure))
      (alternatives : List (Alt .impure)),
      checkArms profile module P callee tails joins drops tags scalars closures excluded checked
          arms env alternatives = true →
        ∀ alternative ∈ alternatives,
          RouteBodyReady certified program runtime projectionIds P primitives functions callee
            module.statics module.cells tails joins drops tags scalars closures excluded checked
            (JoinEnv.ofList env) alternative.getCode :=
  checkArms_sound_for rfl validates

end RouteWitness

end CertiLean.CompCert.V318.Concrete.Runtime
