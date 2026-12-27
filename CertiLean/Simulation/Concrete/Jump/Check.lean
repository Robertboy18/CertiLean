/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Check
public import CertiLean.Simulation.Concrete.Jump.Ready

import all Lean.Compiler.LCNF.Basic

/-!
# A Boolean check of bodies with join points and jumps

`JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
letCheck joins code` is a Boolean function, by structural recursion on the body, that the kernel
evaluates: it checks `code` against the constructors of `JoinBodyReady` under the join
declarations `joins` in scope (innermost first, `JoinEnv.ofList`), takes the `let`s that
`letCheck` accepts as `let` steps, and accepts the parts that `leafCheck` accepts as leaves. Three
tests stand for the invariant: `joinKeeps` (the join declarations that keep it), `letKeeps` (the
`let`s that keep it) and `objectShaped` (the locals that hold a constructor value in every state
of it, the discriminants of object `cases`). Its soundness theorem,
`JoinBodyReady.checkWith_sound`, concludes `JoinBodyReady invariant primitives directContext
returnType leaf letStep (JoinEnv.ofList joins) code` for every invariant, primitive set, program
and body, when the three tests are sound for `invariant`, every body that `leafCheck` accepts has
`leaf` and every `let` that `letCheck` accepts has `letStep`.

`JoinBodyReady.check` is `checkWith` at the trivial invariant (every join and `let` kept, no
object `cases`), and `JoinBodyReady.check_sound` its soundness at `fun _ => True`. The join
lookups compare variables with `==` on `FVarId`, once per join in scope, as `JoinEnv.insert`
does.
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

/-- The join environment of the join declarations `joins`, the innermost first: each one is
inserted over the ones after it. -/
def JoinEnv.ofList : List (FunDecl .impure) → JoinEnv
  | [] => JoinEnv.empty
  | declaration :: joins => (JoinEnv.ofList joins).insert declaration

/-- `returnCheck directContext returnType fvarId`: the returned local `fvarId` has the
representation of `returnType` (`ReturnTypeReadiness.checkReturn`). -/
def JoinBodyReady.returnCheck (directContext : Direct.Context) (returnType : Expr)
    (fvarId : FVarId) : Bool :=
  match ReturnTypeReadiness.checkReturn directContext returnType fvarId with
  | .ok _ => true
  | .error _ => false

/-- `returnCheck` is sound. -/
theorem JoinBodyReady.returnCheck_sound {directContext : Direct.Context} {returnType : Expr}
    {fvarId : FVarId}
    (checked : returnCheck directContext returnType fvarId = true) :
    ReturnTypeReadiness.ReturnReady directContext returnType fvarId := by
  unfold returnCheck at checked
  split at checked
  · rename_i ready _
    exact ready.down
  · cases checked

/-- `byteCheck directContext fvarId`: the local `fvarId` has the type `UInt8` in
`directContext` (`isConstType`). -/
def JoinBodyReady.byteCheck (directContext : Direct.Context) (fvarId : FVarId) : Bool :=
  match directContext.localType fvarId with
  | some type => isConstType ``UInt8 type
  | none => false

/-- `byteCheck` is sound. -/
theorem JoinBodyReady.byteCheck_sound {directContext : Direct.Context} {fvarId : FVarId}
    (checked : byteCheck directContext fvarId = true) :
    directContext.localType fvarId = some ImpureType.uint8 := by
  unfold byteCheck at checked
  split at checked
  · rename_i type lookup
    rw [lookup, eq_of_isConstType checked]
    rfl
  · cases checked

/-- `joinFreeArm directContext code`: the emitter emits no join point for `code`. -/
def JoinBodyReady.joinFreeArm (directContext : Direct.Context) (code : Code .impure) : Bool :=
  match Direct.emitJoinPoints directContext code with
  | .ok [] => true
  | _ => false

/-- `joinFreeArm` is sound. -/
theorem JoinBodyReady.joinFreeArm_sound {directContext : Direct.Context} {code : Code .impure}
    (checked : joinFreeArm directContext code = true) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  unfold joinFreeArm at checked
  split at checked
  · assumption
  · cases checked

/-- `objectCheck directContext fvarId`: the local `fvarId` has an object type in `directContext`
(`Direct.isObjectType`). -/
def JoinBodyReady.objectCheck (directContext : Direct.Context) (fvarId : FVarId) : Bool :=
  match directContext.localType fvarId with
  | some type => Direct.isObjectType type
  | none => false

/-- `objectCheck` is sound. -/
theorem JoinBodyReady.objectCheck_sound {directContext : Direct.Context} {fvarId : FVarId}
    (checked : objectCheck directContext fvarId = true) :
    ∃ type, directContext.localType fvarId = some type ∧ Direct.isObjectType type = true := by
  unfold objectCheck at checked
  split at checked
  · rename_i type lookup
    exact ⟨type, lookup, checked⟩
  · cases checked

/-- `scalarLiteralValue value`: `value` is an unboxed scalar literal (`isScalarLiteral`). -/
def JoinBodyReady.scalarLiteralValue : LetValue .impure → Bool
  | .lit literal => isScalarLiteral literal
  | _ => false

/-- `scalarLiteralValue` is sound. -/
theorem JoinBodyReady.scalarLiteralValue_sound {value : LetValue .impure}
    (checked : scalarLiteralValue value = true) :
    ∃ literal, value = .lit literal ∧ LiteralLowering.IsScalarLiteral literal := by
  cases value <;> simp only [scalarLiteralValue, Bool.false_eq_true] at checked
  exact ⟨_, rfl, isScalarLiteral_sound checked⟩

/-- `naturalValue declaration`: `declaration` binds a natural literal below `UInt32.size` to a
local of an object type. -/
def JoinBodyReady.naturalValue (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .lit (.nat literal) => decide (literal < UInt32.size) && Direct.isObjectType declaration.type
  | _ => false

/-- `naturalValue` is sound. -/
theorem JoinBodyReady.naturalValue_sound {declaration : LetDecl .impure}
    (checked : naturalValue declaration = true) :
    ∃ literal, declaration.value = .lit (.nat literal) ∧ literal < UInt32.size ∧
      Direct.isObjectType declaration.type = true := by
  unfold naturalValue at checked
  split at checked
  · next literal value =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact ⟨literal, value, checked⟩
  · cases checked

mutual

/-- The Boolean check of `JoinBodyReady` under the join declarations `joins`, with three tests
about the invariant: `joinKeeps` for the join declarations, `letKeeps` for the `let` steps and
`objectShaped` for the discriminants of object `cases`. It accepts a `return` whose local has
the representation of `returnType`, a `jmp` to a join of `joins`, a `jp` that `joinKeeps`
accepts, whose variable no join of `joins` binds, with a checked body and a checked
continuation under the extended joins, a `let` that `letKeeps` accepts of an unboxed scalar
literal, of a natural literal below `UInt32.size` with an object type (`naturalValue`) or that
`letCheck` accepts, before checked code, a `cases` whose arms emit no join point and are checked,
on a `UInt8` local that the emitter lowers to an `if` or on a local with an object type that
`objectShaped` accepts, or a body that `leafCheck` accepts. -/
def JoinBodyReady.checkWith (joinKeeps : FunDecl .impure → Bool)
    (letKeeps : LetDecl .impure → Bool) (objectShaped : FVarId → Bool)
    (directContext : Direct.Context) (returnType : Expr)
    (leafCheck : Code .impure → Bool) (letCheck : LetDecl .impure → Bool)
    (joins : List (FunDecl .impure)) :
    Code .impure → Bool
  | .return fvarId => returnCheck directContext returnType fvarId || leafCheck (.return fvarId)
  | .jmp fvarId arguments =>
      (JoinEnv.ofList joins fvarId).isSome || leafCheck (.jmp fvarId arguments)
  | .jp ⟨fvarId, binderName, params, type, value⟩ next =>
      (joinKeeps ⟨fvarId, binderName, params, type, value⟩ &&
          (JoinEnv.ofList joins fvarId).isNone &&
          JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType
            leafCheck letCheck joins value &&
          JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType
            leafCheck letCheck (⟨fvarId, binderName, params, type, value⟩ :: joins) next) ||
        leafCheck (.jp ⟨fvarId, binderName, params, type, value⟩ next)
  | .let declaration next =>
      (letKeeps declaration &&
          (scalarLiteralValue declaration.value || naturalValue declaration ||
            letCheck declaration) &&
          JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType
            leafCheck letCheck joins next) ||
        leafCheck (.let declaration next)
  | .cases ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩ =>
      (byteCheck directContext discriminant &&
          !caseAlternativesUseSwitch alternatives &&
          JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
            leafCheck letCheck joins alternatives) ||
        (objectShaped discriminant && objectCheck directContext discriminant &&
          JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
            leafCheck letCheck joins alternatives) ||
        leafCheck (.cases ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩)
  | .inc objectId count check true next =>
      JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType
        leafCheck letCheck joins next || leafCheck (.inc objectId count check true next)
  | code => leafCheck code

/-- `JoinBodyReady.checkAltsWith … alternatives`: every alternative emits no join point and is
checked by `JoinBodyReady.checkWith`. -/
def JoinBodyReady.checkAltsWith (joinKeeps : FunDecl .impure → Bool)
    (letKeeps : LetDecl .impure → Bool) (objectShaped : FVarId → Bool)
    (directContext : Direct.Context) (returnType : Expr)
    (leafCheck : Code .impure → Bool) (letCheck : LetDecl .impure → Bool)
    (joins : List (FunDecl .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | .alt _ _ code _ :: alternatives =>
      joinFreeArm directContext code &&
        JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
          letCheck joins code &&
        JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck letCheck joins alternatives
  | .ctorAlt _ code _ :: alternatives =>
      joinFreeArm directContext code &&
        JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
          letCheck joins code &&
        JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck letCheck joins alternatives
  | .default code :: alternatives =>
      joinFreeArm directContext code &&
        JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
          letCheck joins code &&
        JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck letCheck joins alternatives

end

/-- The Boolean check of `JoinBodyReady` at the trivial invariant: `checkWith` that keeps every
join and every `let` and takes no object `cases`. -/
def JoinBodyReady.check (directContext : Direct.Context) (returnType : Expr)
    (leafCheck : Code .impure → Bool) (letCheck : LetDecl .impure → Bool)
    (joins : List (FunDecl .impure)) :
    Code .impure → Bool :=
  JoinBodyReady.checkWith (fun _ => true) (fun _ => true) (fun _ => false) directContext
    returnType leafCheck letCheck joins

mutual

/-- **Soundness of `JoinBodyReady.checkWith`.** A body that the check accepts under the join
declarations `joins` is certified by `JoinBodyReady` at the invariant `invariant`, the primitive
set `primitives` and the join environment of `joins`, when the joins that `joinKeeps` accepts
keep the invariant (`joinSound`), the `let`s that `letKeeps` accepts keep it (`letKeepsSound`),
every state of the invariant reads an `ObjectTagDiscriminant` value from the locals that
`objectShaped` accepts (`objectSound`), every body that `leafCheck` accepts has `leaf`
(`leafSound`) and every `let` that `letCheck` accepts has `letStep` (`letSound`). -/
theorem JoinBodyReady.checkWith_sound {invariant : Runtime.State → Prop}
    {primitives : Runtime.Primitives} {joinKeeps : FunDecl .impure → Bool}
    {letKeeps : LetDecl .impure → Bool} {objectShaped : FVarId → Bool}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    (joinSound : ∀ declaration, joinKeeps declaration = true →
      JumpPreserves invariant primitives declaration)
    (letKeepsSound : ∀ declaration, letKeeps declaration = true →
      LetPreserves invariant primitives declaration)
    (objectSound : ∀ discriminant, objectShaped discriminant = true →
      ∀ (sourceState : Runtime.State) (value : Runtime.Value), invariant sourceState →
        sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value)
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
          letCheck joins code = true →
        JoinBodyReady invariant primitives directContext returnType leaf letStep
          (JoinEnv.ofList joins) code
  | _, .return fvarId, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true] at checked
      rcases checked with checked | checked
      · exact .return fvarId (returnCheck_sound checked)
      · exact .leaf (leafSound _ checked)
  | _, .jmp fvarId arguments, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true] at checked
      rcases checked with checked | checked
      · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp checked
        exact .jmp arguments found
      · exact .leaf (leafSound _ checked)
  | joins, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with ⟨⟨⟨keeps, fresh⟩, body⟩, rest⟩ | checked
      · exact .jp (Option.isNone_iff_eq_none.mp fresh) (joinSound _ keeps)
          (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins value body)
          (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            (⟨fvarId, binderName, params, type, value⟩ :: joins) next rest)
      · exact .leaf (leafSound _ checked)
  | joins, .let declaration next, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with ⟨⟨keeps, (literal | natural) | step⟩, rest⟩ | checked
      · obtain ⟨_, valueShape, scalarLiteral⟩ := scalarLiteralValue_sound literal
        exact .scalarLiteralLet valueShape scalarLiteral (letKeepsSound _ keeps)
          (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins next rest)
      · obtain ⟨_, valueShape, range, objectType⟩ := naturalValue_sound natural
        exact .naturalLet valueShape range objectType (letKeepsSound _ keeps)
          (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins next rest)
      · exact .stepLet (letSound _ step) (letKeepsSound _ keeps)
          (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins next rest)
      · exact .leaf (leafSound _ checked)
  | joins, .cases ⟨_, _, discriminant, ⟨alternatives⟩⟩, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        at checked
      rcases checked with (⟨⟨byte, route⟩, arms⟩ | ⟨⟨shaped, object⟩, arms⟩) | checked
      · have armsSound :=
          JoinBodyReady.checkAltsWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins alternatives arms
        exact .scalarIf (byteCheck_sound byte) route (fun alt member => (armsSound alt member).1)
          fun alt member => (armsSound alt member).2
      · have armsSound :=
          JoinBodyReady.checkAltsWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins alternatives arms
        obtain ⟨_, lookup, objectType⟩ := objectCheck_sound object
        exact .objectCases lookup objectType (objectSound discriminant shaped)
          (fun alt member => (armsSound alt member).1) fun alt member => (armsSound alt member).2
      · exact .leaf (leafSound _ checked)
  | _, .fun _ _ _, checked => .leaf (leafSound _ checked)
  | _, .unreach _, checked => .leaf (leafSound _ checked)
  | _, .oset _ _ _ _ _, checked => .leaf (leafSound _ checked)
  | _, .uset _ _ _ _ _, checked => .leaf (leafSound _ checked)
  | _, .sset _ _ _ _ _ _ _, checked => .leaf (leafSound _ checked)
  | _, .setTag _ _ _ _, checked => .leaf (leafSound _ checked)
  | joins, .inc _ _ _ true next _, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true] at checked
      rcases checked with rest | checked
      · exact .persistentInc (JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound
          leafSound letSound joins next rest)
      · exact .leaf (leafSound _ checked)
  | _, .inc _ _ _ false _ _, checked => .leaf (leafSound _ checked)
  | _, .dec _ _ _ _ _ _ _, checked => .leaf (leafSound _ checked)
  | _, .del _ _ _, checked => .leaf (leafSound _ checked)

/-- Soundness of `JoinBodyReady.checkAltsWith`: every alternative emits no join point and is
certified. -/
theorem JoinBodyReady.checkAltsWith_sound {invariant : Runtime.State → Prop}
    {primitives : Runtime.Primitives} {joinKeeps : FunDecl .impure → Bool}
    {letKeeps : LetDecl .impure → Bool} {objectShaped : FVarId → Bool}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    (joinSound : ∀ declaration, joinKeeps declaration = true →
      JumpPreserves invariant primitives declaration)
    (letKeepsSound : ∀ declaration, letKeeps declaration = true →
      LetPreserves invariant primitives declaration)
    (objectSound : ∀ discriminant, objectShaped discriminant = true →
      ∀ (sourceState : Runtime.State) (value : Runtime.Value), invariant sourceState →
        sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value)
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration) :
    ∀ (joins : List (FunDecl .impure)) (alternatives : List (Alt .impure)),
      JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck letCheck joins alternatives = true →
        ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [] ∧
          JoinBodyReady invariant primitives directContext returnType leaf letStep
            (JoinEnv.ofList joins) alt.getCode
  | _, [], _, _, member => nomatch member
  | joins, .alt _ _ code _ :: alternatives, checked, selected, member => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨joinFreeArm_sound checked.1.1,
          JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins code checked.1.2⟩
      · exact JoinBodyReady.checkAltsWith_sound joinSound letKeepsSound objectSound leafSound
          letSound joins alternatives checked.2 selected member
  | joins, .ctorAlt _ code _ :: alternatives, checked, selected, member => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨joinFreeArm_sound checked.1.1,
          JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins code checked.1.2⟩
      · exact JoinBodyReady.checkAltsWith_sound joinSound letKeepsSound objectSound leafSound
          letSound joins alternatives checked.2 selected member
  | joins, .default code :: alternatives, checked, selected, member => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨joinFreeArm_sound checked.1.1,
          JoinBodyReady.checkWith_sound joinSound letKeepsSound objectSound leafSound letSound
            joins code checked.1.2⟩
      · exact JoinBodyReady.checkAltsWith_sound joinSound letKeepsSound objectSound leafSound
          letSound joins alternatives checked.2 selected member

end

/-- **Soundness of `JoinBodyReady.check`.** A body that the check accepts under the join
declarations `joins` is certified by `JoinBodyReady` at the trivial invariant, every primitive
set and the join environment of `joins`, when every body that `leafCheck` accepts has `leaf`
(`leafSound`) and every `let` that `letCheck` accepts has `letStep` (`letSound`):
`checkWith_sound` with `jumpPreserves_true` and `letPreserves_true`. -/
theorem JoinBodyReady.check_sound {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      JoinBodyReady.check directContext returnType leafCheck letCheck joins code = true →
        JoinBodyReady (fun _ => True) primitives directContext returnType leaf letStep
          (JoinEnv.ofList joins) code :=
  JoinBodyReady.checkWith_sound (fun _ _ => jumpPreserves_true) (fun _ _ => letPreserves_true)
    (fun _ absent => nomatch absent) leafSound letSound

section Framed

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot}

/--
**The framed simulation of a checked body.** A body that `JoinBodyReady.check` accepts under no
join declaration, whose leaves (the bodies that `leafCheck` accepts, which have `leaf`) have the
framed simulation, and whose `let` steps (the `let`s that `letCheck` accepts, which have
`letStep`) are simulated by `stepRecursive`, has the framed simulation at every execution
continuation, Clight tail, source join environment and result: `JoinBodyReady.framedUnder` at
`JoinBodyReady.check_sound`, from the empty join bodies
(`FramedLocatedRecursiveUnder.recursiveOnAt_of_empty`). Compiler IR → C refinement, for every program and
body.
-/
theorem JoinBodyReady.framedOn_of_check
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {leafCheck : Code .impure → Bool} {leaf : Code .impure → Prop}
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (leafRecursive :
      ∀ ⦃code : Code .impure⦄, leaf code →
        ∀ ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄ (sourceJoins : JoinEnv)
          (sourceResult : ExecResult (Runtime.model primitives)),
          FramedLocatedRecursiveOn (fun _ => True) program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType sourceJoins sourceResult code
            clightTail root)
    (stepRecursive :
      ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env next clightTail root →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            directContext lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory returnType env (.let declaration next) clightTail
            root)
    {code : Code .impure}
    (checked : JoinBodyReady.check directContext returnType leafCheck letCheck [] code = true)
    (executionContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (clightTail : List Clight.Statement) (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives)) :
    FramedLocatedRecursiveOn (fun _ => True) program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult code clightTail
      root :=
  ((JoinBodyReady.check_sound (primitives := primitives) leafSound letSound [] code
      checked).framedUnder argumentsEnvironment header literalHeader structural
      compatibility literalEnvironment literalRefinement leafRecursive stepRecursive
      (executionContinuation := executionContinuation) (clightTail := clightTail)
      FramedJoinBodies.empty).recursiveOnAt_of_empty sourceJoins sourceResult

end Framed

end CertiLean.CompCert.V318.Concrete.Runtime
