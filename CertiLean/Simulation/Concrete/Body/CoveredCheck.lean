/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.NameBytes
import CertiLean.Simulation.Concrete.Body.Check
import CertiLean.Simulation.Concrete.Heap.CoveredRun

/-!
# The owned locals left after a node of a covered body

A covered body (`CoveredRunReady`, Simulation/Concrete/Heap/CoveredRun.lean) tracks its owned
locals, a list with one entry per owned reference. A nonpersistent `dec x` consumes one copy of `x`
and a call consumes one copy of each argument at an owned parameter: the constructors `decCall`
and `call` take the remaining owned locals `kept` with a permutation `owned.Perm (consumed ++
kept)`. This module computes `kept` by construction, so a checker needs no permutation search:

* `consumeOwned consumed owned`: remove one copy of each local of `consumed` from `owned`, in
  order, or `none` when one is missing. The locals are compared by the UTF-8 bytes of their names
  (`Utf8.FVarId.bytesBEq`); the cost is the length of `consumed` times the length of `owned`.
* `consumeOwned_perm`: when it returns `some kept`, `owned` is a permutation of
  `consumed ++ kept`, for every pair of lists.
* `CoveredRunReady.mono`: a covered body stays covered at every larger headroom, for every body.
* `CoveredCallsChecked directContext caller signatures call`: the call check `call` accepts only
  call `let`s with the premises of the `call` constructor that do not read the owned locals, at
  the borrow flags and the cost of the callee; `CoveredCallsChecked.none`, the check that accepts
  no call.
* `checkCoveredBody context call fuel budget owned code`: the check of a covered body in the
  direct context `context` with the call check `call`, with at most `fuel` nested nodes, within
  the headroom `budget` (each path spends at most `budget` on its `inc` counts and the costs of its
  calls): `return x` of an owned local, a nonpersistent `inc x n` with `n ≤ LEAN_RC_INC_MAX`
  (`x` gains `n` owned copies),
  a nonpersistent `dec x 1 c false none` or `dec x 1 c false (some n)` with `n < 2 ^ 32` of an
  owned local (one copy consumed by `consumeOwned`),
  the persistent `inc` and `dec`, the `let` of a projection with an object type (a borrowed local),
  of a `UInt8`, `UInt16` or `UInt32` unbox, of a scalar literal or of a `Nat` literal below
  `UInt32.size` with an object type (an owned scalar local), a call `let` that `call`
  accepts on owned locals (the copies at the owned parameters consumed by `consumeOwned`, the
  result owned), whose local is not owned, and a `cases` on a `UInt8` local whose alternatives
  emit no join points and pass the check on the same owned locals. Linear in the nodes of the
  body.
* `checkCoveredBody_sound`: for every body that passes `checkCoveredBody` with a
  `CoveredCallsChecked` call check and whose returns have the result representation
  (`ReturnTypeReadiness.CodeReady`), at every runtime interface with the reference-count layer,
  decrement, boxing and literal steps of the primitives, the increment, decrement and literal header
  certificates, the projection identifiers, certificate and composites of the generated main and a
  function declaration of the direct context, and every final headroom `finalHeadroom`, the body
  is `CoveredRunReady` on `owned` from `finalHeadroom + budget` to `finalHeadroom`.
-/

namespace CertiLean.Runtime

open Lean

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- Remove one copy of each local of `consumed` from `owned`, in order, or `none` when one is
missing. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def consumeOwned : List FVarId → List FVarId → Option (List FVarId)
  | [], owned => some owned
  | id :: ids, owned => if owned.elem id then consumeOwned ids (owned.erase id) else none

/-- When `consumeOwned consumed owned` returns `some kept`, `owned` is a permutation of
`consumed ++ kept`. -/
theorem consumeOwned_perm :
    ∀ {consumed owned kept : List FVarId}, consumeOwned consumed owned = some kept →
      owned.Perm (consumed ++ kept)
  | [], owned, kept, found => by
      simp only [consumeOwned, Option.some.injEq] at found
      subst found
      exact List.Perm.refl _
  | id :: ids, owned, kept, found => by
      unfold consumeOwned at found
      split at found
      · rename_i present
        have member : id ∈ owned := by simpa using present
        exact (List.perm_cons_erase member).trans ((consumeOwned_perm found).cons id)
      · cases found

end ByteComparisons

end CertiLean.Runtime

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

/-- `CoveredRunReady` at a larger headroom: the headroom is a bound that only the `return` reads
(`finalHeadroom ≤ headroom`), and `inc` and `call` add their counts to it. So a body checked within
a budget is covered at every larger cost. -/
theorem CoveredRunReady.mono {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    ∀ {headroom'}, headroom ≤ headroom' →
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom' owned code := by
  induction ready with
  | «return» fvarId ready le owned_mem =>
      exact fun more => .return fvarId ready (Nat.le_trans le more) owned_mem
  | projection a b c d e f _ ih => exact fun more => .projection a b c d e f (ih more)
  | @inc headroom _ _ count _ _ includes header small _ ih =>
      intro headroom' more
      obtain ⟨extra, rfl⟩ : ∃ extra, headroom' = headroom + extra + count :=
        ⟨headroom' - count - headroom, by omega⟩
      exact .inc includes header small (ih (Nat.le_add_right _ _))
  | decCall a b c d _ ih => exact fun more => .decCall a b c d (ih more)
  | persistentInc _ ih => exact fun more => .persistentInc (ih more)
  | persistentDec a _ ih => exact fun more => .persistentDec a (ih more)
  | @call headroom _ _ _ _ _ signature _ a notTail b c d e f g h i j _ ih =>
      intro headroom' more
      obtain ⟨extra, rfl⟩ : ∃ extra, headroom' = headroom + extra + signature.cost :=
        ⟨headroom' - signature.cost - headroom, by omega⟩
      exact .call a notTail b c d e f g h i j (ih (Nat.le_add_right _ _))
  | scalarLiteral a b c d e f _ ih => exact fun more => .scalarLiteral a b c d e f (ih more)
  | unbox a b c d e f g _ ih => exact fun more => .unbox a b c d e f g (ih more)
  | scalarIf a b c _ ih =>
      exact fun more => .scalarIf a b c fun alternative member => ih alternative member more
  | scalarSwitch a b c d _ ih =>
      exact fun more => .scalarSwitch a b c d fun alternative member => ih alternative member more
  | decKnownCall a b c d e _ ih => exact fun more => .decKnownCall a b c d e (ih more)
  | boxedScalar a b c d e f g _ ih => exact fun more => .boxedScalar a b c d e f g (ih more)
  | natural a b c d e f g _ ih => exact fun more => .natural a b c d e f g (ih more)
  | reference a b c d e f g h i _ ih => exact fun more => .reference a b c d e f g h i (ih more)
  | scalarSet a b c d e f _ ih => exact fun more => .scalarSet a b c d e f (ih more)
  | unboxNarrow a b c d e f g _ ih => exact fun more => .unboxNarrow a b c d e f g (ih more)
  | usizeSet a b c d _ ih => exact fun more => .usizeSet a b c d (ih more)

/-- `CoveredCallsChecked directContext caller signatures call`: every call `let` that `call`
accepts, with the borrow flags `flags` on the locals `ids` at the cost `cost`, has the premises of
the `call` constructor of `CoveredRunReady` that do not read the owned locals. It is a non-tail
full application of a counted declaration of `signatures` in the generated function `caller`
(`CallLet`), on the locals `ids`, with the argument types of the parameters of the declaration and
a result of the type of the `let`, whose parameters have the borrow flags `flags`, whose
signature has the cost `cost`, and whose `let` local has no object type when the callee has no
object result. -/
def CoveredCallsChecked (directContext : Direct.Context) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) : Prop :=
  ∀ {declaration : LetDecl .impure} {next : Code .impure} {flags : List Bool}
    {ids : List FVarId} {cost : Nat}, call declaration next = some (flags, ids, cost) →
    ∃ (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (signature : CountedSignature certified program runtime),
      Direct.isTailCall directContext (.let declaration next) = false ∧
        signatures callLet.name = some signature ∧
        callLet.arguments.toList = ids.map (fun id => (.fvar id : Arg .impure)) ∧
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList ∧
        (∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type) ∧
        signature.callee.declaration.params.toList.map (·.borrow) = flags ∧
        signature.cost = cost ∧
        (Direct.isObjectType signature.callee.declaration.type = false →
          ScalarLocal directContext declaration.fvarId)

/-- The call check that accepts no call is `CoveredCallsChecked`, at every direct context,
generated function and signatures. -/
theorem CoveredCallsChecked.none {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)} :
    CoveredCallsChecked directContext caller signatures fun _ _ => none :=
  fun found => nomatch found

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- Whether a `let` binds, at an object type, a value that lowers to `lean_box(index)` with
`index < 2 ^ 31`: `◾`, or a constructor without runtime fields (`Clight1.BoxedScalarValue`). -/
def boxedScalarLet (declaration : LetDecl .impure) : Bool :=
  (match declaration.value with
    | .erased => true
    | .ctor info _ =>
        info.size == 0 && info.usize == 0 && info.ssize == 0 && decide (info.cidx < 2 ^ 31)
    | _ => false) &&
    Direct.isObjectType declaration.type

/-- A `let` that passes `boxedScalarLet` binds a value that lowers to `lean_box(index)` for an
`index < 2 ^ 31`, at an object type. -/
theorem boxedScalarLet_sound {declaration : LetDecl .impure}
    (checked : boxedScalarLet declaration = true) :
    (∃ index, Clight1.BoxedScalarValue index declaration.value ∧ index < 2 ^ 31) ∧
      Direct.isObjectType declaration.type = true := by
  unfold boxedScalarLet at checked
  rw [Bool.and_eq_true] at checked
  refine ⟨?_, checked.2⟩
  have value := checked.1
  split at value
  · rename_i valueShape
    exact ⟨0, valueShape ▸ .erased, by decide⟩
  · rename_i info arguments valueShape
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at value
    obtain ⟨⟨⟨size, usize⟩, ssize⟩, fit⟩ := value
    exact ⟨info.cidx, valueShape ▸ .constructor ⟨size, usize, ssize⟩, fit⟩
  · cases value

/-- Whether the local `id` has no object type in `context`: its type is no object type, or it
has none. -/
def scalarLocal (context : Direct.Context) (id : FVarId) : Bool :=
  match context.localType id with
  | some type => !Direct.isObjectType type
  | none => true

/-- A local that passes `scalarLocal` has no object type (`ScalarLocal`). -/
theorem scalarLocal_sound {context : Direct.Context} {id : FVarId}
    (checked : scalarLocal context id = true) : ScalarLocal context id := by
  intro type lookup
  simpa [scalarLocal, lookup] using checked

/-- The locals of the arguments `arguments`, when each argument is a local of object type in
`context`. -/
def objectArguments (context : Direct.Context) : List (Arg .impure) → Option (List FVarId)
  | [] => some []
  | .fvar id :: arguments =>
      match context.localType id with
      | some type =>
          if Direct.isObjectType type then (objectArguments context arguments).map (id :: ·)
          else none
      | none => none
  | _ :: _ => none

/-- `objectArguments` is sound: the arguments are the locals it returns, each of object type. -/
theorem objectArguments_sound {context : Direct.Context} :
    ∀ {arguments : List (Arg .impure)} {ids : List FVarId},
      objectArguments context arguments = some ids →
      arguments = ids.map (fun id => .fvar id) ∧
        ∀ id ∈ ids, ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true
  | [], ids, found => by
      simp only [objectArguments, Option.some.injEq] at found
      subst found
      exact ⟨rfl, fun _ member => by cases member⟩
  | .fvar id :: arguments, ids, found => by
      unfold objectArguments at found
      split at found
      · rename_i type lookup
        split at found
        · rename_i objectType
          cases rest : objectArguments context arguments with
          | none => simp [rest] at found
          | some restIds =>
              simp only [rest, Option.map_some, Option.some.injEq] at found
              subst found
              obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound rest
              refine ⟨by rw [arguments_eq]; rfl, ?_⟩
              intro other member
              rcases List.mem_cons.mp member with same | member
              · subst same
                exact ⟨type, lookup, objectType⟩
              · exact objectTypes other member
        · cases found
      · cases found
  | .erased :: _, _, found => by simp [objectArguments] at found
  | .type _ impure :: _, _, _ => nomatch impure

/-- How often `id` is an argument of a full application or a constructor `let` in `code`, within
`fuel` nodes, summed over the alternatives of a `cases`: the owned copies that a boxed-scalar `let`
of `id` gives the rest of the body (`checkCoveredBody`), one for each call or constructor that may
consume it, since a value that is not a heap reference may be owned any number of times
(`OwnedLocalsCovered.share`). -/
def argumentUses (id : FVarId) : Nat → Code .impure → Nat
  | 0, _ => 0
  | fuel + 1, .let declaration next =>
      (match declaration.value with
        | .fap _ arguments | .ctor _ arguments =>
            arguments.toList.countP fun argument =>
              match argument with
              | .fvar other => other == id
              | _ => false
        | _ => 0) + argumentUses id fuel next
  | fuel + 1, .inc _ _ _ _ next => argumentUses id fuel next
  | fuel + 1, .dec _ _ _ _ _ next => argumentUses id fuel next
  | fuel + 1, .sset _ _ _ _ _ next => argumentUses id fuel next
  | fuel + 1, .uset _ _ _ next => argumentUses id fuel next
  | fuel + 1, .cases (.mk _ _ _ ⟨alternatives⟩) =>
      alternatives.foldl
        (fun total alternative => total + argumentUses id fuel alternative.getCode) 0
  | _, _ => 0

/-- The check of a covered body on the owned locals `owned`, in the direct context `context`, with
the call check `call`, with at most `fuel` nested nodes, within the headroom `budget`: `return x` of
an owned local, a nonpersistent `inc x n` with `n ≤ LEAN_RC_INC_MAX` and `n ≤ budget` (the rest of
the body within `budget - n`), a nonpersistent `dec x 1 c false none` or `dec x 1 c false (some n)`
with `n < 2 ^ 32` of an owned local (`consumeOwned`), the persistent `inc` and `dec`, `let y := x.i`
with an object type (`y` is borrowed, not owned), `let y := unbox x` with type `UInt8`, `UInt16` or
`UInt32` and `let y := l` of a scalar literal `l` (`y` is owned, holds a scalar and has no object
type, `scalarLocal`), `let y := n` of a `Nat` literal `n` below `UInt32.size` with an object type
(`y` is owned and holds a tagged scalar), `let y := v` of a value `v` that `boxedScalarLet` takes
(`y` is owned `1 + argumentUses` times, once more per call or constructor argument after it, and
holds a boxed scalar), any other `let y` that `call` accepts with the borrow flags
`flags` on owned locals `ids` at a cost `cost ≤ budget` (the copies of `ids` at the owned positions
of `flags` are consumed by `consumeOwned`, `y` is owned after the call, and the rest of the body is
within `budget - cost`), `let y := ctor x₁ … xₙ` of a constructor with fields or scalar data whose
arguments are locals of object types (`objectArguments`; their copies are consumed by `consumeOwned`
and `y` is owned), where `y` is not an owned local, a scalar store `sset x[i, o] := y : t` whose
offset `8 * i + o` fits in 32 bits and whose address `8 + 8 * i + o` is aligned for the store of `t`
(`ScalarSetRuntimeLayer.storeAlignment`) on the same owned locals, a machine-word store
`uset x[i] := y` whose index `i` fits in 32 bits on the same owned locals, and a `cases` on a
`UInt8` local (of a type that emits to `uint8_t` on the `switch` route) whose alternatives emit no
join points and pass the check on the same owned locals within the same budget. The locals are
compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). The cost is linear in the
nodes of the body, each node at most the cost of `call` and the length of `owned` times the number
of locals it consumes. -/
def checkCoveredBody (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → Nat → List FVarId → Code .impure → Bool
  | 0, _, _, _ => false
  | _ + 1, _, owned, .return fvarId => owned.elem fvarId
  | fuel + 1, budget, owned, .inc objectId count _ persistent next =>
      if persistent then checkCoveredBody context call fuel budget owned next
      else
        decide (count ≤ 0x10000) && decide (count ≤ budget) &&
          checkCoveredBody context call fuel (budget - count)
            (List.replicate count objectId ++ owned) next
  | fuel + 1, budget, owned, .dec objectId count _ persistent objects next =>
      if persistent then checkCoveredBody context call fuel budget owned next
      else
        count == 1 &&
          (match objects with
            | none => true
            | some objectCount => decide (objectCount < 2 ^ 32)) &&
          match CertiLean.Runtime.consumeOwned [objectId] owned with
          | some kept => checkCoveredBody context call fuel budget kept next
          | none => false
  | fuel + 1, budget, owned, .let declaration next =>
      !(owned.elem declaration.fvarId) &&
        match declaration.value with
        | .oproj _ _ =>
            Direct.isObjectType declaration.type &&
              checkCoveredBody context call fuel budget owned next
        | .unbox _ =>
            (isConstType ``UInt32 declaration.type || isConstType ``UInt8 declaration.type ||
                isConstType ``UInt16 declaration.type) && scalarLocal context declaration.fvarId &&
              checkCoveredBody context call fuel budget (declaration.fvarId :: owned) next
        | .lit (.nat literal) =>
            decide (literal < UInt32.size) && Direct.isObjectType declaration.type &&
              checkCoveredBody context call fuel budget (declaration.fvarId :: owned) next
        | .lit literal =>
            isScalarLiteral literal && scalarLocal context declaration.fvarId &&
              checkCoveredBody context call fuel budget (declaration.fvarId :: owned) next
        | _ =>
            (boxedScalarLet declaration &&
              checkCoveredBody context call fuel budget
                (List.replicate (argumentUses declaration.fvarId fuel next) declaration.fvarId ++
                  declaration.fvarId :: owned) next) ||
            ((match call declaration next with
              | some (flags, ids, cost) =>
                  decide (cost ≤ budget) && ids.all (fun id => owned.elem id) &&
                    match CertiLean.Runtime.consumeOwned
                        (CertiLean.Runtime.ownedArguments flags ids) owned with
                    | some kept =>
                        checkCoveredBody context call fuel (budget - cost)
                          (declaration.fvarId :: kept) next
                    | none => false
              | none => false) ||
              match declaration.value with
              | .ctor info arguments =>
                  !(info.size == 0 && info.usize == 0 && info.ssize == 0) &&
                    match objectArguments context arguments.toList with
                    | some ids =>
                        match CertiLean.Runtime.consumeOwned ids owned with
                        | some kept =>
                            checkCoveredBody context call fuel budget
                              (declaration.fvarId :: kept) next
                        | none => false
                    | none => false
              | _ => false)
  | fuel + 1, budget, owned, .sset _ wordIndex offset _ type next =>
      decide (8 * wordIndex + offset < UInt32.size) &&
        decide (Int.ofNat (8 + 8 * wordIndex + offset) %
          ScalarSetRuntimeLayer.storeAlignment type = 0) &&
        checkCoveredBody context call fuel budget owned next
  | fuel + 1, budget, owned, .uset _ index _ next =>
      decide (index < UInt32.size) && checkCoveredBody context call fuel budget owned next
  | fuel + 1, budget, owned, .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
      (match context.localType discriminant with
        | some type =>
            match SemanticBridge.caseAlternativesUseSwitch alternatives with
            | true =>
                match Direct.ofImpureType? type with
                | some .uint8 => true
                | _ => false
            | false => isConstType ``UInt8 type
        | none => false) &&
        alternatives.all fun alternative =>
          (match Direct.emitJoinPoints context alternative.getCode with
            | .ok [] => true
            | _ => false) &&
            checkCoveredBody context call fuel budget owned alternative.getCode
  | _, _, _, _ => false

/-- A body that passes `checkCoveredBody` in its direct context on `owned` within the headroom
`budget`, with a call check `call` that is `CoveredCallsChecked` at the generated function `caller`
and the signatures `signatures`, whose returns have the result representation, is
`CoveredRunReady` on `owned` from `finalHeadroom + budget` to `finalHeadroom`, for every final
headroom `finalHeadroom`, at every runtime interface with the reference-count layer, decrement and
boxing steps of the primitives, the increment and decrement header certificates, and the
projection identifiers, certificate and composites of the generated main and the box header
certificate (`lets`, the facts of the projection, unbox and boxed-scalar arms), and the function
declaration of the direct context, the literal steps and the literal header certificate
(`literals`, the facts of the literal and boxed-scalar arms), and the constructor layer with the
header certificate of `lean_ctor_set`, the scalar-store layer, the scalar setters of the runtime
header and the little-endian byte order of the primitives (`constructors`, the facts of the
constructor, scalar-store and machine-word-store arms). An `inc` spends its count and a call the
cost of its signature out of the budget; the alternatives of a `cases` share it. -/
theorem checkCoveredBody_sound (includes : RefCountRuntimeLayer.Includes runtime)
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
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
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
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked directContext caller signatures call) (finalHeadroom : Nat) :
    ∀ {fuel budget : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredBody directContext call fuel budget owned code = true →
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned code
  | 0, _, _, _, _, checked => by simp [checkCoveredBody] at checked
  | _ + 1, _, owned, .return fvarId, ready, checked => by
      cases ready with
      | «return» returnReady =>
        exact .return fvarId returnReady (Nat.le_add_right _ _) (List.elem_iff.mp checked)
  | fuel + 1, budget, owned, .inc objectId count check persistent next, ready, checked => by
      cases ready with
      | increment nextReady =>
        cases persistent with
        | true =>
          exact .persistentInc
            (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
              lets literals constructors calls finalHeadroom nextReady
              (by simpa [checkCoveredBody] using checked))
        | false =>
          simp only [checkCoveredBody, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at checked
          obtain ⟨⟨small, within⟩, rest⟩ := checked
          have covered :=
            checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
              decrementHeader lets literals constructors calls finalHeadroom nextReady rest
          have spent : finalHeadroom + budget = finalHeadroom + (budget - count) + count := by
            omega
          rw [spent]
          exact .inc includes incrementHeader small covered
  | fuel + 1, budget, owned, .dec objectId count check persistent objects next, ready, checked => by
      cases ready with
      | decrement nextReady =>
        cases persistent with
        | true =>
          exact .persistentDec decrementRefinement
            (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
              lets literals constructors calls finalHeadroom nextReady
              (by simpa [checkCoveredBody] using checked))
        | false =>
          simp only [checkCoveredBody, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            beq_iff_eq] at checked
          obtain ⟨⟨one, known⟩, rest⟩ := checked
          subst one
          split at rest
          · rename_i kept found
            have covered :=
              checkCoveredBody_sound (frame := frame) includes decrementRefinement
                incrementHeader decrementHeader lets literals constructors calls finalHeadroom
                nextReady rest
            cases objects with
            | none =>
              exact .decCall includes decrementRefinement decrementHeader
                (CertiLean.Runtime.consumeOwned_perm found) covered
            | some objectCount =>
              exact .decKnownCall includes decrementRefinement decrementHeader
                (of_decide_eq_true known) (CertiLean.Runtime.consumeOwned_perm found) covered
          · cases rest
  | fuel + 1, budget, owned, .let declaration next, ready, checked => by
      simp only [checkCoveredBody, Bool.and_eq_true] at checked
      obtain ⟨notOwned, rest⟩ := checked
      have fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name := by
        intro other member same
        have same : other = declaration.fvarId := congrArg FVarId.mk same
        subst same
        simp at notOwned
        exact notOwned member
      obtain ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩ := lets
      split at rest
      · rename_i index objectId valueShape
        rw [Bool.and_eq_true] at rest
        exact .projection projectionIds_eq certificate composites_eq valueShape rest.1 fresh
          (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
            ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩ literals
            constructors calls
            finalHeadroom ready.letDecl_next rest.2)
      · rename_i valueId valueShape
        simp only [Bool.and_eq_true] at rest
        obtain ⟨⟨declarationType, localScalar⟩, nextChecked⟩ := rest
        simp only [Bool.or_eq_true] at declarationType
        have nextReady := checkCoveredBody_sound (frame := frame) includes decrementRefinement
          incrementHeader decrementHeader
          ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩
          literals constructors calls finalHeadroom ready.letDecl_next nextChecked
        rcases declarationType with (uint32 | uint8) | uint16
        · exact .unbox projectionIds_eq certificate boxing valueShape (eq_of_isConstType uint32)
            fresh (scalarLocal_sound localScalar) nextReady
        · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
            (by rw [eq_of_isConstType uint8]; exact .uint8) fresh (scalarLocal_sound localScalar)
            nextReady
        · exact .unboxNarrow projectionIds_eq certificate boxing valueShape
            (by rw [eq_of_isConstType uint16]; exact .uint16) fresh (scalarLocal_sound localScalar)
            nextReady
      · rename_i literal valueShape
        simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
        obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩ :=
          literals
        exact .natural directContext_eq literalHeader literalRefinement valueShape rest.1.1
          rest.1.2 fresh
          (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
            ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩
            ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩
            constructors calls finalHeadroom ready.letDecl_next rest.2)
      · rename_i literal _ valueShape
        simp only [Bool.and_eq_true] at rest
        obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, header⟩ := literals
        exact .scalarLiteral directContext_eq literalRefinement valueShape
          (isScalarLiteral_sound rest.1.1) fresh (scalarLocal_sound rest.1.2)
          (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
            ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩
            ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, header⟩ constructors
            calls finalHeadroom ready.letDecl_next rest.2)
      · rcases Bool.or_eq_true_iff.mp rest with boxed | rest
        · rw [Bool.and_eq_true] at boxed
          obtain ⟨⟨⟨index, valueShape, fit⟩, objectType⟩, nextChecked⟩ :=
            And.intro (boxedScalarLet_sound boxed.1) boxed.2
          obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, literalHeader⟩ :=
            literals
          obtain ⟨header⟩ := boxHeader
          exact .boxedScalar directContext_eq header literalRefinement valueShape fit objectType
            fresh
            (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
              ⟨projectionIds_eq, certificate, composites_eq, boxing, ⟨header⟩⟩
              ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, literalHeader⟩
              constructors calls finalHeadroom ready.letDecl_next nextChecked)
        rcases Bool.or_eq_true_iff.mp rest with rest | rest
        rotate_left
        · split at rest
          · rename_i info arguments valueShape
            rw [Bool.and_eq_true] at rest
            obtain ⟨reference, rest⟩ := rest
            split at rest
            · rename_i ids found
              split at rest
              · rename_i kept consumed
                obtain ⟨arguments_eq, objectTypes⟩ := objectArguments_sound found
                have reorder := CertiLean.Runtime.consumeOwned_perm consumed
                obtain ⟨setterHeader⟩ := constructors.2.1
                obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
                exact .reference constructors.1 directContext_eq setterHeader valueShape
                  arguments_eq (by simp at reference ⊢; omega) objectTypes reorder
                  (fun other member =>
                    fresh other (reorder.symm.subset (List.mem_append_right _ member)))
                  (checkCoveredBody_sound includes decrementRefinement incrementHeader
                    decrementHeader
                    ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩ literals
                    constructors calls finalHeadroom ready.letDecl_next rest)
              · cases rest
            · cases rest
          · cases rest
        split at rest
        · rename_i flags ids cost found
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at rest
          obtain ⟨⟨within, allOwned⟩, rest⟩ := rest
          split at rest
          · rename_i kept consumed
            obtain ⟨callLet, signature, notTail, signature_eq, arguments_eq, parameterTypes,
              resultTyped, flags_eq, cost_eq, resultBoxed⟩ := calls found
            subst cost_eq
            have reorder := CertiLean.Runtime.consumeOwned_perm consumed
            have covered :=
              checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
                decrementHeader ⟨projectionIds_eq, certificate, composites_eq, boxing, boxHeader⟩
                literals constructors calls finalHeadroom ready.letDecl_next rest
            have spent : finalHeadroom + budget =
                finalHeadroom + (budget - signature.cost) + signature.cost := by
              omega
            rw [spent]
            exact .call callLet notTail signature_eq arguments_eq parameterTypes resultTyped
              (congrArg (fun flags => CertiLean.Runtime.ownedArguments flags ids) flags_eq)
              (fun id member => List.elem_iff.mp (allOwned id member)) reorder
              (fun other member =>
                fresh other (reorder.symm.subset (List.mem_append_right _ member)))
              resultBoxed covered
          · cases rest
        · cases rest
  | _ + 1, _, _, .jp _ _, _, checked => by simp [checkCoveredBody] at checked
  | _ + 1, _, _, .jmp _ _, _, checked => by simp [checkCoveredBody] at checked
  | fuel + 1, budget, owned, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), ready,
      checked => by
      simp only [checkCoveredBody, Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨discriminantChecked, armsChecked⟩ := checked
      have armsReady : ∀ alternative ∈ alternatives,
          CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned
            alternative.getCode := by
        intro alternative member
        cases ready with
        | cases alternativesReady =>
          have codeReady :
              ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
            cases alternativesReady alternative member with
            | constructor hcode => exact hcode
            | default hcode => exact hcode
          exact checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls finalHeadroom codeReady
            (armsChecked alternative member).2
      have joinPoints : ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [] := by
        intro alternative member
        have empty := (armsChecked alternative member).1
        split at empty
        · assumption
        · cases empty
      split at discriminantChecked
      · rename_i type lookup
        split at discriminantChecked
        · rename_i route
          split at discriminantChecked
          · rename_i uint8
            exact .scalarSwitch route lookup uint8 joinPoints armsReady
          · cases discriminantChecked
        · rename_i route
          have uint8 := eq_of_isConstType discriminantChecked
          subst uint8
          exact .scalarIf lookup route joinPoints armsReady
      · cases discriminantChecked
  | _ + 1, _, _, .unreach _, _, checked => by simp [checkCoveredBody] at checked
  | _ + 1, _, _, .oset _ _ _ _, _, checked => by simp [checkCoveredBody] at checked
  | fuel + 1, budget, owned, .uset objectId index valueId next, ready, checked => by
      cases ready with
      | usizeSet nextReady =>
        simp only [checkCoveredBody, Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨indexFit, rest⟩ := checked
        obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
        obtain ⟨setters⟩ := constructors.2.2.2.1
        exact .usizeSet constructors.2.2.1 directContext_eq setters indexFit
          (checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom nextReady rest)
  | fuel + 1, budget, owned, .sset objectId wordIndex offset valueId type next, ready, checked => by
      cases ready with
      | scalarSet nextReady =>
        simp only [checkCoveredBody, Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨offsetFit, aligned⟩, rest⟩ := checked
        obtain ⟨functionDeclaration, directContext_eq⟩ := literals.1
        obtain ⟨setters⟩ := constructors.2.2.2.1
        exact .scalarSet constructors.2.2.1 directContext_eq setters constructors.2.2.2.2 offsetFit
          aligned
          (checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom nextReady rest)
  | _ + 1, _, _, .setTag _ _ _, _, checked => by simp [checkCoveredBody] at checked
  | _ + 1, _, _, .del _ _, _, checked => by simp [checkCoveredBody] at checked

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
