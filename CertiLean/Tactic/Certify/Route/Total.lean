/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Claim.ImmediateCall
public import CertiLean.EndToEnd.Closing.RetainedRoute
public import CertiLean.EndToEnd.Closing.Static.Tie
public import CertiLean.EndToEnd.Runtime.EveryRuntime
public import CertiLean.Tactic.Certify.Instruction.Rows
public import CertiLean.Tactic.Certify.Route.Claim

/-!
# Total correctness from a claim of the counted route

The claim of the counted route is about terminating source runs. When the readback equation of the
source gives such a run for every argument, and the runs of the C function call no external function, the
C call terminates at every runtime, although the claim is at the runtime of certify only.

* `EndToEnd.exec_of_declDenote`: the source run that a readback equation gives.
* `EndToEnd.RouteModuleCallRefinesOver.runFromEmpty`: the C run of the claim for arguments that need no
  object, in any memory.
* `EndToEnd.RouteModuleCallRefinesOver.totalCorrect`: total correctness at every runtime.
* `EndToEnd.Closing.Input.callsInternally_of_names`: C functions that call only each other and the
  conversions of small words to `Nat` (`wordToNatFunctions`) call no external function.
* `EndToEnd.immediatesCheck`: whether arguments that need no object have the types of the parameters.
  They are scalars, numbers below `2 ^ 63` and the `lean_box(0)` of an erased parameter.
* `EndToEnd.Closing.Input.totalCorrect_scalar`, `totalCorrect_nat`, `totalCorrect_number` and
  `totalCorrect_single`: the same for such arguments and a scalar, a `Nat` below `2 ^ 63`, a value that
  such a number determines or the one value of a type as result. Beside the claim and the readback
  equation they have only checks that the kernel evaluates (`Tactic.Certify.countedTotalTheorem?`).
* `EndToEnd.headerRouteBaseAt_includedOn_retained`: a base runtime of the claims has no other calls of `lean_inc` and
  `lean_inc_ref` than the generated runtime. So a function that returns an argument, or a field of one, is
  totally correct there (`Closing.Input.retainedUnary`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CompCert.V318 Concrete Concrete.Runtime Concrete.Laws EmitC CertiLean.Source Source.Claim
open Tactic.Certify.InstructionRows

/-- The run of a body of the module `P` that its readback equation gives: when the denotation of
`declaration` under the closed summaries of `P` answers the call on `arguments` from the empty
state with `result`, the body terminates with `result` from the bound arguments. -/
theorem exec_of_declDenote {P : List (Decl .impure)} {declaration : Decl .impure}
    {code : Code .impure} (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {arguments : List CertiLean.Runtime.Value} {n : Nat} {result : CertiLean.Runtime.Value}
    {finalState : CertiLean.Runtime.State}
    (answered :
      Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave declaration arguments
          CertiLean.Runtime.State.empty = some (finalState, result)) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter .empty) = some entryState ∧
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) ∧
      Source.Model.leave .empty bodyState = finalState := by
  erw [Readback.declDenote_code
    (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (enter := Source.Model.enter) (leave := Source.Model.leave) _ declaration value] at answered
  obtain ⟨entryState, bound, hrun⟩ := Option.bind_eq_some_iff.1 answered
  obtain ⟨⟨r, bodyState⟩, hdenote, hpair⟩ := Option.map_eq_some_iff.1 hrun
  cases hpair
  refine ⟨entryState, bodyState, (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.Model.prims.closeCalls P).call _ _ _).trans bound, ?_, rfl⟩
  exact Readback.denote_sound
    (σ := Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
    (c := (Source.Model.prims.closeCalls P).call)
    (fun _ _ _ _ h =>
      Source.Model.literal?_iff.1 (by erw [Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => closeCallsSummaries_sound joinsScoped n h)
    (Guard.scopedOk_sound [] code (joinsScoped declaration mem code value))
    (Readback.JoinsRealize.nil _ _ _) hdenote

/-- **The run of a claim of the counted route on arguments that need no object**, in any memory. The
source premise is the readback equation of `declaration` in its module `P`: the call on `arguments`
from the empty state gives `result`. Every world relates the arguments to the Clight arguments `clight`
(`related`), as it does for scalars and tagged numbers. The runs of the C function call no external
function. Then the C call returns a value that represents `result`, over every `runtime`. -/
theorem RouteModuleCallRefinesOver.runFromEmpty {need : RouteConfig}
    {base : MpzGhost → Concrete.Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : RouteModuleCallRefinesOver need base program ids P function declaration code)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    (internal : CallsInternally program function) (runtime : Concrete.Runtime.Interface)
    {arguments : List SourceValue} {clight : List Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (related : ∀ allocation : BlockAllocation, allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList arguments) clight)
    {memory : Memory.State}
    (casted : ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) clight)
    {n : Nat} {finalState : CertiLean.Runtime.State} {result : SourceValue}
    (answered :
      Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave declaration arguments
          CertiLean.Runtime.State.empty = some (finalState, result)) :
    ∃ allocation target traces final,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) clight .stop memory) traces (.returning target .stop final) ∧
      AllocationStateRelation ids (fun _ => False) allocation finalState final ∧
      allocation.ValueRelation result target := by
  obtain ⟨entry, bodyState, bound, execution, rfl⟩ :=
    exec_of_declDenote mem value joinsScoped answered
  obtain ⟨target, final, extended, traces, steps, _, _, relation, _, represented, _⟩ :=
    refines (fun _ => .undefined) (BlockAllocation.entry memory.nextBlock) (fun _ => none)
      _ .empty entry _ bodyState typed bound execution
      (fun _ => False) (BlockAllocation.entry memory.nextBlock) memory clight
      function (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
      (AllocationStateRelation.ofEmptyHeap rfl rfl) ⟨nofun, RouteTie.of_objects nofun⟩
      (fun _ h => h.elim) (related _) casted.transfer
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  exact ⟨extended, target, _, final, internal.steps runtime returned, relation, represented⟩

section Total

variable {A B : Type} {need : RouteConfig} {base : MpzGhost → Concrete.Runtime.Interface}
  {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
  (refines : RouteModuleCallRefinesOver need base program ids P function declaration code)
  (mem : declaration ∈ P) (value : declaration.value = .code code)
  (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
  (internal : CallsInternally program function)

include refines mem value joinsScoped internal

/-- **Total correctness at every runtime from one claim of the counted route**, for a function whose
runs call no external function and arguments that need no object. The premises are the claim, the
readback equation of the declaration in its module, the internal runs and the casts of the arguments.
Then at every runtime every execution of the C call ends, and every outcome represents `f a`. The claim
is at the runtime of certify only, since a run without external calls is one of every runtime. -/
theorem RouteModuleCallRefinesOver.totalCorrect
    {source : A → List SourceValue} {clight : A → List Value}
    (related : ∀ a (allocation : BlockAllocation), allocation.ArgumentsRelation
      (nonvoidEntries declaration.params.toList (source a)) (clight a))
    {res : B → SourceValue} {Rep : B → Value → Prop}
    {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    (represents : ∀ b (allocation : BlockAllocation) v, allocation.ValueRelation (res b) v → Rep b v)
    {f : A → B} (typed : ∀ a, ParametersTyped declaration.params.toList (source a))
    (runtime : Concrete.Runtime.Interface)
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) (clight a))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave declaration (source a)
          CertiLean.Runtime.State.empty).map Prod.snd = some (res (f a))) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime clight)
      (clightValueOutputs program runtime Rep distinguishes) f := by
  refine totalCorrect_of_silentStopRuns fun a memory => ?_
  obtain ⟨n, answered⟩ := readback a
  obtain ⟨⟨finalState, result⟩, answered, same⟩ := Option.map_eq_some_iff.1 answered
  obtain rfl : result = res (f a) := same
  obtain ⟨allocation, target, traces, final, steps, _, represented⟩ :=
    refines.runFromEmpty mem value joinsScoped internal runtime.silent (typed a) (related a)
      (casted a memory).transfer answered
  exact ⟨target, traces, final, steps, represents _ allocation target represented⟩

end Total

/-! ## C functions whose runs call no external function -/

/-- The functions of `lean.h` that take a word of at most 32 bits to a `Nat`, each with its C name and
the size of the word. Each calls `lean_usize_to_nat`, which calls the external function
`lean_big_usize_to_nat` only for a word of `2 ^ 63` or more. -/
def wordToNatFunctions : List (String × Clight.IntSize × Clight.Function) :=
  ("lean_unsigned_to_nat", .i32, lp64UnsignedToNatFunction) ::
    [("lean_uint8_to_nat", Clight.IntSize.i8), ("lean_uint16_to_nat", .i16),
      ("lean_uint32_to_nat", .i32)].map fun (name, size) =>
        (name, size, UIntHeaderClight.toNatFunction size LP64ClightContext.sourceIdentifier)

/-- What `program` defines under the names of `entries` are the functions listed there: an equation for
each entry, which the kernel checks by evaluation. -/
def DefinedAs (program : CheckedProgram) :
    List (String × Clight.IntSize × Clight.Function) → Prop
  | [] => True
  | (name, _, function) :: entries =>
    namedFundef program name = (namedFundef program name).map (fun _ => .internal function) ∧
      DefinedAs program entries

/-- A function that `program` defines under a name of `entries` is the one listed there. -/
theorem DefinedAs.eq_internal {program : CheckedProgram} :
    ∀ {entries : List (String × Clight.IntSize × Clight.Function)}, DefinedAs program entries →
      ∀ {entry}, entry ∈ entries → ∀ {fundef}, namedFundef program entry.1 = some fundef →
        fundef = .internal entry.2.2
  | _ :: _, ⟨same, defined⟩, _, member, _, found => by
    rcases List.mem_cons.1 member with rfl | member
    · rw [found] at same
      exact Option.some.inj same
    · exact defined.eq_internal member found

/-- The argument of a call of a function with one unsigned parameter of `size` is a word of this size. -/
theorem word_of_castArguments {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {size : Clight.IntSize} {attributes : Clight.Attr}
    (parameters : function.parameters.map Prod.snd = [.int size .unsigned attributes])
    {arguments : List Value}
    (cast : ClightSemantics.CastArguments (clightModel program runtime) (.internal function)
      arguments) :
    ∃ word, arguments = [.int word] ∧ Word32.cast size .unsigned word = word := by
  obtain ⟨_, _, _, argument, equation, rfl⟩ := cast.single parameters
  have canonical := Scalar.canonical_of_cast (Memory.scalarContext program.composites) equation
  cases argument with
  | int word => exact ⟨word, rfl, canonical⟩
  | _ => exact canonical.elim

/-- **The C functions `names` call no external function**, at any runtime, when they call only each other
and the functions of `wordToNatFunctions`. A call of one of these takes the branch of
`lean_usize_to_nat` for a small word (`Clight1Literal.toNat_internalSteps_of_shape`). -/
theorem Closing.Input.callsInternally_of_names (input : Closing.Input) {names : List String}
    (closed : namesClosedCheck input.program (wordToNatFunctions.map Prod.fst) names = true)
    (defined : DefinedAs input.program wordToNatFunctions) {function : Clight.Function}
    (named : NamedFunctions input.program names function) :
    CallsInternally input.program function := by
  refine .of_callsInto
    (T := fun fundef => ∃ entry ∈ wordToNatFunctions, fundef = .internal entry.2.2)
    (fun runtime => callsInto_of_names input.programCertificate.definitionNamesNodup closed ?_) ?_
    named
  · intro name member fundef found
    obtain ⟨entry, listed, rfl⟩ := List.mem_map.1 member
    exact ⟨entry, listed, defined.eq_internal listed found⟩
  · rintro runtime _ arguments ⟨⟨name, size, function⟩, member, rfl⟩ cast memory
    obtain ⟨header⟩ := input.headerCertificates.2
    suffices ∃ attributes, function.parameters.map Prod.snd = [.int size .unsigned attributes] ∧
        ∀ word, Word32.cast size .unsigned word = word → ∃ value,
          Clight1Literal.ReturnsInternally input.program runtime function [.int word] value memory by
      obtain ⟨_, parameters, returns⟩ := this
      obtain ⟨word, rfl, canonical⟩ := word_of_castArguments parameters cast
      obtain ⟨value, traces, final, run, _⟩ := returns word canonical
      exact ⟨traces, value, final, run⟩
    rcases List.mem_cons.1 member with same | member
    · cases same
      refine ⟨_, rfl, fun word _ => ?_⟩
      rw [lp64UnsignedToNatFunction_eq header]
      exact ⟨_, Clight1Literal.literalUnsignedToNat_internalSteps input.programCertificate
        input.program rfl header runtime word memory⟩
    · obtain ⟨⟨name, size⟩, _, same⟩ := List.mem_map.1 member
      cases same
      exact ⟨_, rfl, fun word canonical => ⟨_, Clight1Literal.uintToNat_internalSteps
        input.programCertificate input.program rfl header runtime
        LP64ClightContext.sourceIdentifier_injective
        (Clight1Literal.sourceIdentifier_usizeToNat header) rfl size canonical memory⟩⟩

/-! ## Arguments that need no object -/

/-- Whether immediate arguments have the types of the parameters of a declaration and of its C function:
a scalar those of its row, and a number those of an object. The argument of an erased parameter, a type
or a proof, is the number `0`. -/
def immediatesCheck :
    List Immediate → List (Param .impure) → List (Clight.Ident × Clight.CType) → Bool
  | [], [], [] => true
  | .scalar value :: arguments, parameter :: parameters, target :: targets =>
    (match ScalarRow.ofImpureType? parameter.type with
      | some row => ScalarRow.ofScalar value == some row && row.isCType target.2
      | none => false) && immediatesCheck arguments parameters targets
  | .tagged _ :: arguments, parameter :: parameters, target :: targets =>
    Direct.isObjectType parameter.type && isObjectCType target.2 &&
      immediatesCheck arguments parameters targets
  | _, _, _ => false

/-- A scalar of a row has the impure type of the row. -/
private theorem impureType_of_ofScalar {value : CertiLean.Runtime.Scalar} {row : ScalarRow}
    (read : ScalarRow.ofScalar value = some row) : value.impureType = row.impureType := by
  cases value <;> cases read <;> rfl

/-- `immediatesCheck` is sound: the source values have the types of the parameters, and the casts to the
C parameter types fix the Clight values. -/
theorem of_immediatesCheck : ∀ {arguments : List Immediate} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)},
    immediatesCheck arguments parameters targets = true →
      ParametersTyped parameters (arguments.map Immediate.source) ∧
        ∀ (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) (memory : Memory.State),
          ArgumentsCasted program runtime memory (targets.map Prod.snd)
            (arguments.map Immediate.clight)
  | [], [], [], _ => ⟨.nil, fun _ _ _ => .nil⟩
  | .scalar value :: _, parameter :: _, target :: _, checked => by
    simp only [immediatesCheck, Bool.and_eq_true] at checked
    obtain ⟨head, tail⟩ := checked
    obtain ⟨typed, casted⟩ := of_immediatesCheck tail
    split at head
    · next row read =>
      simp only [Bool.and_eq_true, beq_iff_eq] at head
      refine ⟨.cons ?_ typed, fun program runtime memory => .cons ?_ (casted program runtime memory)⟩
      · rw [ScalarRow.eq_of_ofImpureType? read, ← impureType_of_ofScalar head.1]
        exact .scalar value
      · rw [ScalarRow.eq_of_isCType head.2]
        exact Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
          (ScalarRow.canonical head.1)
    · cases head
  | .tagged number :: _, parameter :: _, target :: _, checked => by
    simp only [immediatesCheck, Bool.and_eq_true] at checked
    obtain ⟨⟨object, pointer⟩, tail⟩ := checked
    obtain ⟨typed, casted⟩ := of_immediatesCheck tail
    refine ⟨.cons (.tagged number _ (Direct.ofImpureType_of_isObjectType _ object)) typed,
      fun program runtime memory => .cons ?_ (casted program runtime memory)⟩
    have canonical : Scalar.CanonicalFor objectType (.long (taggedWord number)) := trivial
    rw [eq_of_isObjectCType pointer]
    exact Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory) canonical
  | [], [], _ :: _, checked | [], _ :: _, _, checked => by simp [immediatesCheck] at checked
  | .scalar _ :: _, [], _, checked | .scalar _ :: _, _ :: _, [], checked
  | .tagged _ :: _, [], _, checked | .tagged _ :: _, _ :: _, [], checked => by
    simp [immediatesCheck] at checked

/-- The argument of an erased parameter, `lean_box(0)`, fits. -/
theorem fits_erased : (Immediate.tagged 0).Fits := by
  unfold Immediate.Fits; decide

/-- Immediate arguments fit when the first one and the others fit. -/
theorem fits_cons {argument : Immediate} {arguments : List Immediate} (head : argument.Fits)
    (tail : ∀ other ∈ arguments, other.Fits) : ∀ other ∈ argument :: arguments, other.Fits :=
  List.forall_mem_cons.2 ⟨head, tail⟩

/-! ## The forms that certify uses -/

namespace Closing.Input

section Total

variable {A B : Type} {need : RouteConfig} {base : MpzGhost → Concrete.Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {input : Closing.Input} {members : List Closing.Input}
  {names : List String}
  (refines : RouteModuleCallRefinesOver need base input.program ids
    ((input :: members).map declaration) input.function input.declaration input.code)
  (value : input.declaration.value = .code input.code)
  (nonvoid : input.parameters.all (fun parameter => !parameter.type.isVoid) = true)
  (joins : bodiesScopedCheck ((input :: members).map declaration) = true)
  (closed : namesClosedCheck input.program (wordToNatFunctions.map Prod.fst) names = true)
  (defined : DefinedAs input.program wordToNatFunctions)
  (named : NamedFunctions input.program names input.function)
  {arguments : A → List Immediate} (fits : ∀ a, ∀ argument ∈ arguments a, argument.Fits)
  (typed : ∀ a, immediatesCheck (arguments a) input.parameters input.function.parameters = true)

include refines value nonvoid joins closed defined named fits typed

/-- `RouteModuleCallRefinesOver.totalCorrect` for the first of the inputs `input :: members` and arguments
that need no object: scalars, numbers below `2 ^ 63` and the arguments of erased parameters. Every
premise but the claim, the bounds `fits` and the readback equation is a check that the kernel evaluates:
the types of the arguments, no void parameter, lexically scoped join points and C functions `names` that
call only each other and the functions of `wordToNatFunctions`. -/
theorem totalCorrect_immediates {res : B → SourceValue} {Rep : B → Value → Prop}
    {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    (represents : ∀ b (allocation : BlockAllocation) v, allocation.ValueRelation (res b) v → Rep b v)
    {f : A → B}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries ((input :: members).map declaration)
            (closeCallsSummaries ((input :: members).map declaration)) Source.Model.enter
            Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((arguments a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd = some (res (f a)))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (arguments a).map Immediate.clight)
      (clightValueOutputs input.program runtime Rep distinguishes) f :=
  refines.totalCorrect (List.mem_map_of_mem List.mem_cons_self) value
    (joinsScoped_of_bodiesScopedCheck joins)
    (input.callsInternally_of_names closed defined named)
    (fun a allocation => by
      have kept : ∀ parameter ∈ input.declaration.params.toList, parameter.type.isVoid = false :=
        fun parameter found => by simpa using List.all_eq_true.1 nonvoid parameter found
      rw [nonvoidEntries_of_nonvoid kept]
      exact argumentsRelation_immediates allocation (arguments a) (fits a))
    represents (fun a => (of_immediatesCheck (typed a)).1) runtime
    (fun a memory => (of_immediatesCheck (typed a)).2 _ runtime memory) readback

/-- `totalCorrect_immediates` for a scalar result: the conclusion of `totalCorrect_of_refines_denote`. -/
theorem totalCorrect_scalar {res : B → CertiLean.Runtime.Scalar}
    (injective : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries ((input :: members).map declaration)
            (closeCallsSummaries ((input :: members).map declaration)) Source.Model.enter
            Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((arguments a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd = some (.scalar (res (f a))))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (arguments a).map Immediate.clight)
      (clightOutputs input.program runtime (fun b => scalarValue (res b)) injective) f :=
  totalCorrect_immediates refines value nonvoid joins closed defined named fits typed
    (res := fun b => .scalar (res b)) (Rep := fun b v => v = scalarValue (res b))
    (distinguishes := fun b b' _ h h' => injective b b' (h.symm.trans h'))
    (fun b _ _ related => related.representation.target_unique (valueRelation_scalarValue _ (res b)))
    readback runtime

/-- `totalCorrect_immediates` for a `Nat` result below `2 ^ 63`: the conclusion of
`totalCorrect_of_refines_denote_nat`. -/
theorem totalCorrect_nat {f : A → Nat}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries ((input :: members).map declaration)
            (closeCallsSummaries ((input :: members).map declaration)) Source.Model.enter
            Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((arguments a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd = some (.tagged (f a)))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (arguments a).map Immediate.clight)
      (clightValueOutputs input.program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) f :=
  totalCorrect_immediates refines value nonvoid joins closed defined named fits typed (res := .tagged)
    (fun _ _ _ => holds_of_valueRelation_tagged) readback runtime

/-- `totalCorrect_immediates` for a result that a number below `2 ^ 63` determines and stands for in
compiled code, such as a `Fin n` or a `BitVec n`. -/
theorem totalCorrect_number {number : B → Nat}
    (injective : ∀ b b', number b = number b' → b = b') {f : A → B}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries ((input :: members).map declaration)
            (closeCallsSummaries ((input :: members).map declaration)) Source.Model.enter
            Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((arguments a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd = some (.tagged (number (f a))))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (arguments a).map Immediate.clight)
      (clightValueOutputs input.program runtime
        (fun b => MemRep.nat.holds Memory.empty (number b))
        (fun b b' v h h' => injective b b' (MemRep.nat.functional Memory.empty _ _ v h h'))) f :=
  totalCorrect_immediates refines value nonvoid joins closed defined named fits typed
    (res := fun b => .tagged (number b)) (fun _ _ _ => holds_of_valueRelation_tagged) readback runtime

/-- `totalCorrect_immediates` for a result type with one value, which is `lean_box(0)`: the conclusion of
`totalCorrect_of_refines_denote_single`. -/
theorem totalCorrect_single (unique : ∀ b b' : B, b = b') {f : A → B}
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries ((input :: members).map declaration)
            (closeCallsSummaries ((input :: members).map declaration)) Source.Model.enter
            Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((arguments a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd = some (.tagged 0))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (arguments a).map Immediate.clight)
      (clightValueOutputs input.program runtime (fun _ => MemRep.nat.holds Memory.empty 0)
        (fun b b' _ _ _ => unique b b')) f :=
  totalCorrect_immediates refines value nonvoid joins closed defined named fits typed
    (res := fun _ => .tagged 0) (fun _ _ _ => holds_of_valueRelation_tagged) readback runtime

end Total

end Closing.Input

/-- An external function of `ToClight.externalFunction` keeps the name. -/
private theorem name_of_externalFunction {context : ToClight.Context} {name other : String}
    {signature signature' : Clight.Signature}
    (same : ToClight.externalFunction context name signature = .external other signature') :
    name = other := by
  rw [ToClight.externalFunction_eq] at same
  iterate 3 (split at same; · cases same)
  injection same

/-- A contract for another function than `lean_inc` and `lean_inc_ref` has no call of these two. -/
private theorem contracts_not_retained {entries : List Contract.Entry} {ghost : MpzGhost}
    {base : Concrete.Runtime.Interface} {external : Clight.ExternalFunction} {arguments : List Concrete.Value}
    {memory final : Memory.State} {trace : base.Trace} {result : Concrete.Value}
    (apart : (entries.all fun entry =>
      entry.spec.name != "lean_inc" && entry.spec.name != "lean_inc_ref") = true)
    (member : external ∈ Closing.Input.retainedExternals) :
    ¬ ContractLayer.Call entries ghost base external arguments memory trace result final := by
  have named : ∃ signature, external = .external "lean_inc" signature ∨
      external = .external "lean_inc_ref" signature := by
    simp only [Closing.Input.retainedExternals, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [RefCountRuntimeLayer.unaryExternal, ToClight.externalFunction_eq]
  rintro ⟨found, same, -, -⟩
  have other := List.all_eq_true.mp apart _ found
  simp only [Bool.and_eq_true, bne_iff_ne] at other
  obtain ⟨signature, rfl | rfl⟩ := named
  · exact other.1 (name_of_externalFunction same.symm)
  · exact other.2 (name_of_externalFunction same.symm)

/-- The runtime with the contracts `asked` for numbers and no other ones (`headerRouteBaseAt`) is one of the claims.
When none of these contracts is for `lean_inc` or `lean_inc_ref`, its calls of these two are those of the generated
runtime over the empty interface. -/
theorem headerRouteBaseAt_includedOn_retained (asked : List Contract.Entry)
    (apart : (asked.all fun entry =>
      entry.spec.name != "lean_inc" && entry.spec.name != "lean_inc_ref") = true)
    (program : CheckedProgram) (ghost : MpzGhost) :
    (headerRouteBaseAt asked .none program ghost).IncludedOn
      (· ∈ Closing.Input.retainedExternals)
      (GeneratedRuntime Concrete.Runtime.Interface.empty program
        Program.GeneratedMainInlineHeader.identifiers.projection) := by
  refine ⟨(GeneratedRuntime Concrete.Runtime.Interface.empty program _).externalCall, rfl, ?_⟩
  rintro external arguments memory trace result final member (call | call)
  · exact call
  · exact (contracts_not_retained apart member call).elim

end CertiLean.EndToEnd
