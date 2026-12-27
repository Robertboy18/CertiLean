/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Object
public import CertiLean.Source.ClaimExternal

/-!
# The existential form at Clight for an `Option UInt32` argument

`certilean` certifies a function of one `Option UInt32` object through the object path
(`EndToEnd.Closing.Object`): `f.certified.refines`, an `ObjectRefines` (compiler IR → C refinement), and
`f.certified.returns`, an `ObjectReturns` for `none` and for every `some n`. The caller places the
argument in its memory (`objectArgument`: `lean_box(0)` for `none`, a fresh `Option.some` block
for `some n`), and the runtime interface is `IsScalarRuntimeLayer.extend base`.

* `returnsCorrectly_of_objectReturns`: `ObjectReturns` for `res (f o)` on every `o` gives the
  existential form `ReturnsCorrectly` against `f`, for every base runtime interface;
* `returnsCorrectly_of_objectRefines_denote`: the same from compiler IR → C refinement and the readback equation that
  the denotation of the body with `literalSummaries` from `objectEntryState parameter o` returns
  the scalar `res (f o)`. `Readback.denote` has no projection or unboxing, so this covers bodies
  that only examine the tag of the object (the fragment `objectTag`).

These are the existential form. Total correctness (`TotalCorrect` over `clightSystem`) holds in
`IsScalarRuntimeLayer.extend base` for every `base` without a transition of `lean_is_scalar`:

* `isScalar_externalsFunctional`: the calls of `lean_is_scalar` in such a runtime interface are
  functional;
* `isScalarExternals_of_check`: a program whose `lean_is_scalar` passes `isScalarCheck` defines it
  as the external function `AdaptedHeader.isScalar`, the `external` premise of
  `externalCallsClosed_of_names` for the externals `["lean_is_scalar"]`;
* `totalCorrect_of_objectReturns`: `ObjectReturns` for `res (f o)` on every `o`, a body whose
  C function is closed under calls into itself and `lean_is_scalar` (`namesClosedCheck`), and
  `isScalarCheck` give total correctness, by `totalCorrect_of_externalCallsClosed`;
* `totalCorrect_of_objectRefines_denote`: the same from compiler IR → C refinement and the readback equation of
  `returnsCorrectly_of_objectRefines_denote`.

Instances of the existential form: `isSome'` (both theorems) and `getOr0` (the first) in
`tests/CertiLeanTest/Readback/Claim.lean`. `certilean` states `f.certified.total` by
`totalCorrect_of_objectReturns` from `f.certified.returns` (`Tactic.Certify.objectTotalTheorem?`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLean.Source.Claim

/-- The inputs of a function of one `Option UInt32` object: `objectArgument m o` places `o` in
the caller's memory `m`, and the call passes its pointer (or `lean_box(0)`). -/
def objectInputs (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    Inputs (Option UInt32) (ClightCall program runtime) :=
  clightSetupInputs program runtime fun o m => ((objectArgument m o).1, [(objectArgument m o).2])

/-- **The existential form at Clight for an `Option UInt32` argument, from `ObjectReturns`.** If
the call of `function` on the C representation of every `o` returns `scalarValue (res (f o))`
(`ObjectReturns`), and `scalarValue ∘ res` is injective, then in `IsScalarRuntimeLayer.extend base`
for every `base` every represented call of `function` has a run that returns
`scalarValue (res (f o))`. -/
theorem returnsCorrectly_of_objectReturns {B : Type} {program : CheckedProgram}
    {function : Clight.Function} {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : Option UInt32 → B}
    (h : ∀ o, ObjectReturns program function o (res (f o)))
    (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program (IsScalarRuntimeLayer.extend base) function)
      (objectInputs program (IsScalarRuntimeLayer.extend base))
      (clightOutputs program (IsScalarRuntimeLayer.extend base) (fun b => scalarValue (res b))
        inj) f :=
  returnsCorrectly_of_clight_setup inj fun o m k => h o base m k

/-- **The existential form at Clight for an `Option UInt32` argument, from compiler IR → C refinement and a readback
equation.** An object refinement whose contract holds for `literalPrimitives` and some
projection-helper identifiers, a body whose join points are lexically scoped (`Guard.scopedOk`),
and the equation that the denotation of the body with `literalSummaries` from
`objectEntryState parameter o` returns the scalar `res (f o)` for every `o`, give the conclusion of
`returnsCorrectly_of_objectReturns`. -/
theorem returnsCorrectly_of_objectRefines_denote {B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameter : Param .impure} {code : Code .impure}
    {contract : CertiLean.Runtime.Primitives → ProjectionHeaderClight.Identifiers → Prop}
    (refines : ObjectRefines program function parameter code contract)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (holds : contract literalPrimitives projectionIds) {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : Option UInt32 → B}
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ o, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (objectEntryState parameter o)).map Prod.fst = some (.scalar (res (f o))))
    (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program (IsScalarRuntimeLayer.extend base) function)
      (objectInputs program (IsScalarRuntimeLayer.extend base))
      (clightOutputs program (IsScalarRuntimeLayer.extend base) (fun b => scalarValue (res b))
        inj) f :=
  returnsCorrectly_of_objectReturns inj (fun o => by
    obtain ⟨⟨r, s'⟩, h, e⟩ := Option.map_eq_some_iff.1 (readback o)
    simp only at e
    subst e
    exact refines.returns holds (exec_literalPrimitives_of_denote hscoped h))
    base

/-! ## Total correctness -/

/-- **`lean_is_scalar` is functional in `IsScalarRuntimeLayer.extend base`.** When `base` has no
transition of `lean_is_scalar`, two calls of it in `clightModel program
(IsScalarRuntimeLayer.extend base)` on the same arguments and memory have the same trace, result
and final memory (`IsScalarRuntimeLayer.call_deterministic`): the `ExternalsFunctional` premise of
total correctness (a runtime-model fact, no compilation claim). -/
theorem isScalar_externalsFunctional {program : CheckedProgram}
    {base : Concrete.Runtime.Interface}
    (excluded : ∀ {arguments : List Concrete.Value} {memory : Memory.State} {trace : base.Trace}
      {result : Concrete.Value} {finalMemory : Memory.State},
      ¬ base.externalCall AdaptedHeader.isScalar arguments memory trace result finalMemory) :
    ClightSemantics.ExternalsFunctional (clightModel program (IsScalarRuntimeLayer.extend base))
      (· = AdaptedHeader.isScalar) := by
  intro external arguments memory trace trace' result result' finalMemory finalMemory' hexternal
    h h'
  subst hexternal
  rcases h with h | h
  · exact absurd h excluded
  rcases h' with h' | h'
  · exact absurd h' excluded
  exact IsScalarRuntimeLayer.call_deterministic (base := base) h h'

/-- Whether `program` defines `lean_is_scalar` as an external function named `lean_is_scalar`
with the signature `uint8_t (lean_object *)` and the default calling convention, the external
function `AdaptedHeader.isScalar`. -/
def isScalarCheck (program : CheckedProgram) : Bool :=
  match namedFundef program "lean_is_scalar" with
  | some (.external (.external name ⟨[.pointer], .int8Unsigned, convention⟩) _ _ _) =>
    name == "lean_is_scalar" && convention == Clight.defaultCallingConvention
  | _ => false

/-- **The external `lean_is_scalar`.** If `program` passes `isScalarCheck`, the name
`lean_is_scalar` defines the external function `AdaptedHeader.isScalar`: the `external` premise of
`externalCallsClosed_of_names` for the externals `["lean_is_scalar"]` (no compilation claim). -/
theorem isScalarExternals_of_check {program : CheckedProgram}
    (check : isScalarCheck program = true) :
    ∀ name ∈ ["lean_is_scalar"], ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef →
        ∃ function argumentTypes resultType convention,
          fundef = .external function argumentTypes resultType convention ∧
            function = AdaptedHeader.isScalar := by
  intro name member fundef hfundef
  obtain rfl := List.eq_of_mem_singleton member
  unfold isScalarCheck at check
  rw [hfundef] at check
  split at check
  · rename_i name' convention _ _ _ heq
    cases heq
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨rfl, rfl⟩ := check
    exact ⟨_, _, _, _, rfl, rfl⟩
  · cases check

/-- **Lean source → C correctness for an `Option UInt32` argument, from `ObjectReturns`.** If the call of
`function` on the C representation of every `o` returns `scalarValue (res (f o))`
(`ObjectReturns`), `scalarValue ∘ res` is injective, the program's definition names are
distinct, the C functions named by `names` are closed under calls into themselves and
`lean_is_scalar` (`namesClosedCheck`), `lean_is_scalar` is the external function
`AdaptedHeader.isScalar` (`isScalarCheck`) and `function` is named by `names`, then in
`IsScalarRuntimeLayer.extend base` for every `base` without a transition of `lean_is_scalar`
every execution of `clightSystem` from a call on the C representation of `o` (`objectInputs`)
with a call continuation, from every memory, ends, and every value at which it ends is
`scalarValue (res (f o))`: `totalCorrect_of_externalCallsClosed` with
`isScalar_externalsFunctional`. -/
theorem totalCorrect_of_objectReturns {B : Type} {program : CheckedProgram}
    {function : Clight.Function} {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : Option UInt32 → B}
    (h : ∀ o, ObjectReturns program function o (res (f o))) {names : List String}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closed : namesClosedCheck program ["lean_is_scalar"] names = true)
    (isScalar : isScalarCheck program = true) (named : NamedFunctions program names function)
    (base : Concrete.Runtime.Interface)
    (excluded : ∀ {arguments : List Concrete.Value} {memory : Memory.State} {trace : base.Trace}
      {result : Concrete.Value} {finalMemory : Memory.State},
      ¬ base.externalCall AdaptedHeader.isScalar arguments memory trace result finalMemory) :
    TotalCorrect (clightSystem program (IsScalarRuntimeLayer.extend base) function)
      ((objectInputs program (IsScalarRuntimeLayer.extend base)).atCalls fun _ _ h => h)
      (clightOutputs program (IsScalarRuntimeLayer.extend base) (fun b => scalarValue (res b))
        inj) f :=
  totalCorrect_of_externalCallsClosed
    (externalCallsClosed_of_names namesNodup closed (isScalarExternals_of_check isScalar))
    (isScalar_externalsFunctional excluded) named (fun _ _ h => h)
    (returnsCorrectly_of_objectReturns inj h base)

/-- **Lean source → C correctness for an `Option UInt32` argument, from compiler IR → C refinement and a readback equation.**
The premises of `returnsCorrectly_of_objectRefines_denote` and the closure premises of
`totalCorrect_of_objectReturns` give its conclusion: in `IsScalarRuntimeLayer.extend base` for
every `base` without a transition of `lean_is_scalar`, every execution of `clightSystem` from a
call on the C representation of `o` with a call continuation ends with
`scalarValue (res (f o))`. -/
theorem totalCorrect_of_objectRefines_denote {B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameter : Param .impure} {code : Code .impure}
    {contract : CertiLean.Runtime.Primitives → ProjectionHeaderClight.Identifiers → Prop}
    (refines : ObjectRefines program function parameter code contract)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (holds : contract literalPrimitives projectionIds) {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : Option UInt32 → B}
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ o, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (objectEntryState parameter o)).map Prod.fst = some (.scalar (res (f o))))
    {names : List String} (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closed : namesClosedCheck program ["lean_is_scalar"] names = true)
    (isScalar : isScalarCheck program = true) (named : NamedFunctions program names function)
    (base : Concrete.Runtime.Interface)
    (excluded : ∀ {arguments : List Concrete.Value} {memory : Memory.State} {trace : base.Trace}
      {result : Concrete.Value} {finalMemory : Memory.State},
      ¬ base.externalCall AdaptedHeader.isScalar arguments memory trace result finalMemory) :
    TotalCorrect (clightSystem program (IsScalarRuntimeLayer.extend base) function)
      ((objectInputs program (IsScalarRuntimeLayer.extend base)).atCalls fun _ _ h => h)
      (clightOutputs program (IsScalarRuntimeLayer.extend base) (fun b => scalarValue (res b))
        inj) f :=
  totalCorrect_of_externalCallsClosed
    (externalCallsClosed_of_names namesNodup closed (isScalarExternals_of_check isScalar))
    (isScalar_externalsFunctional excluded) named (fun _ _ h => h)
    (returnsCorrectly_of_objectRefines_denote refines holds inj hscoped readback base)

end CertiLean.Source.Claim
