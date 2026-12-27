/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Eval
public import CertiLean.Runtime.Header.Inline.Width
public import CertiLean.Simulation.Concrete.Inline

/-!
# Header function bodies on the concrete model

The checker of `Header.Inline.Eval` at the concrete Clight model `clightModel program runtime`
and the Clight1 function entry, where parameters live in memory.

* `parameterValue? parameters arguments`: the variable reader of a function entered on
  `arguments`: the parameter `x` of the scalar type `t` reads the argument at its position.
* `Computes program runtime function arguments v`: the call of the internal function `function`
  on `arguments` returns `v` to the call continuation of every continuation, in a memory that
  preserves every block of the calling memory (the existential form: some run returns `v`).
  `Computes.callReturn`: the call from every caller frame runs back to the caller with `v` in
  the result temporary.
* `computes_of_execStmt?`: the soundness theorem of the checker at the concrete model. A function
  with duplicate-free by-value parameters, entered on canonical arguments of their types
  (`ParametersCasted`), whose body has the outcome `.returned v` for every memory and every
  temporaries (`execStmt?`), `Computes` `v`.
* `UIntWidth.castedValue`: the value of a Lean word of every unsigned width is canonical for its
  `uintN_t` (the arguments `UInt8`, …, `UInt64` of the scalar header functions).
  `castedValue_float64` and `_float32`: the floating-point arguments are canonical for their types.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- Equality of the scalar Clight types `int`, `long` and `float`, attributes included, as a
Boolean; `false` when either type is not one of these. -/
def scalarTypeBEq : Clight.CType → Clight.CType → Bool
  | .int size signedness attr, .int size' signedness' attr' =>
    size == size' && signedness == signedness' && attr == attr'
  | .long signedness attr, .long signedness' attr' => signedness == signedness' && attr == attr'
  | .float size attr, .float size' attr' => size == size' && attr == attr'
  | _, _ => false

/-- `scalarTypeBEq` holds only of equal types. -/
theorem eq_of_scalarTypeBEq : ∀ {t u : Clight.CType}, scalarTypeBEq t u = true → t = u
  | .int .., .int .., h | .long .., .long .., h | .float .., .float .., h => by
    simp only [scalarTypeBEq, Bool.and_eq_true, beq_iff_eq] at h
    simp_all
  | .void, _, h | .pointer .., _, h | .array .., _, h | .function .., _, h | .struct .., _, h
  | .union .., _, h | .int .., .void, h | .int .., .long .., h | .int .., .float .., h
  | .int .., .pointer .., h | .int .., .array .., h | .int .., .function .., h
  | .int .., .struct .., h | .int .., .union .., h | .long .., .void, h | .long .., .int .., h
  | .long .., .float .., h | .long .., .pointer .., h | .long .., .array .., h
  | .long .., .function .., h | .long .., .struct .., h | .long .., .union .., h
  | .float .., .void, h | .float .., .int .., h | .float .., .long .., h
  | .float .., .pointer .., h | .float .., .array .., h | .float .., .function .., h
  | .float .., .struct .., h | .float .., .union .., h => by simp [scalarTypeBEq] at h

/-- The types `scalarTypeBEq` accepts are by-value types. -/
theorem byValueType_of_scalarTypeBEq :
    ∀ {t u : Clight.CType}, scalarTypeBEq t u = true → ClightSemantics.ByValueType u
  | .int .., .int .., _ => .int _ _ _
  | .long .., .long .., _ => .long _ _
  | .float .., .float .., _ => .float _ _
  | .int .., .void, h | .int .., .long .., h | .int .., .float .., h | .int .., .pointer .., h
  | .int .., .array .., h | .int .., .function .., h | .int .., .struct .., h
  | .int .., .union .., h | .long .., .void, h | .long .., .int .., h | .long .., .float .., h
  | .long .., .pointer .., h | .long .., .array .., h | .long .., .function .., h
  | .long .., .struct .., h | .long .., .union .., h | .float .., .void, h
  | .float .., .int .., h | .float .., .long .., h | .float .., .pointer .., h
  | .float .., .array .., h | .float .., .function .., h | .float .., .struct .., h
  | .float .., .union .., h | .void, _, h | .pointer .., _, h | .array .., _, h
  | .function .., _, h | .struct .., _, h | .union .., _, h => by simp [scalarTypeBEq] at h

/-- Parameters whose types `scalarTypeBEq` accepts are of by-value types; the hypothesis is
closed by evaluation for a parameter list of concrete types. -/
theorem byValueType_of_all {parameters : List (Clight.Ident × Clight.CType)}
    (h : parameters.all (fun parameter => scalarTypeBEq parameter.2 parameter.2) = true) :
    ∀ parameter ∈ parameters, ClightSemantics.ByValueType parameter.2 := by
  intro parameter member
  exact byValueType_of_scalarTypeBEq (List.all_eq_true.mp h parameter member)

/-- The variable reader of a function entered on `arguments`: the first parameter named `x`
reads the argument at its position when its type is the scalar type `t` (`scalarTypeBEq`), and
`none` otherwise. -/
def parameterValue? {V : Type} :
    List (Clight.Ident × Clight.CType) → List V → Clight.Ident → Clight.CType → Option V
  | (y, u) :: parameters, v :: values, x, t =>
    if x = y then (if scalarTypeBEq u t then some v else none)
    else parameterValue? parameters values x t
  | _, _, _, _ => none

/-- A value `parameterValue?` reads is the value of that parameter (`ParameterValueMember`), of
a by-value type. -/
theorem member_of_parameterValue? {model : ClightSemantics.Model} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value}
      {x : Clight.Ident} {t : Clight.CType} {v : model.Value},
      parameterValue? parameters values x t = some v →
        ClightSemantics.ParameterValueMember x t v parameters values ∧
          ClightSemantics.ByValueType t
  | (y, u) :: parameters, w :: values, x, t, v, h => by
    simp only [parameterValue?] at h
    split at h
    · next hxy =>
      subst hxy
      split at h
      · next hut =>
        cases h
        cases eq_of_scalarTypeBEq hut
        exact ⟨.head _ _, byValueType_of_scalarTypeBEq hut⟩
      · cases h
    · obtain ⟨member, byValue⟩ := member_of_parameterValue? h
      exact ⟨.tail _ _ _ member, byValue⟩
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [parameterValue?] at h

/-- Every argument is canonical for the type of its parameter (`ClightSemantics.CastedValue`). -/
def ParametersCasted (model : ClightSemantics.Model) :
    List (Clight.Ident × Clight.CType) → List model.Value → Prop
  | parameter :: parameters, value :: values =>
    ClightSemantics.CastedValue model parameter.2 value ∧ ParametersCasted model parameters values
  | _, _ => True

/-- A value `parameterValue?` reads from canonical arguments is canonical for its type. -/
theorem castedValue_of_parameterValue? {model : ClightSemantics.Model} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value}
      {x : Clight.Ident} {t : Clight.CType} {v : model.Value},
      ParametersCasted model parameters values →
      parameterValue? parameters values x t = some v → ClightSemantics.CastedValue model t v
  | (y, u) :: parameters, w :: values, x, t, v, casted, h => by
    simp only [parameterValue?] at h
    split at h
    · split at h
      · next hut =>
        cases h
        cases eq_of_scalarTypeBEq hut
        exact casted.1
      · cases h
    · exact castedValue_of_parameterValue? casted.2 h
  | [], _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [parameterValue?] at h

/-- For every `initialMemory` there is a `finalMemory` that preserves every block of `initialMemory`
such that, for every `continuation`, some finite run of the call of the internal function
`function` on `arguments` from `initialMemory`, in the concrete model `clightModel program runtime`
with the Clight1 entry, returns `v` to `continuation.callContinuation` in `finalMemory`: the
existential form (`Source.Claim.ReturnsCorrectly`), which says nothing about the other runs. -/
def Computes (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (arguments : List (clightModel program runtime).Value)
    (v : (clightModel program runtime).Value) : Prop :=
  ∀ initialMemory : Memory.State, ∃ finalMemory : Memory.State,
    initialMemory.PreservesExistingBlocks finalMemory ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) arguments continuation initialMemory) traces
          (.returning v continuation.callContinuation finalMemory)

/-- **The call site of a header function.** When the call of `function` on `arguments` `Computes`
`v`, its call from every caller frame `.call (some temporary) caller callerLocals callerTemps
continuation` runs back to the caller, which executes `skip` with `v` in the temporary
`temporary`, in a memory that preserves every block of the calling memory. -/
theorem Computes.callReturn {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {v : (clightModel program runtime).Value} (h : Computes program runtime function arguments v)
    (initialMemory : Memory.State) :
    ∃ finalMemory : Memory.State, initialMemory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (temporary : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) arguments
            (.call (some temporary) caller callerLocals callerTemps continuation) initialMemory)
          traces
          (.executing caller .skip continuation callerLocals (callerTemps.set temporary v)
            finalMemory) := by
  obtain ⟨finalMemory, preservation, run⟩ := h initialMemory
  refine ⟨finalMemory, preservation, fun caller temporary callerLocals callerTemps continuation => ?_⟩
  obtain ⟨traces, steps⟩ := run (.call (some temporary) caller callerLocals callerTemps continuation)
  exact ⟨_, steps.trans (.single .returnState)⟩

/-- **The soundness theorem of the header checker at the concrete model.** Let the parameter and
local variable names of `function` be duplicate-free (`namesNodup`), its parameters have by-value
types (`byValue`) and be as many as `arguments` (`length_eq`), and `arguments` be canonical for
the parameter types (`casted`). When the body has the outcome `.returned v` for every memory and
every temporaries (`execStmt?` with the reader `parameterValue?`), the call of `function` on
`arguments` `Computes` `v`. `Computes` asserts that some run returns `v`: it is the
`ReturnsCorrectly` form, and it says nothing about the other runs. -/
theorem computes_of_execStmt? {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {v : (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (body : ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? function.parameters arguments) function.returnType memory function.body
        temps = some (.returned v)) :
    Computes program runtime function arguments v := by
  intro initialMemory
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments initialMemory namesNodup byValue
      length_eq
  have hvar : ∀ temps' x t w, parameterValue? function.parameters arguments x t = some w →
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps' bodyMemory
        (.variable x t) w := by
    intro temps' x t w h
    obtain ⟨member, byValueT⟩ := member_of_parameterValue? h
    obtain ⟨block, lookup, dereference⟩ :=
      entry.parameterDereference (assignmentSeparation program runtime)
        ((functionEntryLocalBlocksInjective program runtime) entry) member
        ((byValueAssignment program runtime).byValueReadback byValueT
          (castedValue_of_parameterValue? casted h))
    exact .lvalue (.local lookup) dereference
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocals program runtime entry
  exact ⟨finalMemory, preservation, fun continuation =>
    steps_of_execStmt? entry hvar (body bodyMemory temps) freeLocals continuation⟩

/-- A value canonical for a type in `Scalar.CanonicalFor` is canonical in the concrete model. -/
theorem castedValue_of_canonical {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {t : Clight.CType} {v : Concrete.Value} (canonical : Scalar.CanonicalFor t v) :
    ClightSemantics.CastedValue (clightModel program runtime) t v := fun _ =>
  Scalar.cast_canonical _ canonical

/-- The value of a Lean word of the unsigned width `w` is canonical for `uintN_t`. -/
theorem UIntWidth.castedValue {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (w : UIntWidth) (a : w.Carrier) :
    ClightSemantics.CastedValue (clightModel program runtime) w.clight.type (w.value a) :=
  castedValue_of_canonical (w.canonical a)

/-- A `double` argument is canonical. -/
theorem castedValue_float64 {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (a : UInt64) :
    ClightSemantics.CastedValue (clightModel program runtime) ScalarClight.float64Type
      (.float a) :=
  castedValue_of_canonical trivial

/-- A `float` argument is canonical. -/
theorem castedValue_float32 {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (a : UInt32) :
    ClightSemantics.CastedValue (clightModel program runtime) ScalarClight.float32Type
      (.single a) :=
  castedValue_of_canonical trivial

end CertiLean.Runtime.Header.Inline

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.Runtime.Header.Inline.ParametersCasted
  CertiLean.Runtime.Header.Inline.ParametersCasted.eq_def
