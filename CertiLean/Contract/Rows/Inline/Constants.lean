/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Source.Claim.NumberCall

import all Init.Meta.Defs

/-!
# The claims of the functions that return a constant

`lean.h` defines some externs as a constant of the build: the version of Lean (`lean/version.h`)
and the stage of the compiler (`lean/config.h`). `Constant` lists them with the values of Lean
4.37.0, and `refines` proves that each C function returns its value. The Lean functions are opaque,
so the source step takes the value from the table: the claim says what the C function returns and
nothing about a Lean definition.

`Runtime.hold` keeps its argument alive and returns the unit value. Its C function has the same
form, and `hold_refines` is its claim.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open ObjectBody (straight object t1)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `static inline lean_obj_res f(lean_object * parameter) { return lean_box(n); }`. -/
def boxedConstant (parameter : String) (n : Nat) : Clight.Function :=
  straight object [(cName parameter, object)]
    [⟨t1, box.1, ObjectBody.box, [.constInt (UInt32.ofNat n) ScalarClight.signedIntType]⟩]
    (.tempVariable t1 object)

/-- `static inline uint8_t f(lean_obj_arg _unit) { return n; }`. -/
def wordConstant (n : Nat) : Clight.Function :=
  straight ScalarClight.uint8Type [(cName "_unit", object)] []
    (.constInt (UInt32.ofNat n) ScalarClight.signedIntType)

section Reads

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- A function that boxes a constant returns the scalar object of it. -/
theorem boxedConstant_reads {parameter : String} {n : Nat}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (boxes : box ∈ program.input.definitions) (absent : box.1 ∉ [cName parameter])
    (word : (UInt64.ofNat n).toNat = n)
    (converts : ∀ m, (clightModel program runtime).cast (.int (UInt32.ofNat n))
      ScalarClight.signedIntType ObjectBody.size m = some (.long (UInt64.ofNat n))) {x : Value}
    (casts : ∀ m, (clightModel program runtime).cast x object object m = some x) :
    Reads program runtime memory (boxedConstant parameter n) [x] (.long (taggedWord n)) := by
  have boxed := ObjectBody.box_reads (program := program) (runtime := runtime) (memory := memory)
    (UInt64.ofNat n)
  rw [word] at boxed
  exact .of_body (show [cName parameter].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨casts, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨nodup, boxes, absent⟩ (.cons (.int _ _) converts .nil) boxed <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- A function that returns a constant as a `uint8_t`. -/
theorem wordConstant_reads {n : Nat}
    (converts : ∀ m, (clightModel program runtime).cast (.int (UInt32.ofNat n))
      ScalarClight.signedIntType ScalarClight.uint8Type m = some (.int (UInt8.ofNat n).toUInt32))
    {x : Value} (casts : ∀ m, (clightModel program runtime).cast x object object m = some x) :
    Reads program runtime memory (wordConstant n) [x] (.int (UInt8.ofNat n).toUInt32) :=
  .of_body (show [cName "_unit"].Nodup from by decide +kernel) rfl rfl ⟨casts, trivial⟩ fun _ =>
    .sequence <| .next <| .return (.int _ _) converts

end Reads

/-! ## The constants of the build -/

namespace Constant

/-- The calls of the function of a constant: the argument is the unit value, and the state is
kept. -/
def Calls (constant : Constant) : Step := (Source.Model.NumberOp.constant constant).Step

/-- The C code. -/
def code (constant : Constant) : Code where
  symbol := constant.symbol
  function := if constant.isBool then wordConstant constant.number
    else boxedConstant "_unit" constant.number
  callees := [box]
  dropped := [false]

/-- **The functions of `lean.h` that return a constant of the build return its value.** -/
@[inline_family all source]
theorem refines (constant : Constant) :
    Refines (.given constant.source constant.Calls) Untied constant.code :=
  refines_of_reads untied_keeps (fun ⟨_, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - - _ state _ _ ⟨rfl, rfl, rfl⟩ reserved allocation
        memory values relation - related
      cases related with
      | cons head rest =>
        cases rest
        obtain ⟨representation, _⟩ := head
        cases representation
        have nodup := within.nodup
        have boxes := within.callee (.head _)
        cases constant
        all_goals first
          | exact ⟨_, boxedConstant_reads nodup boxes (by decide +kernel) (by decide)
              (fun _ => rfl) fun _ => rfl, .tagged _ (by decide), trivial⟩
          | exact ⟨_, wordConstant_reads (fun _ => rfl) fun _ => rfl, .uint8 _, trivial⟩)
    (by simp [code])
    (Sample.covers (by cases constant <;> decide +kernel) (by cases constant <;> decide +kernel)
      Sample.untied ⟨[.tagged 0], _, _, ⟨rfl, rfl, rfl⟩, by cases constant <;> passes⟩)

end Constant

/-! ## `Runtime.hold` -/

/-- The calls of `Runtime.hold`: the type, the object to keep alive and the world. -/
def HoldCalls : Step := fun arguments state finalState result =>
  ∃ type a world, arguments = [type, a, world] ∧ a.IsObject ∧ finalState = state ∧
    result = .tagged 0

/-- These calls are calls of `Runtime.hold`. -/
theorem HoldCalls.within : HoldCalls.Within (.calls @Runtime.hold.{1}) := by
  rintro _ _ _ _ - ⟨type, a, world, rfl, -, -, rfl⟩
  exact ⟨type, _, rfl, a, _, _, rfl, rfl, Classical.ofNonempty, world, rfl, rfl⟩

/-- `lean_runtime_hold`. -/
def holdCode : Code where
  symbol := "lean_runtime_hold"
  function := boxedConstant "a" 0
  callees := [box]
  dropped := [true, false, true]

/-- **`lean_runtime_hold` implements `Runtime.hold`**: it returns the unit value. -/
@[inline_row Runtime.hold]
theorem hold_refines : Refines (.of _ HoldCalls HoldCalls.within) Untied holdCode :=
  refines_of_reads untied_keeps (fun ⟨_, _, _, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - - _ state _ _ ⟨_, a, _, rfl, object, rfl, rfl⟩
        reserved allocation memory values relation - related
      cases related with
      | cons head rest =>
        cases rest
        refine ⟨_, boxedConstant_reads within.nodup (within.callee (.head _)) (by decide +kernel)
          (by decide) (fun _ => rfl) ?_, .tagged _ (by decide), trivial⟩
        obtain ⟨representation, _⟩ := head
        cases representation <;> first | exact fun _ => rfl | cases object)
    (by simp [holdCode])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.untied
      ⟨[.tagged 0, .tagged 0, .tagged 0], _, _, ⟨_, _, _, rfl, trivial, rfl, rfl⟩, by passes⟩)

end CertiLean.Tactic.Header.Inline
