/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Cop
import CompCert4Lean.Cfrontend.Cop
import CertiLean.Translate

/-!
# The classifiers of `Cop` commute with the translation of types

For all types (so for all programs): CompCert4Lean's `remove_attributes`, `typeconv`,
`binarith_type` and its eleven classifiers of `Cop` (`classify_cast`, `classify_bool`,
`classify_neg`, `classify_notint`, `classify_binarith`, `classify_add`, `classify_sub`,
`classify_shift`, `classify_cmp`, `classify_fun`, `classify_switch`), applied to translated types,
give the translation of what our function of `Concrete` gives (`removeAttributes`, ...,
`classifySwitch`). The case types match constructor for constructor; `castCase`, ...,
`switchCase` translate them, their types through `Translate.type`.
-/

namespace CertiLean.Classify

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Cfrontend.Cop
open Translate (type types signedness intsize floatsize cc ident attr)

/-- Splits a type into its constructors, and the sizes and signednesses of its scalar
constructors into theirs. -/
local macro "cases_type " t:term : tactic =>
  `(tactic| rcases $t:term with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ | _ | _ |
    _ | _)

/-- Cast cases, constructor for constructor. -/
def castCase : CastCase → classify_cast_cases
  | .pointer => .cast_case_pointer
  | .intToInt s g => .cast_case_i2i (intsize s) (signedness g)
  | .floatToFloat => .cast_case_f2f
  | .singleToSingle => .cast_case_s2s
  | .floatToSingle => .cast_case_f2s
  | .singleToFloat => .cast_case_s2f
  | .intToFloat g => .cast_case_i2f (signedness g)
  | .intToSingle g => .cast_case_i2s (signedness g)
  | .floatToInt s g => .cast_case_f2i (intsize s) (signedness g)
  | .singleToInt s g => .cast_case_s2i (intsize s) (signedness g)
  | .longToLong => .cast_case_l2l
  | .intToLong g => .cast_case_i2l (signedness g)
  | .longToInt s g => .cast_case_l2i (intsize s) (signedness g)
  | .longToFloat g => .cast_case_l2f (signedness g)
  | .longToSingle g => .cast_case_l2s (signedness g)
  | .floatToLong g => .cast_case_f2l (signedness g)
  | .singleToLong g => .cast_case_s2l (signedness g)
  | .intToBool => .cast_case_i2bool
  | .longToBool => .cast_case_l2bool
  | .floatToBool => .cast_case_f2bool
  | .singleToBool => .cast_case_s2bool
  | .struct i j => .cast_case_struct (ident i) (ident j)
  | .union i j => .cast_case_union (ident i) (ident j)
  | .void => .cast_case_void
  | .default => .cast_case_default

/-- Truth-value cases, constructor for constructor. -/
def boolCase : BoolCase → classify_bool_cases
  | .int => .bool_case_i
  | .long => .bool_case_l
  | .float => .bool_case_f
  | .single => .bool_case_s
  | .default => .bool_default

/-- Negation cases, constructor for constructor. -/
def negCase : NegativeCase → classify_neg_cases
  | .int g => .neg_case_i (signedness g)
  | .float => .neg_case_f
  | .single => .neg_case_s
  | .long g => .neg_case_l (signedness g)
  | .default => .neg_default

/-- Complement cases, constructor for constructor. -/
def notintCase : NotIntCase → classify_notint_cases
  | .int g => .notint_case_i (signedness g)
  | .long g => .notint_case_l (signedness g)
  | .default => .notint_default

/-- Binary arithmetic cases, constructor for constructor. -/
def binarithCase : BinaryArithmeticCase → binarith_cases
  | .int g => .bin_case_i (signedness g)
  | .long g => .bin_case_l (signedness g)
  | .float => .bin_case_f
  | .single => .bin_case_s
  | .default => .bin_default

/-- Addition cases, constructor for constructor. -/
def addCase : AddCase → classify_add_cases
  | .pointerInt t g => .add_case_pi (type t) (signedness g)
  | .pointerLong t => .add_case_pl (type t)
  | .intPointer g t => .add_case_ip (signedness g) (type t)
  | .longPointer t => .add_case_lp (type t)
  | .default => .add_default

/-- Subtraction cases, constructor for constructor. -/
def subCase : SubtractCase → classify_sub_cases
  | .pointerInt t g => .sub_case_pi (type t) (signedness g)
  | .pointerPointer t => .sub_case_pp (type t)
  | .pointerLong t => .sub_case_pl (type t)
  | .default => .sub_default

/-- Shift cases, constructor for constructor. -/
def shiftCase : ShiftCase → classify_shift_cases
  | .intInt g => .shift_case_ii (signedness g)
  | .longLong g => .shift_case_ll (signedness g)
  | .intLong g => .shift_case_il (signedness g)
  | .longInt g => .shift_case_li (signedness g)
  | .default => .shift_default

/-- Comparison cases, constructor for constructor. -/
def cmpCase : CompareCase → classify_cmp_cases
  | .pointerPointer => .cmp_case_pp
  | .pointerInt g => .cmp_case_pi (signedness g)
  | .intPointer g => .cmp_case_ip (signedness g)
  | .pointerLong => .cmp_case_pl
  | .longPointer => .cmp_case_lp
  | .default => .cmp_default

/-- Function cases, constructor for constructor. -/
def funCase : FunctionCase → classify_fun_cases
  | .function ts r c => .fun_case_f (types ts) (type r) (cc c)
  | .default => .fun_default

/-- Switch cases, constructor for constructor. -/
def switchCase : SwitchCase → classify_switch_cases
  | .int => .switch_case_i
  | .long => .switch_case_l
  | .default => .switch_default

theorem attr_noAttr : attr Clight.noAttr = noattr := rfl

theorem remove_attributes_type (t : Clight.CType) :
    remove_attributes (type t) = type (removeAttributes t) := by
  cases t <;> rfl

theorem typeconv_type (t : Clight.CType) : typeconv (type t) = type (typeConversion t) := by
  cases_type t <;> rfl

theorem classify_cast_type (s t : Clight.CType) :
    classify_cast (type s) (type t) = castCase (classifyCast s t) := by
  cases_type s <;> cases_type t <;> rfl

theorem classify_bool_type (t : Clight.CType) :
    classify_bool (type t) = boolCase (classifyBool t) := by
  unfold classify_bool classifyBool
  rw [typeconv_type]
  generalize typeConversion t = t
  cases_type t <;> rfl

theorem classify_neg_type (t : Clight.CType) :
    classify_neg (type t) = negCase (classifyNegative t) := by
  cases_type t <;> rfl

theorem classify_notint_type (t : Clight.CType) :
    classify_notint (type t) = notintCase (classifyNotInt t) := by
  cases_type t <;> rfl

theorem classify_binarith_type (s t : Clight.CType) :
    classify_binarith (type s) (type t) = binarithCase (classifyBinaryArithmetic s t) := by
  cases_type s <;> cases_type t <;> rfl

theorem binarith_type_case (c : BinaryArithmeticCase) :
    binarith_type (binarithCase c) = type (binaryArithmeticType c) := by
  cases c <;> rfl

theorem classify_add_type (s t : Clight.CType) :
    classify_add (type s) (type t) = addCase (classifyAdd s t) := by
  unfold classify_add classifyAdd
  rw [typeconv_type, typeconv_type]
  generalize typeConversion s = s; generalize typeConversion t = t
  cases_type s <;> cases_type t <;> rfl

theorem classify_sub_type (s t : Clight.CType) :
    classify_sub (type s) (type t) = subCase (classifySubtract s t) := by
  unfold classify_sub classifySubtract
  rw [typeconv_type, typeconv_type]
  generalize typeConversion s = s; generalize typeConversion t = t
  cases_type s <;> cases_type t <;> rfl

theorem classify_shift_type (s t : Clight.CType) :
    classify_shift (type s) (type t) = shiftCase (classifyShift s t) := by
  unfold classify_shift classifyShift
  rw [typeconv_type, typeconv_type]
  generalize typeConversion s = s; generalize typeConversion t = t
  cases_type s <;> cases_type t <;> rfl

theorem classify_cmp_type (s t : Clight.CType) :
    classify_cmp (type s) (type t) = cmpCase (classifyCompare s t) := by
  unfold classify_cmp classifyCompare
  rw [typeconv_type, typeconv_type]
  generalize typeConversion s = s; generalize typeConversion t = t
  cases_type s <;> cases_type t <;> rfl

theorem classify_fun_type (t : Clight.CType) :
    classify_fun (type t) = funCase (classifyFunction t) := by
  rcases t with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ | _ | _ | _ <;> rfl

theorem classify_switch_type (t : Clight.CType) :
    classify_switch (type t) = switchCase (classifySwitch t) := by
  cases t <;> rfl

end CertiLean.Classify
