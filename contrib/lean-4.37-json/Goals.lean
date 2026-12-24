import P
import Q
import Init

/-! # Kernel checks for JSON parsing -/
open Lean

instance [BEq α] [BEq β] : BEq (Except α β) where
  beq | .ok a, .ok b => BEq.beq a b
      | .error a, .error b => BEq.beq a b
      | _, _ => false
theorem goal21 : Json.parse "\"\\u7406\\u79d1\"" == .ok "理科" := by decide +kernel
theorem goal22 : Json.parse "\"\\u7406\\u79D1\"" == .ok "理科" := by decide +kernel
theorem goal23 : Json.pretty "\x0b" == "\"\\u000b\"" := by decide +kernel
theorem goal24 : Json.pretty "\x1b" == "\"\\u001b\"" := by decide +kernel
theorem goal25 : Json.parse "\"\\u000b\"" == .ok "\x0b" := by decide +kernel
theorem goal26 : Json.parse "\"\\u001b\"" == .ok "\x1b" := by decide +kernel
theorem goal27 : Json.parse "\"\\u000B\"" == .ok "\x0b" := by decide +kernel
theorem goal28 : Json.parse "\"\\u001B\"" == .ok "\x1b" := by decide +kernel
#print axioms goal21
#print axioms goal22
#print axioms goal23
#print axioms goal24
#print axioms goal25
#print axioms goal26
#print axioms goal27
#print axioms goal28
