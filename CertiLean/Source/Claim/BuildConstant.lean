/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.CallTable

/-!
# Numeric constants in Lean's installed version header

The Clight wrappers and the counted call table share the declarations, macro
values and result representations. Each query consumes one unit argument.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

/-- The externs that return a constant of the build. -/
inductive Constant
  /-- `LEAN_VERSION_MAJOR`. -/
  | major
  /-- `LEAN_VERSION_MINOR`. -/
  | minor
  /-- `LEAN_VERSION_PATCH`. -/
  | patch
  /-- `LEAN_VERSION_IS_RELEASE`. -/
  | isRelease
  /-- `LEAN_IS_STAGE0`. -/
  | isStage0
  deriving DecidableEq

namespace Constant

/-- Every constant. -/
def all : List Constant := [.major, .minor, .patch, .isRelease, .isStage0]

/-- The private name `Lean.version.name` of the module `Init.Meta.Defs`. -/
def version (name : String) : Lean.Name :=
  .str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "Init") "Meta") "Defs") 0)
    "Lean") "version") name

/-- The Lean function. -/
def source : Constant → Lean.Name
  | .major => version "getMajor"
  | .minor => version "getMinor"
  | .patch => version "getPatch"
  | .isRelease => ``Lean.version.getIsRelease
  | .isStage0 => ``Lean.Internal.isStage0

/-- The value of the macro for Lean 4.37.0. -/
def number : Constant → Nat
  | .major => 4
  | .minor => 37
  | .patch => 0
  | .isRelease => 1
  | .isStage0 => 0

/-- Whether the function returns a `Bool`, and not a `Nat`. -/
def isBool : Constant → Bool
  | .isRelease | .isStage0 => true
  | _ => false

/-- The source value of the result. -/
def result (constant : Constant) : CertiLean.Runtime.Value :=
  if constant.isBool then .scalar (.uint8 (UInt8.ofNat constant.number))
  else .tagged constant.number

/-- The symbols of the functions in `lean.h`. -/
def symbol : Constant → String
  | .major => "lean_version_get_major"
  | .minor => "lean_version_get_minor"
  | .patch => "lean_version_get_patch"
  | .isRelease => "lean_version_get_is_release"
  | .isStage0 => "lean_internal_is_stage0"

/-- The table lists every numeric build query. -/
theorem mem_all (q : Constant) : q ∈ all := by cases q <;> decide

end Constant
end CertiLean.Tactic.Header.Inline
