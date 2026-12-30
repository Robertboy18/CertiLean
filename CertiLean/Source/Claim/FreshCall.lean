/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ScalarReserve

import all Init.Meta.Defs
import all Init.Prelude
import all Lean.DocString.Links

/-!
# Single allocations from a tagged argument

Quotation records the target, version suffix, manual root and revision of the Lean build
that produces these tables. Each source step is relative to these literals.
Using it for a different build requires matching the new build data.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- Lean's build header strings and the runtime revision from `LEAN_GITHASH`. -/
inductive BuildText where
  | target
  | specialDesc
  | githash
  | manualRoot
  deriving DecidableEq

namespace BuildText

def all : List BuildText := [.target, .specialDesc, .githash, .manualRoot]

def name : BuildText → Name
  | .target => ``System.Platform.getTarget
  | .specialDesc => ``Lean.version.getSpecialDesc
  | .githash => ``Lean.getGithash
  | .manualRoot => ``Lean.getManualRoot

def symbol : BuildText → String
  | .target => "lean_system_platform_target"
  | .specialDesc => "lean_version_get_special_desc"
  | .githash => "lean_get_githash"
  | .manualRoot => "lean_manual_get_root"

-- Quotation supplies only the literal. The kernel checks its allocation bound
-- and that the C string reaches its terminator after the entire UTF-8 text.
local macro "buildTarget%" : term => pure (Lean.quote System.Platform.target)
local macro "buildSuffix%" : term => pure (Lean.quote Lean.version.specialDesc)
local macro "buildRevision%" : term => pure (Lean.quote Lean.githash)
local macro "manualRoot%" : term => pure (Lean.quote (Lean.getManualRoot ()))

/-- The preprocessor values for the four `lean_mk_string` calls. -/
def literal : BuildText → String
  | .target => buildTarget%
  | .specialDesc => buildSuffix%
  | .githash => buildRevision%
  | .manualRoot => manualRoot%

/-- The literal has no embedded terminator and the string header, bytes and
trailing NUL fit in an LP64 allocation. -/
theorem wellFormed (q : BuildText) :
    '\x00' ∉ q.literal.toList ∧ 32 + (q.literal.utf8ByteSize + 1) < UInt64.size := by
  cases q <;> decide

end BuildText

/-- Fresh heap results that need neither an input object nor an ownership transfer. -/
inductive FreshCall where
  | floatArray
  | build (q : BuildText)
  deriving DecidableEq

namespace FreshCall

def all : List FreshCall := .floatArray :: BuildText.all.map .build

/-- Every supported producer has a row. -/
theorem mem_all (op : FreshCall) : op ∈ all := by
  cases op with
  | floatArray => exact .head _
  | build q => cases q <;> decide

def name : FreshCall → Name
  | .floatArray => ``FloatArray.emptyWithCapacity
  | .build q => q.name

def symbol : FreshCall → String
  | .floatArray => "lean_mk_empty_float_array"
  | .build q => q.symbol

/-- C receives one tagged argument, either the capacity or unit. -/
def dropped (_ : FreshCall) : List Bool := [false]

/-- Build queries take unit. A double array also needs room for the header. -/
def limit : FreshCall → Nat
  | .floatArray => ScalarKind.float.capacityLimit
  | .build _ => 1

/-- The one fresh object at the source frontier. -/
def object : FreshCall → Nat → HeapObject
  | .floatArray => ScalarKind.float.empty
  | .build q => fun _ => .initialString q.literal

/-- Each operation checks its own argument bound before allocating. -/
def Step (op : FreshCall) := Allocate (· < op.limit) op.object

/-- The called declaration determines its rule. -/
theorem name_inj {a b : FreshCall} (same : a.name = b.name) : a = b := by
  cases a <;> cases b
  all_goals try cases ‹BuildText›
  all_goals try cases ‹BuildText›
  all_goals first | rfl | exact absurd same (by decide)

def table : CallTable FreshCall := ⟨name, symbol, dropped, Step, name_inj⟩

end FreshCall
end CertiLean.Source.Model
