/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.LayoutQuery
public import CertiLean.Contract.Rows.Inline.LayoutQuery
import all Init.Meta.Defs
import all Init.System.Platform
import all Lean.Shell

/-!
# Numeric build settings of the Lean 4.37.0 release

These statements concern the indicated preprocessed C++ bodies in
Lean's x86-64 Linux release. Each source operation is opaque. The rows
therefore specify the observed ABI result. They do not identify opaque
Lean operations with a fixed value on other build configurations.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Query

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open ObjectBody (straight object)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The Boolean queries in runtime/platform.cpp and util/options.cpp. -/
inductive Flag
  | llvm
  | sanitizer
  | threads
  | debug
  | verbose

/-- A Boolean macro leaves one of two preprocessed bodies. -/
def boolean (symbol : String) (enabled : Bool) : Code where
  symbol := symbol
  function := if enabled then wordConstant 1 else wordConstant 0

/-- Both preprocessed return statements yield an unboxed byte. -/
theorem boolean_refines (symbol : String) (enabled : Bool) :
    Refines (answer (.scalar (.uint8 enabled.toUInt8))) Untied (boolean symbol enabled) := by
  refine Query.refines ⟨List.pairwise_singleton _ _, rfl, by simp [boolean]⟩
    rfl ⟨rfl, fun _ _ => by cases enabled <;> exact .cons rfl .nil⟩ ?_
  intro p rt m a _
  cases enabled <;> exact ⟨_, wordConstant_reads (fun _ => rfl) fun _ => rfl, .uint8 _, trivial⟩

namespace Flag

def all : List Flag := [.llvm, .sanitizer, .threads, .debug, .verbose]

def source : Flag → Lean.Name
  | .llvm => ``Lean.Internal.hasLLVMBackend
  | .sanitizer => ``Lean.Internal.hasAddressSanitizer
  | .threads => ``Lean.Internal.isMultiThread
  | .debug => ``Lean.Internal.isDebug
  | .verbose => ``Lean.Internal.getDefaultVerbose

def symbol : Flag → String
  | .llvm => "lean_internal_has_llvm_backend"
  | .sanitizer => "lean_internal_has_address_sanitizer"
  | .threads => "lean_internal_is_multi_thread"
  | .debug => "lean_internal_is_debug"
  | .verbose => "lean_internal_get_default_verbose"

/-- The flags selected by the preprocessor in the pinned release. -/
def enabled : Flag → Bool
  | .threads | .verbose => true
  | .llvm | .sanitizer | .debug => false

def code (f : Flag) : Code := boolean f.symbol f.enabled

/-- Boolean results are bytes, never boxed naturals. -/
@[inline_family all source]
theorem refines (f : Flag) :
    Refines (.given f.source (answer (.scalar (.uint8 f.enabled.toUInt8)))) Untied f.code :=
  boolean_refines f.symbol f.enabled

end Flag

open CertiLean.Source.Model (PlatformFlag)

/-- The Linux release defines `__linux__` and leaves `LEAN_WINDOWS`,
`__APPLE__` and `LEAN_EMSCRIPTEN` undefined (runtime/platform.cpp:20–50).
The separate platform contract keeps the target symbolic. -/
def linux : PlatformFlag → Bool
  | .linux => true
  | .windows | .osx | .emscripten => false

/-- The preprocessed Linux flag queries take a boxed unit and preserve
the source state. The selected code is independent of the opaque query. -/
@[inline_family PlatformFlag.all PlatformFlag.name]
theorem platform_refines (q : PlatformFlag) :
    Refines (.given q.name (answer (.scalar (.uint8 (linux q).toUInt8)))) Untied
      (boolean q.symbol (linux q)) :=
  boolean_refines q.symbol (linux q)

/-- The two default limits from the runtime and the threshold from
library/elab_environment.cpp. Only the last returns an unboxed word. -/
inductive Threshold
  | heartbeat
  | memory
  | believer

namespace Threshold

def all : List Threshold := [.heartbeat, .memory, .believer]

def source : Threshold → Lean.Name
  | .heartbeat => ``Lean.Internal.getDefaultMaxHeartbeat
  | .memory => ``Lean.Internal.getDefaultMaxMemory
  | .believer => ``Lean.Internal.getBelieverTrustLevel

def symbol : Threshold → String
  | .heartbeat => "lean_internal_get_default_max_heartbeat"
  | .memory => "lean_internal_get_default_max_memory"
  | .believer => "lean_internal_get_believer_trust_level"

def result : Threshold → CertiLean.Runtime.Value
  | .heartbeat | .memory => .tagged 0
  | .believer => .scalar (.uint32 1024)

def code (q : Threshold) : Code :=
  match q with
  | .heartbeat | .memory =>
    { symbol := q.symbol, function := boxedConstant "_unit" 0, callees := [box] }
  | .believer =>
    { symbol := q.symbol
      function := straight ScalarClight.uint32Type [(cName "_unit", object)] []
        (.constInt 1024 ScalarClight.signedIntType) }

/-- Neither default limit is overridden in the release. Execute the
boxed zero returns and the distinct unsigned trust-level return. -/
@[inline_family all source]
theorem refines (q : Threshold) :
    Refines (.given q.source (answer q.result)) Untied q.code := by
  refine Query.refines ⟨by cases q <;> decide +kernel, by cases q <;> decide +kernel,
    by cases q <;> simp [code]⟩ (by cases q <;> rfl) (by cases q <;> passes) ?_
  intro p rt m a within
  cases q with
  | heartbeat | memory =>
    exact ⟨_, boxedConstant_reads within.nodup (within.callee (.head _)) (by decide +kernel)
      (by decide) (fun _ => rfl) (fun _ => rfl), .tagged _ (by decide), trivial⟩
  | believer =>
    refine ⟨_, ?_, .uint32 _, trivial⟩
    exact .of_body (show [cName "_unit"].Nodup from List.pairwise_singleton _ _) rfl rfl
      ⟨fun _ => rfl, trivial⟩ fun _ =>
      .sequence <| .next <| .return (.int _ _) fun _ => rfl

end Threshold

end CertiLean.Tactic.Header.Inline.Query
