/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Contract
import CertiLean.Simulation.Concrete.Call.Rows
import CertiLean.Source.Claim.NumberCall

/-!
# Target platform queries

The runtime's `src/runtime/platform.cpp` branches on the target pointer size.
The LP64 call below returns a boxed natural number and leaves the memory alone.
This contract states the result of the external call. Lean's opaque
`System.Platform.getNumBits` is still architecture dependent. For the four
platform flags we leave each build flag symbolic and check both branches.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC

/-- The external call on the boxed unit value, in any memory. -/
def PlatformBits (args : List Value) (m : Memory.State) (result : Value) (last : Memory.State) :
    Prop :=
  args = [.long (taggedWord 0)] ∧
    result = .long (taggedWord (RuntimeLimits.lean64.wordBytes * 8)) ∧ last = m

/-- The declaration emitted for the target word size. -/
def platformBitsEntry : Entry where
  spec := ⟨"lean_system_platform_nbits",
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := PlatformBits

/-- The branch in Lean 4.37's runtime model for the indicated target pointer size. -/
def platformBitsModel (bytes : Nat) (m : Memory.State) : Value × Memory.State :=
  (.long (taggedWord (if bytes = 8 then 64 else 32)), m)

/-- On the 64-bit target the runtime branch agrees with the word size used by
the source table and returns a tagged word without heap operations. -/
theorem platformBits_model (m : Memory.State) :
    let result := platformBitsModel RuntimeLimits.lean64.wordBytes m
    PlatformBits [.long (taggedWord 0)] m result.1 result.2 :=
  ⟨rfl, rfl, rfl⟩

attribute [contract_row "lean_system_platform_nbits" platformBits_model
  System.Platform.getNumBits] platformBitsEntry

namespace Flag

open CertiLean.Source.Model (PlatformFlag)

/-- A target query returns its Boolean as a C byte and preserves memory. -/
def Call (q : PlatformFlag) (args : List Value) (m : Memory.State) (v : Value)
    (last : Memory.State) : Prop :=
  args = [.long (taggedWord 0)] ∧ v = .int q.value.toUInt8.toUInt32 ∧ last = m

/-- Each platform test takes a boxed unit and returns `uint8_t`. -/
def entry (q : PlatformFlag) : Entry where
  spec := ⟨q.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    ScalarClight.uint8Type⟩
  rule _ := Call q

/-- Model the two return statements selected by the preprocessor in `platform.cpp`. -/
def model (enabled : Bool) (m : Memory.State) : Value × Memory.State :=
  (if enabled then .int 1 else .int 0, m)

/-- When the executable and source use the same target flags, either branch
returns the representation of the corresponding opaque query. -/
theorem model_call (q : PlatformFlag) (m : Memory.State) :
    let result := model q.value m
    Call q [.long (taggedWord 0)] m result.1 result.2 := by
  refine ⟨rfl, ?_, rfl⟩
  cases q.value <;> rfl

attribute [contract_family PlatformFlag.all model_call PlatformFlag.name] entry

end Flag

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
