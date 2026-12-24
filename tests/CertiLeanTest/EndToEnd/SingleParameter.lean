/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.EmptyByte
import CertiLeanExamples.FirstExport.Execution
import CertiLeanExamples.KeepOpt
import CertiLeanTest.EndToEnd.ToneOf.Execution
import CertiLeanExamples.WrapOf.Execution

/-!
# The entry of the one-parameter examples

The retired `entry_parameter` theorems of `EmptyByte`, `FirstExport`, `KeepOpt` and `ToneOf` and
`wrapOfEntry_parameter` of `WrapOf` are each the same case analysis of `function_entry1` on a
lowered function with one by-value parameter, which `FunctionEntry1.singleParameter_readback`
(CertiLeanExamples/SingleParameter.lean) states once and each use applies in place. The examples below are
their original statements, each one application of that theorem to the module's
`lowered_parameters` equation and the canonicity of the argument.
-/

namespace CertiLean.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The original statement of `entry_parameter` in `EmptyByte`,
one application of `FunctionEntry1.singleParameter_readback`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    ∃ block,
      entryLocals parameterBinding.identifier =
          some (block, parameterBinding.type) ∧
        Memory.dereference uint8Type entryMemory block Offset.zero .full
          (.int v.toUInt32) :=
  FunctionEntry1.singleParameter_readback lowered_parameters rfl
    (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, uint8Type])
    entry

end CertiLean.EndToEnd.EmptyByte

namespace CertiLean.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The original statement of `entry_parameter` in `FirstExport.Execution`,
one application of `FunctionEntry1.singleParameter_readback`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {argument : Value}
    (canonical : Scalar.CanonicalFor objectType argument)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function [argument] initialMemory
        entryLocals entryTemps entryMemory) :
    ∃ block,
      entryLocals (LP64ClightContext.sourceIdentifier "v_p_1_") = some (block, objectType) ∧
        Memory.dereference objectType entryMemory block Offset.zero .full argument :=
  FunctionEntry1.singleParameter_readback lowered_parameters rfl canonical entry

end CertiLean.EndToEnd.FirstExport

namespace CertiLean.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The original statement of `entry_parameter` in `KeepOpt`,
one application of `FunctionEntry1.singleParameter_readback`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {argument : Value}
    (canonical : Scalar.CanonicalFor objectType argument)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function [argument] initialMemory
        entryLocals entryTemps entryMemory) :
    ∃ block,
      entryLocals parameterBinding.identifier =
          some (block, parameterBinding.type) ∧
        Memory.dereference objectType entryMemory block Offset.zero .full
          argument :=
  FunctionEntry1.singleParameter_readback lowered_parameters rfl canonical entry

end CertiLean.EndToEnd.KeepOpt

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The original statement of `entry_parameter` in `ToneOf.Execution`,
one application of `FunctionEntry1.singleParameter_readback`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {v : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) toneOfLowered.function [.int v.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    ∃ block,
      entryLocals parameterBinding.identifier =
          some (block, parameterBinding.type) ∧
        Memory.dereference uint8Type entryMemory block Offset.zero .full
          (.int v.toUInt32) :=
  FunctionEntry1.singleParameter_readback lowered_parameters rfl
    (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, uint8Type])
    entry

end CertiLean.EndToEnd.ToneOf

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The original statement of `wrapOfEntry_parameter` in `WrapOf.Execution`,
one application of `FunctionEntry1.singleParameter_readback`. -/
example
    {runtime : Concrete.Runtime.Interface}
    {x : UInt32}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) wrapOfLowered.function [.int x]
        initialMemory entryLocals entryTemps entryMemory) :
    ∃ block,
      entryLocals wrapOfParameterBinding.identifier = some (block, wrapOfParameterBinding.type) ∧
        Memory.dereference uint32Type entryMemory block Offset.zero .full (.int x) :=
  FunctionEntry1.singleParameter_readback wrapOfLowered_parameters rfl
    (by simp [Scalar.CanonicalFor, uint32Type]) entry

end CertiLean.EndToEnd.WrapOf
