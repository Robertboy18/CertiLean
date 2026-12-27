/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat
public import CertiLeanHardware.AArch64.Arithmetic
public import CertiLeanHardware.AArch64.Compare
public import CertiLeanHardware.AArch64.Convert
public import CertiLeanHardware.AArch64.Integer
public import CertiLeanHardware.Clight
public import CertiLeanHardware.Compare
public import CertiLeanHardware.Convert
public import CertiLeanHardware.Integer

/-!
# Floating-point results under the x86 and AArch64 policies

The Clight theorems cover raw words when the policies agree exactly and observable
bits after NaN canonicalization for AArch64 arithmetic.
-/
