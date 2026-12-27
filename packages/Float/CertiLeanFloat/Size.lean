/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Casts
public import CertiLean.Contract.Rows.Inline.Floats

/-!
# Pointer-sized casts of FloatLib numbers on LP64

Both C wrappers first truncate toward zero, then clamp to the target interval.
The signed path widens a single to a double before the conversion. Widening
does not change the truncated integer. This concerns the two LP64 C wrappers,
so the returned word is specified without a hypothesis on the host platform.
-/

@[expose] public section

namespace CertiLean.IEEE.Size

open CompCert.V318 CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.Inline.Floats
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

/-- The FloatLib number accepted by a header of either width. -/
abbrev Number : Format → Type
  | .single => Binary32
  | .double => Binary64

/-- Pass the entire word to the header. -/
def bits : (f : Format) → Number f → f.Bits
  | .single => IEEE.Binary32.bits
  | .double => IEEE.Binary64.bits

/-- The exact input to the checked clamp, including the values for infinity and NaN. -/
def truncated : (f : Format) → Number f → Int → Int → Int
  | .single => fun x => truncate (toModel x)
  | .double => fun x => truncate (toModel x)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- `lean_float_to_usize` and `lean_float32_to_usize` return a saturated unsigned word.
The call to the unsigned conversion must be linked in the program. -/
theorem unsigned (f : Format) (x : Number f) (linked : (usize f).In program) :
    Reads program runtime memory (usizeFunction f) [f.value (bits f x)]
      (.long (UInt64.ofNatClamp (truncated f x 0 (UInt64.size - 1 : Int)).toNat)) := by
  apply usize_reads linked
  cases f with
  | single => exact IEEE.Binary32.toUInt64 x
  | double => exact IEEE.Binary64.toUInt64 x

/-- Truncating the widened word is the exact FloatLib truncation at the original width. -/
theorem truncate_wide (f : Format) (x : Number f) (lo hi : Int) :
    (Concrete.Binary64.model (f.wide (bits f x))).unpack.toInt lo hi = truncated f x lo hi := by
  cases f with
  | single =>
    exact (Tactic.Header.FloatSingle.toInt_ofSingle lo hi (IEEE.Binary32.bits x)).trans
      (IEEE.Binary32.decode_truncate x lo hi)
  | double => exact IEEE.Binary64.decode_truncate x lo hi

/-- The signed wrappers return the two's-complement encoding of the saturated integer. -/
theorem signed {a b c t u : Clight.Ident} (f : Format) (x : Number f)
    (distinct : [a, b, c].Nodup) :
    Computes program runtime (isizeCast f a b c t u) [f.value (bits f x)]
      (.long (Int64.ofIntClamp (truncated f x (-(2^63)) (2^63 - 1))).toUInt64) := by
  rw [← truncate_wide]
  exact isizeCast_toInt f distinct (bits f x)

end CertiLean.IEEE.Size
