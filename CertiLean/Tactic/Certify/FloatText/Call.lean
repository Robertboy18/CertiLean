/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Floats
public import CertiLean.Contract.Counted.TableProfile
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The text returned by the two floating-point formatters

In Lean 4.37.0, runtime/object.cpp:1988–1995 and 2040–2047 test for
NaN before calling `std::to_string`. The latter depends on the C++ library,
locale and rounding environment. Its results are parameters of this table
for one stable environment, including on infinities and signed zeros.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatText

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline

/-- `mk_ascii_string_unchecked` passes the same count for characters and
bytes (runtime/object.cpp:2187–2189). The header and the terminator must fit
(lean.h:1432, runtime/object.cpp:2118–2124). -/
structure Output where
  text : String
  bytes : text.utf8ByteSize = text.length
  fits : 32 + (text.utf8ByteSize + 1) < UInt64.size

/-- The opaque formatters are fixed throughout an execution. Their answers
on NaNs are ignored, as in the runtime. -/
structure Answers where
  double : Float → Output
  single : Float32 → Output

/-- The common ASCII spelling of every NaN. -/
def nan : Output := ⟨"NaN", by decide, by decide⟩

/-- The caller supplies the exact bits. The NaN test precedes formatting. -/
def render (a : Answers) : (f : Floats.Format) → f.Bits → Output
  | .double, bits =>
    let x := Float.ofBits bits
    if x.isNaN then nan else a.double x
  | .single, bits =>
    let x := Float32.ofBits bits
    if x.isNaN then nan else a.single x

/-- The names of Lean's opaque declarations. -/
def name : Floats.Format → Name
  | .double => ``Float.toString
  | .single => ``Float32.toString

/-- Their LP64 exports (lean.h:3207 and 3216). -/
def symbol : Floats.Format → String
  | .double => "lean_float_to_string"
  | .single => "lean_float32_to_string"

/-- A single unboxed float becomes a fresh counted runtime string. -/
def Step (a : Answers) (f : Floats.Format) (args : List CertiLean.Runtime.Value)
    (s t : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∃ bits : f.Bits, args = [f.scalar bits] ∧
    t = (s.allocate (.initialString (render a f bits).text)).1 ∧ result = .heap s.next

/-- Every bit pattern has an output, even when it encodes a NaN. -/
theorem total (a : Answers) (f : Floats.Format) (bits : f.Bits) (s : CertiLean.Runtime.State) :
    ∃ t, Step a f [f.scalar bits] s t (.heap s.next) := ⟨_, bits, rfl, rfl, rfl⟩

/-- Both formatters retain their single argument after erasure. -/
def table (a : Answers) : Source.Model.CallTable Floats.Format where
  name := name
  symbol := symbol
  dropped _ := [false]
  Step := Step a
  name_inj := by
    intro x y eq
    cases x <;> cases y <;> first | rfl | exact absurd eq (by decide +kernel)

/-- Inserting these allocations keeps the ordinary constructor and count laws. -/
theorem keepsInPlace {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace) (a : Answers) :
    (p.withTable (table a)).KeepsInPlace := by
  refine CheckedTable.keepsInPlace safe ?_
  rintro _ _ _ _ _ ⟨_, _, rfl, _⟩
  exact .allocate _ _ (by intro h; cases h)

end CertiLean.CompCert.V318.Concrete.Runtime.FloatText
