/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Calls through local definitions

The reader uses projection helpers in a compiler-generated callee. The writer
links to a local function that branches between two unsigned header calls.
The last calls combine a size read with checked arithmetic or comparison.
-/

namespace CertiLeanTest.Certify.TableModule

open CertiLean.EndToEnd

/-- Read the byte at the index stored in the same pair. -/
def read (pair : @& (ByteArray × Nat)) (h : pair.2 < pair.1.size) :=
  pair.1.get pair.2 h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean read

/-- Both the wrapper and its worker use the generated projection header. -/
example : RuntimeModuleRefines .bytes true read.certified.program
    (List.map Closing.Input.declaration [read.certified.input,
      read.certified.callee.CertiLeanTest.Certify.TableModule.read._redArg.input])
    read.certified.function read.certified.declaration read.certified.code :=
  read.certified.refines

/-- Keep a branch and its arithmetic in a separate declaration. -/
@[noinline] def step (n : UInt8) := if n < 128 then n + 1 else n - 1

/-- Call the helper twice, once on each side of a byte array write. -/
def write (buffer : ByteArray) (x y : UInt8) :=
  buffer.push (step x) |>.push (step y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean write

/-- The local function is included, and the caller needs the write invariant. -/
example : RuntimeModuleRefines .writes false write.certified.program
    (List.map Closing.Input.declaration [write.certified.input,
      write.certified.callee.CertiLeanTest.Certify.TableModule.step.input])
    write.certified.function write.certified.declaration write.certified.code :=
  write.certified.refines

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.Iterator.remainingBytes

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ByteArray.Iterator.remainingBytes.certified.refines ByteArray.Iterator.remainingBytes.certified.total

/-- The subtraction runs on the result of the size read, after two field reads. -/
example : ScalarTable.IndexedRefines .byte ByteArray.Iterator.remainingBytes.certified.program
    [ByteArray.Iterator.remainingBytes.certified.declaration]
    ByteArray.Iterator.remainingBytes.certified.function
    ByteArray.Iterator.remainingBytes.certified.declaration
    ByteArray.Iterator.remainingBytes.certified.code :=
  ByteArray.Iterator.remainingBytes.certified.refines

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FloatArray.isEmpty
#assert_axioms FloatArray.isEmpty.certified.refines FloatArray.isEmpty.certified.total

/-- The binary64 read uses the same theorem with a comparison instead of subtraction. -/
example : ScalarTable.IndexedRefines .float FloatArray.isEmpty.certified.program
    [FloatArray.isEmpty.certified.declaration] FloatArray.isEmpty.certified.function
    FloatArray.isEmpty.certified.declaration FloatArray.isEmpty.certified.code :=
  FloatArray.isEmpty.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FloatArray.get?

/-- Returning the option allocates a double box and a constructor on just the success arm. -/
example : ScalarTable.IndexedRefines .float FloatArray.get?.certified.program
    [FloatArray.get?.certified.declaration] FloatArray.get?.certified.function
    FloatArray.get?.certified.declaration FloatArray.get?.certified.code :=
  FloatArray.get?.certified.refines

/-! The report lists the tie on the arrays of the caller as a premise, for reads as for writes. -/

/--
info: some #["PayloadTie ByteArrayHeld caller (every byte array is at its block)"]
---
info: some #["ByteWrite.Tied caller"]
---
info: some #["PayloadTie (ScalarArrayCall.Held .byte) caller (every byte array is at its block)"]
---
info: some #["PayloadTie (ScalarArrayCall.Held .float) caller (every FloatArray is at its block)"]
-/
#guard_msgs in
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``read.certified.refines)}"
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``write.certified.refines)}"
  for name in [``ByteArray.Iterator.remainingBytes.certified.refines,
      ``FloatArray.isEmpty.certified.refines] do
    Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env name)}"

end CertiLeanTest.Certify.TableModule
