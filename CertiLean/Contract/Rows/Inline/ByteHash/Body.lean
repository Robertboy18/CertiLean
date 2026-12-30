/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ColdTests
public import CertiLean.Runtime.Header.Inline.Loop
public import CertiLean.Simulation.Concrete.Data.ScalarLoad

/-!
# The byte hash shared by strings and byte arrays

Lean 4.37.0, runtime/hash.cpp:15–59. `hash_str` inlines the call of
`MurmurHash64A`, passing its argument `str` as the key, its first
argument as the byte count, and its final argument as the seed.

The transcribed code uses the Clight temporaries `data`, `end`, `h`
and `k`. The two local constants are propagated. The hash of a full
block uses a single 64-bit load for the fixed eight-byte `memcpy` into
the local word. That lowering is justified for the aligned sources in
these rows by the byte-load theorem in `ByteHash.Region`. The last
switch is lowered to a sequence of tests of its selector. Each positive
case includes the following cases, with one multiplication after case 1.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement CType noAttr)
open CertiLean.EmitC ScalarClight
open ObjectBody (bytePointer sizeTemp size t1 t2 t3 t4 t5)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The multiplier of MurmurHash64A. All arithmetic is modulo 2^64. -/
def multiplier : UInt64 := 0xc6a4a7935bd1e995

def scramble (x : UInt64) : UInt64 := x ^^^ (x >>> 47)

def mix (h k : UInt64) : UInt64 :=
  (h ^^^ (scramble (k * multiplier) * multiplier)) * multiplier

/-- The high remaining byte is folded in first. The empty tail does
not perform the multiplication for case 1. -/
def lastBytes (xs : List UInt8) : Nat → UInt64 → UInt64
  | 0, h => h
  | n + 1, h =>
    let byte := xs[n]?.getD 0
    let h := h ^^^ (byte.toUInt64 <<< UInt64.ofNat (8 * n))
    if n = 0 then h * multiplier else lastBytes xs n h

/-- Read complete little-endian words, then at most seven individual bytes. -/
def words (xs : List UInt8) (h : UInt64) : UInt64 :=
  if 8 ≤ xs.length then
    words (xs.drop 8) (mix h (UInt64.ofNat (Memory.natOfBytes (xs.take 8))))
  else lastBytes xs xs.length h
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-- The pure value of the shared runtime helper, with its seed explicit. -/
def hashBytes (xs : List UInt8) (seed : UInt64) : UInt64 :=
  let h := words xs (seed ^^^ (UInt64.ofNat xs.length * multiplier))
  scramble (scramble h * multiplier)

def data : Expr := .tempVariable t1 bytePointer
def stop : Expr := .tempVariable t2 bytePointer
def key : Expr := sizeTemp t4
def selector : Expr := sizeTemp t5

def lengthArg : Expr := .variable (cName "len") size
def bytesArg : Expr := .variable (cName "str") bytePointer
def seedArg : Expr := .variable (cName "init_value") size

def times (e : Expr) : Expr :=
  .binary .mul e (.constLong 0xc6a4a7935bd1e995 size) size

def flipped (e : Expr) : Expr :=
  .binary .xor e (.binary .shiftRight e (.constInt 47 signedIntType) size) size

def initHash : Expr := .binary .xor seedArg (times lengthArg) size

def endpoint : Expr :=
  let eight := Expr.constInt 8 signedIntType
  let width := Expr.binary .mul (.binary .div lengthArg eight size) eight size
  .binary .add data width bytePointer

def condition : Expr := .binary .notEqual data stop signedIntType

def blockStep : Statement :=
  .sequence (.setTemp t4 (.dereference (.cast data (.pointer size noAttr)) size)) <|
  .sequence (.setTemp t1 (.binary .add data (.constInt 8 signedIntType) bytePointer)) <|
  .sequence (.setTemp t4 (times key)) <|
  .sequence (.setTemp t4 (flipped key)) <|
  .sequence (.setTemp t4 (times key)) <|
  .sequence (.setTemp t3 (.binary .xor (sizeTemp t3) key size)) <|
  .setTemp t3 (times (sizeTemp t3))

def loop : Statement :=
  .loop (.sequence (.ifThenElse condition .skip .break) blockStep) .skip

def part (n : Nat) : Expr :=
  let p := Expr.binary .add data (.constInt (UInt32.ofNat n) signedIntType) bytePointer
  let byte := Expr.cast (.dereference p uint8Type) size
  if n = 0 then byte
  else .binary .shiftLeft byte (.constInt (UInt32.ofNat (8 * n)) signedIntType) size

def casesFrom : Nat → Statement
  | 0 => .skip
  | n + 1 =>
    .sequence (.setTemp t3 (.binary .xor (sizeTemp t3) (part n) size))
      (if n = 0 then .setTemp t3 (times (sizeTemp t3)) else casesFrom n)

def jump : Nat → Statement
  | 0 => .skip
  | n + 1 =>
    .ifThenElse (.binary .equal selector (.constInt (UInt32.ofNat (n + 1)) signedIntType)
      signedIntType) (casesFrom (n + 1)) (jump n)

def dispatch : Statement :=
  .sequence (.setTemp t5 (.binary .and lengthArg (.constInt 7 signedIntType) size)) (jump 7)

def finish : Statement :=
  .sequence (.setTemp t3 (flipped (sizeTemp t3))) <|
  .sequence (.setTemp t3 (times (sizeTemp t3))) <|
  .sequence (.setTemp t3 (flipped (sizeTemp t3))) <|
  .return (some (sizeTemp t3))

def function : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "len", size), (cName "str", bytePointer), (cName "init_value", size)]
  variables := []
  temporaries := [(t1, bytePointer), (t2, bytePointer), (t3, size), (t4, size), (t5, size)]
  body :=
    .sequence (.setTemp t3 initHash) <|
    .sequence (.setTemp t1 (.cast bytesArg bytePointer)) <|
    .sequence (.setTemp t2 endpoint) <|
    .sequence loop <| .sequence dispatch finish

end CertiLean.Tactic.Header.Inline.ByteHash
