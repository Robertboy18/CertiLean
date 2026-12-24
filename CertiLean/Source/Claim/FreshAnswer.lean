/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.NumberCall
import CertiLean.Source.Claim.NameCall
import Std.Time.DateTime.Timestamp

/-! # System answers with explicit ownership of the path

An answer specifies the entire returned tree, including constructor tags and scalar bytes.
Children are built before their parent. Only the input string can be shared with the old heap,
after a reference has been taken.
The choice of answer is local to a call, even at identical arguments and source states.
-/

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- Trees with up to two object fields per constructor. -/
inductive FreshAnswer where
  | argument
  | tagged (n : Nat)
  | integer (i : Int)
  | text (s : String)
  | unary (tag : Nat) (x : FreshAnswer) (bytes : List UInt8 := [])
  | binary (tag : Nat) (x y : FreshAnswer) (bytes : List UInt8 := [])

namespace FreshAnswer

/-- Sizes and tags fit the LP64 allocation functions. -/
def Fits : FreshAnswer → Prop
  | .argument => True
  | .tagged n => n < smallNatBound RuntimeLimits.lean64
  | .integer _ => True
  | .text s => 32 + (s.utf8ByteSize + 1) < UInt64.size
  | .unary tag x bytes =>
    tag ≤ RuntimeLimits.lean64.maxCtorTag ∧ bytes.length < RuntimeLimits.lean64.maxCtorScalarBytes ∧
      x.Fits
  | .binary tag x y bytes =>
    tag ≤ RuntimeLimits.lean64.maxCtorTag ∧ bytes.length < RuntimeLimits.lean64.maxCtorScalarBytes ∧
      x.Fits ∧ y.Fits

/-- A fresh record owns one reference to each of its children. -/
def record (tag : Nat) (fields : List Value) (bytes : List UInt8) : HeapObject :=
  ⟨⟨.singleThreaded 1, tag, fields.length⟩, .constructor fields [] bytes⟩

/-- Allocate precisely the nodes of the answer, in field order. -/
def run : FreshAnswer → Value → State → State × Value
  | .argument, arg, s => (s, arg)
  | .tagged n, _, s => (s, .tagged n)
  | .integer i, _, s => if IntSmall i then (s, .tagged (intPayload i)) else s.allocate (intObject i)
  | .text x, _, s => s.allocate (.initialString x)
  | .unary tag x bytes, arg, s =>
    let (t, a) := x.run arg s
    t.allocate (record tag [a] bytes)
  | .binary tag x y bytes, arg, s =>
    let (t, a) := x.run arg s
    let (u, b) := y.run arg t
    u.allocate (record tag [a, b] bytes)

/-- The environment lookup returns an option directly. -/
def environment : Option String → FreshAnswer
  | none => .tagged 0
  | some s => .unary 1 (.text s)

/-- The clock returns a successful IO result containing seconds and nanoseconds. -/
def clock (seconds nanos : Int) : FreshAnswer :=
  .unary 0 (.binary 0 (.integer seconds) (.integer nanos))

/-- The two times have one integer field and four scalar bytes each. File size
and link count precede the file type in the scalar area of the metadata. -/
def metadata (atime mtime : IO.FS.SystemTime) (size links : UInt64) (kind : UInt8) : FreshAnswer :=
  let time (t : IO.FS.SystemTime) : FreshAnswer :=
    .unary 0 (.integer t.sec) ((Scalar.uint32 t.nsec).storedBytesLE?.getD [])
  .unary 0 (.binary 0 (time atime) (time mtime)
    (((Scalar.uint64 size).storedBytesLE?.getD []) ++
      ((Scalar.uint64 links).storedBytesLE?.getD []) ++ [kind]))

/-- Error constructors 10 and 11 have a mandatory filename. The other file errors
have an optional filename or just a message. -/
def error (tag : Nat) (code : UInt32) (details : String) : FreshAnswer :=
  let bytes := (Scalar.uint32 code).storedBytesLE?.getD []
  .unary 1 (if tag = 10 ∨ tag = 11 then .binary tag .argument (.text details) bytes
    else if tag = 0 ∨ 12 ≤ tag then .binary tag (.unary 1 .argument) (.text details) bytes
    else .unary tag (.text details) bytes)

/-- Whether a returned tree contains the supplied path. -/
def retains : FreshAnswer → Bool
  | .argument => true
  | .unary _ x _ => x.retains
  | .binary _ x y _ => x.retains || y.retains
  | _ => false

end FreshAnswer

/-- Calls returning a fresh tree, possibly with a retained filename. -/
inductive AnswerOp where
  | getenv
  | now
  | metadata
  | realpath
  deriving DecidableEq

namespace AnswerOp

def all : List AnswerOp := [.getenv, .now, .metadata, .realpath]

theorem mem_all (op : AnswerOp) : op ∈ all := by cases op <;> decide

def name : AnswerOp → Lean.Name
  | .getenv => ``IO.getEnv
  | .metadata => ``System.FilePath.metadata
  | .realpath => ``IO.FS.realPath
  | .now => ``Std.Time.Timestamp.now

def symbol : AnswerOp → String
  | .getenv => "lean_io_getenv"
  | .metadata => "lean_io_metadata"
  | .realpath => "lean_io_realpath"
  | .now => "lean_get_current_time"

/-- All four operations erase the world argument. -/
def dropped : AnswerOp → List Bool
  | .getenv | .metadata | .realpath => [false, true]
  | .now => [true]

/-- Lean 4.37.0 io.cpp:994-1009 on Unix. -/
def validKey (text : String) : Bool :=
  !text.isEmpty && !text.contains '=' && !text.contains '\x00'

/-- Linux x86-64 errno numbers for the libuv cases in Lean 4.37.0
io.cpp:264-386. The fallback is otherError. Only negative stat returns
reach the decoder, with their negation stored as the code. -/
def metadataTag (code : UInt32) : Nat :=
  match code.toNat with
  | 17 | 106 => 0
  | 16 | 26 | 98 => 2
  | 32 | 100 | 104 => 3
  | 18 | 19 | 29 | 34 | 38 | 92 | 95 | 97 | 99 => 4
  | 5 => 5
  | 39 => 6
  | 25 => 7
  | 71 | 91 | 93 => 8
  | 110 => 9
  | 4 => 10
  | 2 => 11
  | 8 | 9 | 22 | 36 | 40 | 84 | 88 | 89 | 107 => 12
  | 1 | 13 | 27 | 30 | 103 => 13
  | 7 | 11 | 12 | 23 | 24 | 28 | 31 | 90 | 105 => 14
  | 20 | 21 => 15
  | 3 | 6 | 61 | 101 | 111 | 113 => 16
  | _ => 1

/-- Input checks precede the system choice (io.cpp:393-395, 1043-1048,
1172-1176). The error tag determines whether the tree retains the path. -/
def Allowed : AnswerOp → String → FreshAnswer → Prop
  | .getenv, text, x => x = .environment none ∨
      (validKey text = true ∧ ∃ value, x = .environment (some value))
  | .now, _, x => ∃ ticks : Int64, x = .clock (ticks.toInt.tdiv 1000000000)
      (ticks.toInt.tmod 1000000000)
  | .metadata, text, x =>
    if text.contains '\x00' then x = .error 12 22 "string contains NUL bytes"
    else (∃ a m size links kind, kind ≤ (3 : UInt8) ∧ x = .metadata a m size links kind) ∨
      (∃ code details, 0 < code ∧ code ≤ 2147483647 ∧ x = .error (metadataTag code) code details)
  | .realpath, text, x =>
    if text.contains '\x00' then x = .error 12 22 "string contains NUL bytes"
    else (∃ result, x = .unary 0 (.text result)) ∨ x = .error 11 2 ""

/-- Calls other than the clock receive a string before the erased world. -/
def Args (op : AnswerOp) (vs : List Value) (s : State) (arg : Value) (text : String) : Prop :=
  if op = .now then (∃ world, vs = [world]) ∧ arg = .tagged 0
  else ∃ world, vs = [arg, world] ∧ StringAt s text arg

/-- The source takes one reference when the error retains the path. Only realPath
consumes its argument. -/
def Step (op : AnswerOp) (vs : List Value) (s t : State) (r : Value) : Prop :=
  ∃ arg x u v text, op.Args vs s arg text ∧ op.Allowed text x ∧ x.Fits ∧
    (if x.retains then Increment arg 1 true false s u else u = s) ∧
    (if op = .realpath then SynchronousRelease [arg] u [] v else v = u) ∧
    x.run arg v = (t, r)

def table : CallTable AnswerOp :=
  ⟨name, symbol, dropped, Step, by intro a b h; cases a <;> cases b <;> first | rfl | contradiction⟩

/-- Absence is always possible. Exactly valid keys can also yield a present empty value. -/
theorem choices {s : State} {v world : Value} {text : String} (key : StringAt s text v) :
    Step .getenv [v, world] s s (.tagged 0) ∧
    (Step .getenv [v, world] s ((FreshAnswer.environment (some "")).run v s).1 (.heap (s.next + 1)) ↔
      validKey text = true) := by
  refine ⟨⟨v, .tagged 0, s, s, text, ⟨world, rfl, key⟩, Or.inl rfl,
    by unfold FreshAnswer.Fits; decide, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨arg, x, u, t, input, args, allowed, _, _, _, result⟩
    obtain ⟨_, eq, held⟩ := args
    cases eq
    rcases allowed with absent | ⟨valid, _⟩
    · subst x
      cases result
    · exact (key.unique held).symm ▸ valid
  · intro valid
    exact ⟨v, .environment (some ""), s, s, text, ⟨world, rfl, key⟩, Or.inr ⟨valid, "", rfl⟩,
      by simp [FreshAnswer.environment, FreshAnswer.Fits]; decide, rfl, rfl, rfl⟩

end AnswerOp
end CertiLean.Source.Model
