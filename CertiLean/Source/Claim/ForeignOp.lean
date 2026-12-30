/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.Source.Claim.CallTable
public import CertiLean.Source.Claim.ForeignCalls

/-! # The source steps of the foreign calls

`ForeignCall.Step gives` is the source step of a row: it has the answers of the declared result type that
the relation `gives` has. Six rows say more, from their C text (`ForeignCall.Narrow`): the environment,
the clock, the metadata of a file, the real path, modular multiplication and the cached word of an expression. The choice of the answer is local to a call, even
at the same arguments in the same state. `ForeignCall.table` is the table with one row, and `ForeignOp`
a row of `foreignCalls`. Each row is a table of its own, so a body asks only for what the rows that it
calls need.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

namespace Answer

/-- The environment lookup returns an option directly. -/
def environment : Option String → Answer
  | none => .tagged 0
  | some s => .node 1 [.text s] []

/-- The clock returns a successful IO result containing seconds and nanoseconds. -/
def clock (seconds nanos : Int) : Answer :=
  .node 0 [.node 0 [.integer seconds, .integer nanos] []] []

/-- The two times have one integer field and four scalar bytes each. File size
and link count precede the file type in the scalar area of the metadata. -/
def metadata (atime mtime : IO.FS.SystemTime) (size links : UInt64) (kind : UInt8) : Answer :=
  let time (t : IO.FS.SystemTime) : Answer :=
    .node 0 [.integer t.sec] ((Scalar.uint32 t.nsec).storedBytesLE?.getD [])
  .node 0 [.node 0 [time atime, time mtime]
    (((Scalar.uint64 size).storedBytesLE?.getD []) ++
      ((Scalar.uint64 links).storedBytesLE?.getD []) ++ [kind])] []

/-- An error about the first argument, a path. Error constructors 10 and 11 have a mandatory
filename. The other file errors have an optional filename or just a message. -/
def error (tag : Nat) (code : UInt32) (details : String) : Answer :=
  let bytes := (Scalar.uint32 code).storedBytesLE?.getD []
  .node 1 [if tag = 10 ∨ tag = 11 then .node tag [.argument 0, .text details] bytes
    else if tag = 0 ∨ 12 ≤ tag then .node tag [.node 1 [.argument 0] [], .text details] bytes
    else .node tag [.text details] bytes] []

end Answer

namespace ForeignCall

/-- The keys that `lean_io_getenv` looks up. Lean 4.37.0 io.cpp:994-1009 on Unix. -/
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

/-- The answers for a path with a NUL byte: an error that keeps the path (io.cpp:393-395). Any other
path has the answers `other`. -/
def OnPath (path : String) (other : Answer → Prop) (x : Answer) : Prop :=
  if path.contains '\x00' then x = .error 12 22 "string contains NUL bytes" else other x

/-- Read the first eight bytes of a constructor's scalar area as a little-endian
word. The area already starts after the object fields, which is the offset
computed by `lean_expr_data` in lean.h:3724. A shorter area has no word. -/
def firstWord (area : List UInt8) : Option Answer :=
  if area.length < 8 then none else
    let word := (area.take 8).foldr (fun byte n => byte.toNat + 256 * n) 0
    some (.scalar (.uint64 (UInt64.ofNat word)))

/-- Evaluate a modular product only at the C signature of `lean_uint64_mul_mod`. -/
def modularProduct : List Answer → Option Answer
  | [.scalar (.uint64 a), .scalar (.uint64 b), .scalar (.uint64 m)] =>
    some (.scalar (.uint64 (a.mulMod b m)))
  | _ => none

/-- Read the cached word only from an expression constructor. -/
def expressionData : List Answer → Option Answer
  | [.node _ _ area] => firstWord area
  | _ => none

/-- **What the C text says beyond the declared result type**, on the arguments that the call reads.
Input checks precede the system choice (io.cpp:393-395, 994-1009, 1043-1048, 1172-1176). The clock is
io.cpp:696-710. The wide product in lean.h:2376-2393 is reduced before narrowing to 64 bits.
At zero modulus the Lean operation also returns the wrapped product. The answer of every other row is any object of the type. -/
def Narrow (c : ForeignCall) (inputs : List Answer) (x : Answer) : Prop :=
  if c.name = ``IO.getEnv then ∀ key, inputs = [.text key] → x = .environment none ∨
    (validKey key = true ∧ ∃ value, x = .environment (some value))
  else if c.name = ``Std.Time.Timestamp.now then ∃ ticks : Int64,
    x = .clock (ticks.toInt.tdiv 1000000000) (ticks.toInt.tmod 1000000000)
  else if c.name = ``System.FilePath.metadata then ∀ path, inputs = [.text path] → OnPath path (fun x =>
    (∃ a m size links kind, kind ≤ (3 : UInt8) ∧ x = .metadata a m size links kind) ∨
      ∃ code details, 0 < code ∧ code ≤ 2147483647 ∧ x = .error (metadataTag code) code details) x
  else if c.name = ``IO.FS.realPath then ∀ path, inputs = [.text path] → OnPath path (fun x =>
    (∃ result, x = .node 0 [.text result] []) ∨ x = .error 11 2 "") x
  else if c.name = ``UInt64.mulMod then modularProduct inputs = some x
  else if c.name = ``Lean.Expr.data then expressionData inputs = some x
  else True

/-- **The source step of a row**, where the runtime can give the answers of `gives`. -/
def Step (c : ForeignCall) (gives : ForeignAnswers) : List Value → State → State → Value → Prop :=
  c.StepWith fun inputs x => gives.has c inputs x ∧ c.Narrow inputs x

/-- **The functions that end work of the event loop.** Each drops what the loop holds for it: a promise, whose task
gets the value `none` when nobody else has the promise, and a reference to the handle (uv/timer.cpp:201 and 227,
uv/signal.cpp:214 and 248, uv/tcp.cpp:322, 572 and 659, uv/udp.cpp:332). Closing a socket gives its promises an
error first. -/
def endsWork : List String :=
  ["lean_uv_timer_stop", "lean_uv_timer_cancel", "lean_uv_signal_stop", "lean_uv_signal_cancel",
    "lean_uv_tcp_cancel_recv", "lean_uv_tcp_cancel_accept", "lean_uv_tcp_close", "lean_uv_udp_cancel_recv"]

/-- The call reads the state of a task, gives an object to a new task or to the event loop, returns a task or a promise,
or ends work of the event loop. Another thread runs a task and gives a task or a promise its value, and the loop is one
more thread. So other threads act around the call (`CallFamily.concurrent`). -/
def concurrent (c : ForeignCall) : Bool :=
  c.visible.any ForeignParam.readsTask || c.visible.any ForeignParam.isGiven || c.result.any Shape.isPending ||
    endsWork.contains c.symbol

theorem concurrent_of_task {c : ForeignCall} (reads : c.visible.any ForeignParam.readsTask = true) :
    c.concurrent = true := by
  rw [concurrent, reads]
  rfl

theorem concurrent_of_given {c : ForeignCall} (given : c.visible.any ForeignParam.isGiven = true) :
    c.concurrent = true := by
  rw [concurrent, given, Bool.or_true]
  rfl

/-- The table with this row alone. -/
def table (c : ForeignCall) (gives : ForeignAnswers) : CallTable Unit :=
  ⟨fun _ => c.name, fun _ => c.symbol, fun _ => c.dropped, fun _ => c.Step gives, fun _ => rfl⟩

end ForeignCall

/-- A row of the table. -/
def ForeignOp : Type := {c : ForeignCall // c ∈ foreignCalls}

namespace ForeignOp

/-- All rows, in the order of the table. -/
def all : List ForeignOp := foreignCalls.attach

/-- Every row is in the list. -/
theorem mem_all (op : ForeignOp) : op ∈ all := List.mem_attach _ op

/-- A check of all rows holds of each. -/
theorem check {p : ForeignCall → Bool} (all : foreignCalls.all p = true) (op : ForeignOp) :
    p op.1 = true :=
  List.all_eq_true.mp all _ op.2

section Names

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The names of the rows are distinct. -/
theorem names_nodup : (foreignCalls.map (·.name)).Nodup := by
  decide +kernel

/-- Two rows of a list with distinct names are equal when their names are. -/
private theorem eq_of_name_eq : ∀ {l : List ForeignCall}, (l.map (·.name)).Nodup →
    ∀ {x y : ForeignCall}, x ∈ l → y ∈ l → x.name = y.name → x = y
  | z :: l, distinct, x, y, hx, hy, same => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]
    · exact absurd (hx ▸ same ▸ List.mem_map_of_mem hy) distinct.1
    · exact absurd (hy ▸ same.symm ▸ List.mem_map_of_mem hx) distinct.1
    · exact eq_of_name_eq distinct.2 hx hy same

/-- **The Lean name of a row determines it.** -/
theorem row_eq {x y : ForeignOp} (same : x.1.name = y.1.name) : x = y :=
  Subtype.ext (eq_of_name_eq names_nodup x.2 y.2 same)

instance : DecidableEq ForeignOp := fun x y =>
  decidable_of_iff (x.1.name = y.1.name) ⟨row_eq, fun same => by rw [same]⟩

end Names

end ForeignOp

end CertiLean.Source.Model
