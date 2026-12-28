/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Return
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Process operations at the Lean 4.37 boundary

The real implementations are in src/runtime/uv/process.cpp, lines 103–137,
188–215, 312–411 and 488–493. The embedded NUL case uses io.cpp:393–395.
Each launch and wait has its own choice of supplied answers, using only the
heap effects described here. The event loop, process descriptors, OS state,
stream contents and finalizer timing are outside the Lean heap.
-/

@[expose] public section

namespace CertiLean.Source.Model.Process

open CertiLean.Runtime Nested

/-- The three genuine opaque entry points at the child-process boundary. -/
inductive Op where
  | spawn
  | takeStdin
  | wait
  deriving DecidableEq

/-- The layout of all fields, including inherited environment and setsid. -/
def spawnShape : Shape := foreign_shape% IO.Process.SpawnArgs

/-- A piped descriptor is the parent end. The other modes return boxed unit. -/
def endpoint : Shape := .either (.external false) (.nullary 0)

/-- The fourth field of a live child is its process handle. -/
def child : Shape := .node 0 [endpoint, endpoint, endpoint, .external false] []

/-- IO results have one field in either arm. -/
def io (result : Shape) : Shape :=
  .either (.node 0 [result] []) (.node 1 [Shape.ioError] [])

/-- The erased world and the ownership of the visible parameters follow
Init/System/IO.lean. The child type depends on the three stdio modes. -/
def row : Op → ForeignCall
  | .spawn => ⟨``IO.Process.spawn, "lean_io_process_spawn", [.owned spawnShape, .erased], io child⟩
  | .takeStdin => ⟨``IO.Process.Child.takeStdin, "lean_io_process_child_take_stdin",
      [.borrowed (foreign_shape% IO.Process.StdioConfig), .owned child, .erased],
      io (.node 0 [endpoint, child] [])⟩
  | .wait => ⟨``IO.Process.Child.wait, "lean_io_process_child_wait",
      [.borrowed (foreign_shape% IO.Process.StdioConfig), .borrowed child, .erased],
      io (.small UInt32.size)⟩

mutual

/-- Visit the string leaves in field order. SpawnArgs stores cmd, arguments,
working directory and environment in exactly the order used by find_nul. -/
def texts : Answer → List (List Field × String)
  | .text text => [([], text)]
  | .node _ fields _ => fieldsOf .ctor 0 fields
  | .array _ items => fieldsOf .array 0 items
  | _ => []

/-- Record the real slot of each nested string even when earlier slots
contain no strings or the same reference. -/
def fieldsOf (kind : Nat → Field) (i : Nat) : List Answer → List (List Field × String)
  | [] => []
  | x :: xs =>
      (texts x).map (fun pair => (kind i :: pair.1, pair.2)) ++ fieldsOf kind (i + 1) xs

end

/-- The earliest offending argument, before the system is asked to launch. -/
def firstNul (input : Answer) : Option (List Field) :=
  ((texts input).find? fun pair => pair.2.contains '\x00').map Prod.fst

/-- File handles and the process handle have distinct plain classes.
Neither finalizer releases a Lean object, even if process reaping is pending. -/
structure Classes where
  file : Nat
  process : Nat
  different : file ≠ process
  closes : PlainClass file
  drops : PlainClass process

/-- A freshly opened end is returned only in mode zero (piped). -/
def parentEnd (cls : Classes) (mode : UInt8) : Answer :=
  if mode = 0 then .external cls.file false else .tagged 0

/-- The three mode bytes govern all three returned fields independently. -/
def spawned (cls : Classes) (stdin stdout stderr : UInt8) : Answer :=
  .node 0 [.node 0 [parentEnd cls stdin, parentEnd cls stdout, parentEnd cls stderr,
    .external cls.process false] []] []

/-- A successful launch reflects the input mode bytes. Errors may arise
while setting up descriptors or environment, or later at uv_spawn. A file
error can retain cmd or the working directory (mk_spawn_error). -/
def Reply (cls : Classes) (input : Answer) (x : Result) : Prop :=
  match firstNul input with
  | some path => x = ⟨[path], .error 12 22 "string contains NUL bytes"⟩
  | none =>
    (∃ stdin stdout stderr rest flags,
      input = .node 0 (.node 0 [] [stdin, stdout, stderr] :: rest) flags ∧
      x = ⟨[], spawned cls stdin stdout stderr⟩) ∨
    (∃ err, Shape.ioError.Has [] err ∧ x = ⟨[], .node 1 [err] []⟩) ∨
    ∃ path code details, (path = [.ctor 1] ∨ path = [.ctor 3, .ctor 0]) ∧
      0 < code ∧ code ≤ (2147483647 : UInt32) ∧
      x = ⟨[path], .error (ForeignCall.metadataTag code) code details⟩ ∧ x.output.kept = [0]

/-- Four retained fields, each obtained before the old child is released.
The result consists of the old stdin and a new child with null stdin. -/
def extracted : Result :=
  ⟨[[.ctor 0], [.ctor 1], [.ctor 2], [.ctor 3]],
    .node 0 [.node 0 [.argument 0, .node 0 [.tagged 0, .argument 1,
      .argument 2, .argument 3] []] []] []⟩

/-- On the event-loop thread a still-running process gives this error.
Otherwise the status is the UInt32 supplied under the process mutex. -/
def waitError : Answer :=
  .node 1 [.node 18 [.text "cannot wait for a child process on the event loop thread"] []] []

/-- The supplied answers may distinguish the full spawn argument and the
process class. A step of wait has no global assumption of a unique response.
Taking stdin is an unconditional C-side rearrangement on a valid child. -/
def Allows (cls : Classes) (gives : ForeignAnswers) (op : Op)
    (input : Answer) (x : Result) : Prop :=
  match op with
  | .spawn => gives.has (row .spawn) [input] x.output ∧ Reply cls input x
  | .takeStdin => input = .tagged 0 ∧ x = extracted
  | .wait => input = .external cls.process false ∧ gives.has (row .wait) [input] x.output ∧
      (x = ⟨[], waitError⟩ ∨ ∃ status : UInt32, x = ⟨[], .node 0 [.tagged status.toNat] []⟩)

/-- wait borrows the process object in field three. The other two child
operations inspect only their root and the fields selected in the result. -/
def Reads (s : State) (root : Value) (input : Answer) : Op → Prop
  | .spawn => spawnShape.Has [] input ∧ input.At s root
  | .wait => ∃ handle, Project s root [.ctor 3] handle ∧
      ForeignParam.Reads s (.handle false) handle input
  | .takeStdin => True

/-- The configuration is a real C argument to the child methods, but is
unused inside both implementations. The world is erased in all three. -/
def Args (op : Op) (vs : List Value) (root : Value) : Prop :=
  match op with
  | .spawn => ∃ world, vs = [root, world]
  | .takeStdin | .wait => ∃ cfg world, vs = [cfg, root, world]

/-- The operation chosen by a source let, including its alias and ownership effects. -/
def Step (cls : Classes) (gives : ForeignAnswers) (op : Op) (vs : List Value)
    (s t : State) (result : Value) : Prop :=
  ∃ root input x, Args op vs root ∧ Allows cls gives op input x ∧ Reads s root input op ∧
    x.Step (op != .wait) root s t result

/-- The source names are those of the declarations in Init.System.IO. -/
def table (cls : Classes) (gives : ForeignAnswers) : CallTable Op where
  name op := (row op).name
  symbol op := (row op).symbol
  dropped op := (row op).dropped
  Step := Step cls gives
  name_inj := by
    intro left right
    cases left <;> cases right <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide +kernel)

/-- The process calls preserve locals and have no effects on the source
heap outside the checked heap operations. -/
theorem frame {cls : Classes} {gives : ForeignAnswers} {op vs s t r}
    (step : (table cls gives).Step op vs s t r) :
    r.IsObject ∧ (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  obtain ⟨_, _, _, _, _, _, run⟩ := step
  exact run.frame

end CertiLean.Source.Model.Process
