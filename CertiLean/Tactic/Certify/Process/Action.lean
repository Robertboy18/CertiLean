/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Contract
public import CertiLean.Tactic.Certify.Process.Registered
public import CertiLean.Contract.Counted.Cover
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Source and C dispatch for process collectors
-/

@[expose] public section

namespace CertiLean.Source.Model.Process

open CertiLean.Runtime Nested

/-- The collector has three primitive child calls and reads completed
tasks. Every other operation uses the ordinary counted families. -/
inductive Action where
  | child (op : Op)
  | get
  deriving DecidableEq

namespace Action

/-- Exact source name at each site. -/
def name : Action → Lean.Name
  | .child op => (row op).name
  | .get => WaitOp.get.name

/-- The caller uses the existing own-get C spelling. -/
def symbol : Action → String
  | .child op => (row op).symbol
  | .get => WaitOp.get.symbol

/-- Every operation keeps its declared argument-erasure mask. -/
def dropped : Action → List Bool
  | .child op => (row op).dropped
  | .get => WaitOp.get.dropped

/-- All supplementary operations, including the one shared symbol. -/
def all : List Action := [.child .spawn, .child .takeStdin, .child .wait, .get]

/-- The finite list contains every operation. -/
theorem mem_all (action : Action) : action ∈ all := by
  cases action with
  | child op => cases op <;> decide
  | get => decide

/-- The real Lean name determines one operation. -/
theorem name_inj {a b : Action} (same : a.name = b.name) : a = b :=
  (by decide +kernel : ∀ a ∈ all, ∀ b ∈ all, a.name = b.name → a = b) a a.mem_all b b.mem_all same

/-- The emitted symbols also determine unique operations. -/
theorem symbol_inj {a b : Action} (same : a.symbol = b.symbol) : a = b :=
  (by decide +kernel : ∀ a ∈ all, ∀ b ∈ all, a.symbol = b.symbol → a = b) a a.mem_all b b.mem_all same

end Action

/-- A global union of the exact step relations, with the same scheduler
and answers for the process and the ordinary counted runtime. -/
def actions (cls : Classes) (slots : FixedTask.Slots) (gives : ForeignAnswers) : CallTable Action where
  name := Action.name
  symbol := Action.symbol
  dropped := Action.dropped
  Step
    | .child op => Step cls gives op
    | .get => FixedTask.scheduled slots gives
  name_inj := Action.name_inj

/-- The full table has object results and keeps the calling frame. -/
theorem actionFrame {cls : Classes} {slots : FixedTask.Slots} {gives : ForeignAnswers}
    {op vs s t r} (step : (actions cls slots gives).Step op vs s t r) :
    r.IsObject ∧ (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  cases op with
  | child op => exact frame (cls := cls) (gives := gives) (op := op) step
  | get => exact FixedTask.frame step

end CertiLean.Source.Model.Process

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)

/-- The declaration is independent of all scheduler and placement choices. -/
def callee : Action → Clight.Fundef
  | .child op => ForeignCalls.callee (row op)
  | .get => (Contract.WaitCall.entry .get).fundef

/-- All four wrappers return object words, even on IO errors. -/
def bindings : CheckedTable.Bindings Action where
  fundef op := some (callee op)
  resultScalar _ := none

/-- A different primitive contract can be supplied for every run, at
the same declarations and with the same source parameters. -/
def runtimeEntry (cls : Classes) (slots : Slots) (gives : ForeignAnswers) : Action → Contract.Entry
  | .child op => entry cls gives op
  | .get => FixedTask.scheduledEntry slots gives

/-- The prototype of each action agrees independently of the witness. -/
theorem runtimeEntry_fundef (cls : Classes) (slots : Slots) (gives : ForeignAnswers) (op : Action) :
    (runtimeEntry cls slots gives op).fundef = callee op := by
  cases op with
  | child op => cases op <;> rfl
  | get => rfl

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
