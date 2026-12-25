/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Built.Graph
import CertiLeanCertify.Takes

namespace CertiLeanTest.Certify.OpaqueGraph

open Lean CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- Every old graph remains in the caller domain. A finished task can point
back to one of its objects, and the next object can share that task. -/
example {codes : Name → Value} {start s : CertiLean.Runtime.State}
    (graph : HeapGraph codes start s) {v} (value : GraphValue s v) :
    HeapGraph.Extended codes start
      ((s.allocate (opaqueObject .stuck .task (.task (.finished v)))).1.allocate
        (opaqueObject .uncounted .promise (.promise s.next))).1 :=
  .promise (.finished graph.extended value (.inr rfl))
    (CertiLean.Runtime.Heap.insert_self _ _ _) (.inl rfl)

/-- An ordinary positive count cannot be used to release an external object. -/
example (cls data : Nat) : ¬ (opaqueObject (.singleThreaded 1) .external
    (.external cls data)).Released true true true true true := by
  simp [CertiLean.Runtime.HeapObject.Released, opaqueObject, CertiLean.Runtime.Payload.Cascades,
    CertiLean.Runtime.Payload.ScalarOf, CertiLean.Runtime.Payload.elements?]

opaque packaged : NonemptyType.{0} := ⟨Nat, inferInstance⟩

def hidden (_ : packaged.type) : Unit := ()
def visible (_ : packaged.type) (_ : Task Nat) : Unit := ()

opaque indexed (_ : Type) : NonemptyType.{0} := ⟨Nat, inferInstance⟩

def indexedHidden (α : Type) (_ : (indexed α).type) : Unit := ()
def indexedVisible (_ : (indexed (Task Nat)).type) : Unit := ()

def Branch : List Type → Type
  | [] => Nat
  | α :: _ => α → Nat

def TaskBranch : List Type → Type
  | [] => Nat
  | _ :: _ => Task Nat

def branches (xs : List Type) (_ : Branch xs) : Unit := ()
def taskBranches (xs : List Type) (_ : TaskBranch xs) : Unit := ()

run_meta do
  if ← graphArguments ``hidden then throwError "ordinary graphs cannot place opaque inputs"
  unless ← extendedGraphArguments ``hidden do throwError "missing opaque layout"
  if ← extendedGraphArguments ``visible then throwError "a visible task was overlooked"

  for name in [``indexedHidden, ``branches] do
    if ← graphArguments name then throwError "unexpected ordinary graph for {name}"
    unless ← extendedGraphArguments name do throwError "missing argument coverage for {name}"
  for name in [``indexedVisible, ``taskBranches] do
    if ← extendedGraphArguments name then throwError "overlooked task for {name}"

end CertiLeanTest.Certify.OpaqueGraph
