/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.Task.Wrapper
public import CertiLean.Tactic.Certify.Task.Graph
public import CertiLean.Tactic.Certify.Task.Schedule

/-!
# Pure task starts in the inline registry

The task manager takes the work. A synchronous successor requires a
predecessor without a value. The calling thread creates a pending task.
Other threads may already finish it before the call returns (`Start.follows`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

/-- The three task wrappers implement the registered foreign steps for
the calling thread. Only the scheduler entry and the priority decrement
use runtime contracts. -/
@[inline_family all source]
theorem refines (k : Start) : Refines k.step tied k.code where
  run := by
    intro program within ids runtime ghost entry route data contracts vs s t r step
    exact run within data.isScalar contracts step
  foreign := by rcases k with _ | (_ | _) <;> decide +kernel
  covered := Example.covered k

end Task.Start
end CertiLean.Tactic.Header.Inline
