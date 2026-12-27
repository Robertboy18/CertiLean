/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean

import all CertiLean

/-!
# Retrying HTTP requests

A single policy is used by a search and a fold. The first theorem checks a batch in Lean.
The compiler certificates for the search and fold compare the compiler's intermediate
code with its C. For the policy itself, we can go further and prove a property of the C
function for every input in an interval.
-/

@[expose] public section

namespace CertiLean.Examples.Http

/-- Retry rate-limited requests and server errors. -/
def retryable (status : UInt16) : Bool :=
  status == 429 || (500 ≤ status && status < 600)

/-- Locate the first failure to retry. -/
def firstRetry (codes : List UInt16) : Option UInt16 :=
  codes.find? retryable

/-- Count the requests to retry in a single pass. -/
def retryCount (codes : List UInt16) : Nat :=
  codes.foldl (fun n code => if retryable code then n + 1 else n) 0

/-- Both the first retry and the total count are checked on this batch. -/
theorem retryBatch :
    let codes : List UInt16 := [200, 503, 404, 429, 600]
    firstRetry codes = some 503 ∧ retryCount codes = 2 := by
  certified_decide

/-- The source policy retries all server errors. -/
theorem retryServerError (status : UInt16) (lo : 500 ≤ status) (hi : status < 600) :
    retryable status = true := by
  simp [retryable, lo, hi]

certilean retryable
certilean firstRetry
certilean retryCount

open CertiLean.EndToEnd

/-- The emitted function returns true for the rate-limit response code. -/
theorem retry429 : Returns retryable.certified.program retryable.certified.function
    [.uint16 429] (.uint8 1) := by
  certified_run

/-- Transfer the interval theorem to a return claim for the compiled policy. -/
theorem retryServerErrorC (status : UInt16) (lo : 500 ≤ status) (hi : status < 600) :
    Returns retryable.certified.program retryable.certified.function
      [.uint16 status] (.uint8 1) := by
  certified_run
  rw [retryServerError status lo hi]
  rfl

#assert_axioms retryBatch retryServerError retry429 retryServerErrorC
#assert_axioms firstRetry.certified.refines retryCount.certified.refines

end CertiLean.Examples.Http
