/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.CountedRoute
import CertiLeanTest.Certify.EarlierDecision

/-!
# Calls of the tables of standard externs on the counted route

A module of the counted route may call the operations of the `Array` table, the reads of byte arrays,
the exported `Nat` functions and the exact quotients beside its reference-count steps, `cases`,
joins, in-place stores, partial applications and calls. Its claims have the switch
`externs = .tables gives`, for every relation `gives` between the foreign calls and their answers: the
source model has the calls of the tables (`Primitives.withTables`) and the runtime their contracts
(`Concrete.Runtime.externBase`).

* `headFrom` reads an array and puts the entry in the cell of a list;
* `longer` measures the strings of a list and drops the short ones;
* `gcds` calls the exported `Nat.gcd` between the reset and the reuse of a cell;
* `quotients` divides exactly;
* `byteFrom` reads a byte array;
* `allFrom` calls itself and reads an array in the body of a join point;
* `readLater` builds a closure whose body reads an array;
* `pushHead` pushes on an array, and `fill` stores lists in an array of lists, pushes and pops: the
  array may have any number of references, and the element that a store gives up is any object.

`f.certified.externs_ready` states what such a claim asks of the program (`ExternsReady`), proved for
each of these programs. A module without a call of a table has its claim at `externs = .none`, whose
source model has no such calls (`CertiLeanTest.Certify.CountedRoute`).

The read-only switches reject `pushByte`. The writer configuration certifies `pushBelow`.
-/

namespace CertiLeanTest.Certify.CountedTables

open Lean
open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (ExternsReady)

/-- Puts the entry of `xs` at `i` in place of the head of a list. -/
def headFrom (xs : Array Nat) (i : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if h : i < xs.size then xs[i] :: ys else y :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headFrom

example := (headFrom.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ (.tables gives) (asked := Contract.registry))

/-- The program of `headFrom` defines the reads as their contracts describe them. -/
example (gives : Source.Model.ForeignAnswers) :
    ∃ need base inputs, ExternsReady gives need headFrom.certified.program base inputs :=
  ⟨_, _, _, headFrom.certified.externs_ready gives _ (.least _ _ _)⟩

/-- A relation between the foreign calls and their answers asks nothing of a caller: there is one. -/
example : Nonempty Source.Model.ForeignAnswers := ⟨.none⟩

/-- The claim of `headFrom` behind a condition on the answers. The report has to name the condition. -/
theorem restricted : type_of% (fun (gives : Source.Model.ForeignAnswers)
    (_ : ∀ c inputs x, ¬ gives.has c inputs x) => headFrom.certified.refines gives) :=
  fun gives _ => headFrom.certified.refines gives

/-- `headFrom` at every reached memory: no premise on the arguments. -/
example (gives : Source.Model.ForeignAnswers) : ∃ runtime projectionIds model view,
    CountedReachedRuns headFrom.certified.program runtime projectionIds model view
      headFrom.certified.function headFrom.certified.declaration headFrom.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, headFrom.certified.refines_reached gives _ (.least _ _ _)⟩

/-- Keeps the strings of more than `n` bytes. -/
def longer (n : Nat) : List String → List String
  | [] => []
  | s :: rest => if n < s.utf8ByteSize then s :: longer n rest else longer n rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean longer

example := (longer.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

/-- Every element replaced by its greatest common divisor with `d`. -/
def gcds (d : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => Nat.gcd d y :: gcds d ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcds

example := (gcds.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives))

/-- Divides the head by `d` when that is exact. -/
def quotients (d : Nat) (x : List Nat) : List Nat :=
  match x with
  | [] => []
  | y :: ys => if h : d ∣ y then Nat.divExact y d h :: ys else ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean quotients

example := (quotients.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- Puts the byte of `b` at `i` in place of the head of a list. -/
def byteFrom (b : ByteArray) (i : Nat) (x : List UInt8) : List UInt8 :=
  match x with
  | [] => []
  | y :: ys => if h : i < b.size then b[i] :: ys else y :: ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byteFrom

example := (byteFrom.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

/-- The entries of `xs` at the numbers of a list, `d` where there is none. -/
def allFrom (xs : Array Nat) (d : Nat) (x acc : List Nat) : List Nat :=
  match x with
  | [] => acc
  | y :: ys => allFrom xs d ys ((if h : y < xs.size then xs[y] else d) :: acc)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allFrom

example := (allFrom.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

/-- A closure that reads the array later, at the head of a list. -/
def readLater (xs : Array Nat) (x : List Nat) : Nat → Nat :=
  match x with
  | [] => fun i => i
  | y :: _ => fun i => if h : i < xs.size then xs[i] else y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readLater

/-- Pushes the head of a list on an array after a read of its size. The array may have other
references; the push then copies it. -/
def pushHead (xs : Array Nat) (x : List Nat) : Array Nat :=
  match x with
  | [] => xs
  | y :: _ => if xs.size < y then xs.push y else xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushHead

/-- A push may release the old array, so the claim has the switches `drops` and `writes` too. -/
example := (pushHead.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := true, writes := true }
    _ _ _ _ _ (.tables gives) (asked := Contract.registry))

/-- `pushHead` at every reached memory: no premise on the arguments. -/
example (gives : Source.Model.ForeignAnswers) : ∃ runtime projectionIds model view,
    CountedReachedRuns pushHead.certified.program runtime projectionIds model view
      pushHead.certified.function pushHead.certified.declaration pushHead.certified.code
      (fun _ _ => True) :=
  ⟨_, _, _, _, pushHead.certified.refines_reached gives _ (.least _ _ _)⟩

/-- Stores the numbers of a list at the places below the size, in an array of lists: the element that
a store gives up is a list, which the runtime may release. -/
def fill (xs : Array (List Nat)) (i : Nat) (x : List Nat) : Array (List Nat) :=
  match x with
  | [] => xs.pop
  | y :: ys => if h : i < xs.size then fill (xs.set i [y] h) (i + 1) ys else xs.push ys

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fill

example := (fill.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-! ## Byte array writes -/

/-- Pushes the head of a list on a byte array after a read of its size. -/
def pushByte (b : ByteArray) (x : List UInt8) : ByteArray :=
  match x with
  | [] => b
  | y :: _ => if b.size < y.toNat then b.push y else b

/--
info: the counted route has no refinement for the calls of lean_byte_array_push beside calls of the
tables of standard externs
-/
#guard_msgs (whitespace := lax) in
#eval show Elab.Term.TermElabM Unit from do
  let .ok recording ← (CertiLean.Tactic.Certify.recordDeclaration ``pushByte).run
    | throwError "missing recording"
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | throwError "missing evaluation"
  let some reason := CertiLean.Tactic.Certify.CountedRoute.undefinedReason? evaluation
    { drops := true, closures := false, tags := true, scalars := false, arrays := false, bytes := true }
    | throwError "the read-only switches accepted a push"
  logInfo reason

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.CountedTables.pushByte (witness cases [leaf, value (hole)], without node checks): let _x.4 := ByteArray.size b.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pushByte

/-- info: CertiLeanTest.Certify.CountedTables.pushByte is a candidate -/
#guard_msgs in
#eval CertiLeanTest.Certify.CountedRoute.candidateText ``pushByte

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushByte

example := (pushByte.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

/-- Use a separate size limit so the push tests only the byte table and comparison. -/
def pushBelow (b : ByteArray) (x : List UInt8) (limit : Nat) : ByteArray :=
  match x with
  | [] => b
  | y :: _ => if b.size < limit then b.push y else b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pushBelow

example := (pushBelow.certified.refines : ∀ gives, HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives)
  (asked := Contract.registry))

/-! ## Reports -/

/-- The runtime scope that the report states for a claim of the counted route with calls of the
tables. -/
def tablesScope : String :=
  "every runtime with the data layers of the generated main (EndToEnd.RouteRuntime) that has some \
    outcome of each call in the assumed contracts of the comparisons of numbers, of the exported Nat runtime functions, of the exact \
    quotients of Nat and Int, of the slow path of Int.natAbs, of the writes of arrays with any \
    number of references, of the reads of byte arrays including lean_byte_array_get, of \
    lean_mk_empty_byte_array, lean_byte_array_push and lean_byte_array_copy_slice, of lean_sarray_size, \
    lean_float_array_size, lean_float_array_fget and lean_float_array_uget, of the number table (conversions between \
    numbers and words, trailing-zero counts, hashes), of the exported functions on floats, of the \
    comparison of names, of the hash of strings, of IPv4 and IPv6 parsing and rendering, of panicCore, \
      of mark propagation on unmarked arrays, \
      of string construction, writes, UTF-8 conversion, comparisons and position tests, \
      of thunk, reference and finished task allocation, of the reads and writes of references, of \
      IO.Promise.resolve and IO.Promise.result?, of the calls that wait for a task (Task.get, IO.wait, \
      IO.waitAny, IO.Option.getOrBlock!), of the external helpers for unboxing \
      UInt64, USize, Float and Float32, and of the foreign calls of files, processes, sockets, locks, \
      the event loop, the environment and the clock, and those that start, cancel or inspect a task or \
      make a promise, on Linux x86-64 \
      (Source.Model.foreignCalls, with the POSIX rules for keys and paths and the error numbers of \
      Linux; an answer is a value of the declared result type: a scalar, an immediate object, a new \
      task without a value, a new promise or a tree of new objects with one reference each, where a \
      string can be an argument of the call and a handle has its class and an unnamed C++ object; for \
      each answer in the relation of the claim the runtime needs some call that returns it, in any \
      order of the allocations, from every memory where the model has a call with these inputs and \
      this answer (Contract.includesOf_foreign_iff), and where other threads act some call for each \
      interleaving of the claim (Contract.includesOf_beside_iff); which answers the system gives is not modeled; \
      the last release of a task, a promise or an event-loop handle has no step in the source model, \
      except that of a finished task in Task.get and IO.wait, so the claim says nothing about a run with \
      one)"

/-- What the scope of a claim for every relation of answers says of the runs with a foreign call. -/
def answersScope : String :=
  "; the claim holds for every relation between a foreign call and its answers: it covers the runs in \
    which each foreign call returns a value of its declared result type and changes nothing else that \
    Lean code reads, with the same answers in the Clight run, and it says nothing about the other runs; \
    it holds for every interleaving with other threads: at a read or write of a reference, at a call on a \
    promise, at one that waits for a task or reads its state, and at one that starts a task, returns a \
    promise or ends work of the event loop, other threads can change shared counts, references, tasks and \
    thunks, free shared objects and add new ones (Source.Model.Change), with the same changes in the Clight \
    run; a function that reaches no such call has no step of another thread, and what a started task \
    computes is no part of the claim"

run_meta do
  let env ← getEnv
  let premises := ((CertiLeanCertify.claimReport env ``pushBelow.certified.refines).1).getD #[]
  let reads := ((CertiLeanCertify.claimReport env ``byteFrom.certified.refines).1).getD #[]
  -- A held byte array supplies the live bytes. A writer additionally needs ByteSpace and ByteOwner.
  unless env.contains (``byteFrom ++ `certified.refines_built) do
    throwError "missing held claim for a byte read"
  if env.contains (``pushBelow ++ `certified.refines_built) then
    throwError "a byte writer requires the full storage permissions"
  unless reads.any (·.startsWith "PayloadTie ByteArrayHeld") do throwError "missing bytes in {reads}"
  for part in #["ByteSpace caller", "ByteOwner caller"] do
    if reads.any (·.startsWith part) then throwError "unexpected {part} in {reads}"
    unless premises.any (·.startsWith part) do throwError "missing {part} in {premises}"
  let scope (claim : Name) := (CertiLeanCertify.claimReport env claim).2
  unless scope ``headFrom.certified.refines == tablesScope ++ answersScope do
    throwError "headFrom.certified.refines: {scope ``headFrom.certified.refines}"
  let reached := scope ``headFrom.certified.refines_reached
  unless reached.startsWith tablesScope && reached.endsWith answersScope do
    throwError "headFrom.certified.refines_reached: {reached}"
  -- The relation of the answers is a variable of the claim, and a condition on it is a premise.
  let unlisted (claim : Name) : Array String := match env.find? claim with
    | some info => CertiLeanCertify.unlistedPremises env claim info.type
    | none => #[]
  unless (unlisted ``headFrom.certified.refines).isEmpty do
    throwError "headFrom.certified.refines: {unlisted ``headFrom.certified.refines}"
  unless (unlisted ``restricted).size == 1 do throwError "restricted: {unlisted ``restricted}"
  -- The tie of the reads of arrays is a premise at any other memory, and none at the reached ones.
  let (premises?, _) := CertiLeanCertify.claimReport env ``headFrom.certified.refines
  unless (premises?.getD #[]).contains CertiLeanCertify.routeReadPremise do
    throwError "headFrom.certified.refines: {premises?}"
  let ((reached?, _), _) :=
    CertiLeanCertify.claimReportWithReached env ``headFrom.certified.refines_reached
  unless reached? == some #[] do
    throwError "headFrom.certified.refines_reached: {reached?}"

end CertiLeanTest.Certify.CountedTables
