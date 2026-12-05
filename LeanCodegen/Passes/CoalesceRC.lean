/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Impure.Fuel
import LeanCodegen.Runtime.Model

/-!
# Coalescing reference-count increments

The static contract and the local semantic rewrites behind coalescing reference-count
operations. `Code.blockDecTotalName` counts the decrements of a variable within one
basic block. `Code.BlockDecCountsAtMostOne`, with the finite certificate
`Code.BlockDecCertificate`, requires each variable to be decremented at most once per
block, and `Code.CoalesceInputReady` and `Decl.CoalesceInputReady` require this in every
join body and case alternative as well. `checkBlockDecCounts`,
`checkCoalesceCodeWithFuel` and `validateCoalesceInput` are proof-producing checkers for
the contract.

On the semantic side, `RuntimeModel.IncrementAdditive` states the laws for merging
increments, and `Exec.adjacentIncrements_iff` shows that two adjacent increments behave
like one summed increment. `BlockContext` is a one-hole context inside a basic block,
and `Exec.incrementsAcrossContextAt_iff` merges two increments separated by a context
that is certified to commute with an increment at every state the first one reaches. For
the concrete runtime, `model_incrementAdditive` discharges the additivity laws,
`SharedObservationStable` says when an increment cannot change an `isShared`
observation, and `Exec.incrementsAcrossIsSharedLet_iff` merges two increments across an
`isShared` binding.
-/

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

/--
The total decrement count for `targetName` in the current basic block.

Join-point bodies and case alternatives begin new basic blocks, so this
function counts only through the continuation of a join declaration and stops
at a case split or terminal instruction.
-/
def Code.blockDecTotalName (targetName : Name) : Code .impure → Nat
  | .let _ next => Code.blockDecTotalName targetName next
  | .jp _ next => Code.blockDecTotalName targetName next
  | .jmp _ _ => 0
  | .cases _ => 0
  | .return _ => 0
  | .unreach _ => 0
  | .oset _ _ _ next => Code.blockDecTotalName targetName next
  | .uset _ _ _ next => Code.blockDecTotalName targetName next
  | .sset _ _ _ _ _ next => Code.blockDecTotalName targetName next
  | .setTag _ _ next => Code.blockDecTotalName targetName next
  | .inc _ _ _ _ next => Code.blockDecTotalName targetName next
  | .dec fvarId count _ _ _ next =>
      (if fvarId.name = targetName then count else 0) +
        Code.blockDecTotalName targetName next
  | .del _ next => Code.blockDecTotalName targetName next

/-- The total decrement count for the variable `target` in the current basic block: `Code.blockDecTotalName` of its
name. -/
def Code.blockDecTotal (target : FVarId) (code : Code .impure) : Nat :=
  Code.blockDecTotalName target.name code

/-- Variable names decremented in the current basic block. -/
def Code.blockDecNames : Code .impure → List Name
  | .let _ next => Code.blockDecNames next
  | .jp _ next => Code.blockDecNames next
  | .jmp _ _ => []
  | .cases _ => []
  | .return _ => []
  | .unreach _ => []
  | .oset _ _ _ next => Code.blockDecNames next
  | .uset _ _ _ next => Code.blockDecNames next
  | .sset _ _ _ _ _ next => Code.blockDecNames next
  | .setTag _ _ next => Code.blockDecNames next
  | .inc _ _ _ _ next => Code.blockDecNames next
  | .dec fvarId _ _ _ _ next => fvarId.name :: Code.blockDecNames next
  | .del _ next => Code.blockDecNames next

/-- Every variable is decremented at most once in the current basic block. -/
def Code.BlockDecCountsAtMostOne (code : Code .impure) : Prop :=
  ∀ target, Code.blockDecTotal target code ≤ 1

/-- Finite certificate checked for every name that occurs in the block. -/
def Code.BlockDecCertificate (code : Code .impure) : Prop :=
  Every
    (fun targetName => Code.blockDecTotalName targetName code ≤ 1)
    (Code.blockDecNames code)

/-- A name that does not occur in `Code.blockDecNames code` has decrement total zero in the current block of `code`. -/
theorem Code.blockDecTotalName_eq_zero_of_not_mem
    (targetName : Name) :
    (code : Code .impure) →
      targetName ∉ Code.blockDecNames code →
      Code.blockDecTotalName targetName code = 0
  | .let _ next, habsent
  | .jp _ next, habsent
  | .oset _ _ _ next, habsent
  | .uset _ _ _ next, habsent
  | .sset _ _ _ _ _ next, habsent
  | .setTag _ _ next, habsent
  | .inc _ _ _ _ next, habsent
  | .del _ next, habsent =>
      Code.blockDecTotalName_eq_zero_of_not_mem targetName next habsent
  | .dec fvarId count _ _ _ next, habsent => by
      simp only [Code.blockDecNames, List.mem_cons, not_or] at habsent
      have hne : fvarId.name ≠ targetName := fun heq => habsent.1 heq.symm
      simp [Code.blockDecTotalName, hne,
        Code.blockDecTotalName_eq_zero_of_not_mem targetName next habsent.2]
  | .jmp _ _, _
  | .cases _, _
  | .return _, _
  | .unreach _, _ => rfl

/-- The finite certificate `Code.BlockDecCertificate code` implies `Code.BlockDecCountsAtMostOne code`. -/
theorem Code.BlockDecCertificate.sound
    (hcertificate : Code.BlockDecCertificate code) :
    Code.BlockDecCountsAtMostOne code := by
  intro target
  by_cases hmem : target.name ∈ Code.blockDecNames code
  · change Code.blockDecTotalName target.name code ≤ 1
    exact Every.of_mem
      (predicate := fun targetName =>
        Code.blockDecTotalName targetName code ≤ 1)
      (value := target.name) hcertificate hmem
  · rw [Code.blockDecTotal,
      Code.blockDecTotalName_eq_zero_of_not_mem target.name code hmem]
    exact Nat.zero_le 1

mutual

  /--
  The pass contract required before reference-count operations are coalesced.

  The current block satisfies `BlockDecCountsAtMostOne`, and the property holds
  recursively in every join-point body and case alternative.
  -/
  inductive Code.CoalesceInputReady : Code .impure → Prop where
    | letDecl
        (hblock : Code.BlockDecCountsAtMostOne (.let decl next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.let decl next)
    | joinPoint
        (hblock : Code.BlockDecCountsAtMostOne (.jp decl next))
        (hbody : Code.CoalesceInputReady decl.value)
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.jp decl next)
    | jump
        (hblock : Code.BlockDecCountsAtMostOne (.jmp fvarId args)) :
        Code.CoalesceInputReady (.jmp fvarId args)
    | cases
        (hblock : Code.BlockDecCountsAtMostOne (.cases caseInfo))
        (halts :
          ∀ alt ∈ caseInfo.alts.toList, Alt.CoalesceInputReady alt) :
        Code.CoalesceInputReady (.cases caseInfo)
    | return
        (hblock : Code.BlockDecCountsAtMostOne (.return fvarId)) :
        Code.CoalesceInputReady (.return fvarId)
    | unreachable
        (hblock : Code.BlockDecCountsAtMostOne (.unreach type)) :
        Code.CoalesceInputReady (.unreach type)
    | objectSet
        (hblock :
          Code.BlockDecCountsAtMostOne (.oset fvarId index value next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.oset fvarId index value next)
    | usizeSet
        (hblock :
          Code.BlockDecCountsAtMostOne (.uset fvarId index valueId next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.uset fvarId index valueId next)
    | scalarSet
        (hblock :
          Code.BlockDecCountsAtMostOne
            (.sset fvarId index offset valueId type next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady
          (.sset fvarId index offset valueId type next)
    | setTag
        (hblock :
          Code.BlockDecCountsAtMostOne (.setTag fvarId tag next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.setTag fvarId tag next)
    | increment
        (hblock :
          Code.BlockDecCountsAtMostOne
            (.inc fvarId count check persistent next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady
          (.inc fvarId count check persistent next)
    | decrement
        (hblock :
          Code.BlockDecCountsAtMostOne
            (.dec fvarId count check persistent objects next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady
          (.dec fvarId count check persistent objects next)
    | delete
        (hblock : Code.BlockDecCountsAtMostOne (.del fvarId next))
        (hnext : Code.CoalesceInputReady next) :
        Code.CoalesceInputReady (.del fvarId next)

  inductive Alt.CoalesceInputReady : Alt .impure → Prop where
    | constructor
        (hcode : Code.CoalesceInputReady code) :
        Alt.CoalesceInputReady (.ctorAlt info code)
    | default
        (hcode : Code.CoalesceInputReady code) :
        Alt.CoalesceInputReady (.default code)

end

/-- The coalescing pass contract for a declaration value: `Code.CoalesceInputReady` for a code body, and no condition
for an `extern` value. -/
def DeclValue.CoalesceInputReady : DeclValue .impure → Prop
  | .code code => Code.CoalesceInputReady code
  | .extern _ => True

/-- The coalescing pass contract for a complete impure declaration. -/
def Decl.CoalesceInputReady (decl : Decl .impure) : Prop :=
  DeclValue.CoalesceInputReady decl.value

end LeanCodegen

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

/-- Failures of the coalescing contract checker: fuel exhaustion, or a variable decremented more than once in one basic
block. -/
inductive CoalesceCheckError where
  | outOfFuel
  | repeatedDecrement

/--
Check the finite decrement certificate for one basic block.

The result carries a proof of the universal block property, so checker success
does not add the checker implementation to the trusted base.
-/
def checkBlockDecCounts (code : Code .impure) :
    Except CoalesceCheckError (PLift (Code.BlockDecCountsAtMostOne code)) := do
  let ⟨hcertificate⟩ ← go (Code.blockDecNames code)
  return ⟨Code.BlockDecCertificate.sound hcertificate⟩
where
  go :
      (names : List Name) →
        Except CoalesceCheckError
          (PLift
            (Every
              (fun targetName =>
                Code.blockDecTotalName targetName code ≤ 1)
              names))
    | [] => .ok ⟨trivial⟩
    | targetName :: names =>
        if hcount :
            Code.blockDecTotalName targetName code ≤ 1 then
          match go names with
          | .ok ⟨hnames⟩ => .ok ⟨hcount, hnames⟩
          | .error error => .error error
        else
          .error .repeatedDecrement

private def checkCoalesceAltWithFuel (_fuel : Nat) (alt : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CoalesceCheckError (PLift (Code.CoalesceInputReady code))) :
    Except CoalesceCheckError (PLift (Alt.CoalesceInputReady alt)) := do
  match halt : alt with
  | .ctorAlt _ code =>
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .constructor hcode⟩
  | .default code =>
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .default hcode⟩

private def checkCoalesceAltsWithFuel (fuel : Nat)
    (checkCode :
      (code : Code .impure) →
        Except CoalesceCheckError (PLift (Code.CoalesceInputReady code))) :
    (alts : List (Alt .impure)) →
      Except CoalesceCheckError
        (PLift (∀ alt ∈ alts, Alt.CoalesceInputReady alt))
  | [] => .ok ⟨fun _ h => nomatch h⟩
  | alt :: alts => do
      let ⟨hhead⟩ ← checkCoalesceAltWithFuel fuel alt checkCode
      let ⟨htail⟩ ← checkCoalesceAltsWithFuel fuel checkCode alts
      return ⟨fun candidate hmem =>
        match List.mem_cons.mp hmem with
        | .inl heq => heq ▸ hhead
        | .inr hmem => htail candidate hmem⟩

/--
Proof-producing checker for the recursive coalescing pass contract.

Fuel exhaustion can only reject. Every successful result contains a proof over
Lean's `Code .impure`.
-/
def checkCoalesceCodeWithFuel :
    (fuel : Nat) → (code : Code .impure) →
      Except CoalesceCheckError (PLift (Code.CoalesceInputReady code))
  | 0, _ => .error .outOfFuel
  | fuel + 1, code => do
      match hcode : code with
      | .let decl next =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.let decl next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .letDecl hblock hnext⟩
      | .jp decl next =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.jp decl next)
          let ⟨hbody⟩ ← checkCoalesceCodeWithFuel fuel decl.value
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .joinPoint hblock hbody hnext⟩
      | .jmp fvarId args =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.jmp fvarId args)
          return ⟨hcode.symm ▸ .jump hblock⟩
      | .cases caseInfo =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.cases caseInfo)
          let recurse := fun nested =>
            checkCoalesceCodeWithFuel fuel nested
          let ⟨halts⟩ ←
            checkCoalesceAltsWithFuel fuel recurse caseInfo.alts.toList
          return ⟨hcode.symm ▸ .cases hblock halts⟩
      | .return fvarId =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.return fvarId)
          return ⟨hcode.symm ▸ .return hblock⟩
      | .unreach type =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.unreach type)
          return ⟨hcode.symm ▸ .unreachable hblock⟩
      | .oset fvarId index value next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts (.oset fvarId index value next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .objectSet hblock hnext⟩
      | .uset fvarId index valueId next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts (.uset fvarId index valueId next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .usizeSet hblock hnext⟩
      | .sset fvarId index offset valueId type next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts
              (.sset fvarId index offset valueId type next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .scalarSet hblock hnext⟩
      | .setTag fvarId tag next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts (.setTag fvarId tag next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .setTag hblock hnext⟩
      | .inc fvarId count check persistent next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts
              (.inc fvarId count check persistent next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .increment hblock hnext⟩
      | .dec fvarId count check persistent objects next =>
          let ⟨hblock⟩ ←
            checkBlockDecCounts
              (.dec fvarId count check persistent objects next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .decrement hblock hnext⟩
      | .del fvarId next =>
          let ⟨hblock⟩ ← checkBlockDecCounts (.del fvarId next)
          let ⟨hnext⟩ ← checkCoalesceCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .delete hblock hnext⟩

/-- Check the coalescing contract of a declaration with the given fuel, returning a proof of
`Decl.CoalesceInputReady decl`; an `extern` declaration passes without a check. -/
def checkCoalesceDeclWithFuel (fuel : Nat) (decl : Decl .impure) :
    Except CoalesceCheckError (PLift (Decl.CoalesceInputReady decl)) := do
  match hvalue : decl.value with
  | .extern _ =>
      return ⟨by simp [Decl.CoalesceInputReady,
        DeclValue.CoalesceInputReady, hvalue]⟩
  | .code code =>
      let ⟨hcode⟩ ← checkCoalesceCodeWithFuel fuel code
      return ⟨by simpa [Decl.CoalesceInputReady,
        DeclValue.CoalesceInputReady, hvalue] using hcode⟩

/-- Check the coalescing contract of a declaration with fuel `declValueFuel decl.value + 1`. -/
def checkCoalesceDecl (decl : Decl .impure) :
    Except CoalesceCheckError (PLift (Decl.CoalesceInputReady decl)) :=
  checkCoalesceDeclWithFuel (declValueFuel decl.value + 1) decl

/-- Boolean form of `checkCoalesceDecl`: `true` exactly when the check succeeds. -/
def validateCoalesceInput (decl : Decl .impure) : Bool :=
  match checkCoalesceDecl decl with
  | .ok _ => true
  | .error _ => false

/-- If `validateCoalesceInput decl = true`, then `Decl.CoalesceInputReady decl` holds. -/
theorem validateCoalesceInput_sound
    (h : validateCoalesceInput decl = true) :
    Decl.CoalesceInputReady decl := by
  cases hcheck : checkCoalesceDecl decl with
  | error error =>
      simp [validateCoalesceInput, hcheck] at h
  | ok certificate =>
      exact certificate.down

end LeanCodegen

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

/--
The runtime laws needed to replace two adjacent increments by one increment.

This interface isolates the exact semantic obligation of the local rewrite.
The full pass proof additionally needs commutation laws for instructions
between increments.
-/
structure RuntimeModel.IncrementAdditive (rt : RuntimeModel) : Prop where
  preservesRead :
    ∀ value count check persistent state state',
      rt.increment value count check persistent state state' →
      ∀ fvarId, rt.read state' fvarId = rt.read state fvarId
  combine :
    ∀ value first second check persistent state state' state'',
      rt.increment value first check persistent state state' →
      rt.increment value second check persistent state' state'' →
      rt.increment value (first + second) check persistent state state''
  split :
    ∀ value first second check persistent state state'',
      rt.increment value (first + second) check persistent state state'' →
      ∃ state',
        rt.increment value first check persistent state state' ∧
        rt.increment value second check persistent state' state''

/--
Two adjacent increments of the same local have exactly the same executions as
one increment whose count is their sum.
-/
theorem Exec.adjacentIncrements_iff
    (laws : rt.IncrementAdditive)
    (joins : JoinEnv) (state : rt.State)
    (fvarId : FVarId) (first second : Nat)
    (check persistent : Bool) (next : Code .impure)
    (result : ExecResult rt) :
    Exec rt joins state
        (.inc fvarId first check persistent
          (.inc fvarId second check persistent next))
        result ↔
      Exec rt joins state
        (.inc fvarId (first + second) check persistent next)
        result := by
  constructor
  · intro hexec
    cases hexec with
    | increment hreadFirst hincFirst hnextFirst =>
        cases hnextFirst with
        | increment hreadSecond hincSecond hnext =>
            have hreadStable :=
              laws.preservesRead _ _ _ _ _ _ hincFirst fvarId
            have hsome :=
              hreadFirst.symm.trans
                (hreadStable.symm.trans hreadSecond)
            have hvalues := Option.some.inj hsome
            subst_vars
            exact .increment hreadFirst
              (laws.combine _ _ _ _ _ _ _ _
                hincFirst hincSecond)
              hnext
  · intro hexec
    cases hexec with
    | increment hread hcombined hnext =>
        obtain ⟨middle, hfirst, hsecond⟩ :=
          laws.split _ _ _ _ _ _ _ hcombined
        have hmiddleRead :=
          (laws.preservesRead _ _ _ _ _ _ hfirst fvarId).trans hread
        exact .increment hread hfirst
          (.increment hmiddleRead hsecond hnext)

/--
A one-hole context for the instructions that can occur inside one
LCNF basic block.

Join-point bodies and case alternatives are separate basic blocks. A
`joinPoint` frame therefore contains the fixed join body and places the hole
only in the surrounding continuation.
-/
inductive BlockContext where
  | hole
  | letDecl (decl : LetDecl .impure) (rest : BlockContext)
  | joinPoint (decl : FunDecl .impure) (rest : BlockContext)
  | objectSet
      (fvarId : FVarId) (index : Nat) (value : Arg .impure)
      (rest : BlockContext)
  | usizeSet
      (fvarId : FVarId) (index : Nat) (valueId : FVarId)
      (rest : BlockContext)
  | scalarSet
      (fvarId : FVarId) (index offset : Nat) (valueId : FVarId)
      (type : Expr) (rest : BlockContext)
  | setTag (fvarId : FVarId) (tag : Nat) (rest : BlockContext)
  | increment
      (fvarId : FVarId) (count : Nat) (check persistent : Bool)
      (rest : BlockContext)
  | decrement
      (fvarId : FVarId) (count : Nat) (check persistent : Bool)
      (objects : Option Nat) (rest : BlockContext)
  | delete (fvarId : FVarId) (rest : BlockContext)

/-- Fill the hole of a basic-block context with `code`. -/
def BlockContext.plug :
    BlockContext → Code .impure → Code .impure
  | .hole, code => code
  | .letDecl decl rest, code => .let decl (rest.plug code)
  | .joinPoint decl rest, code => .jp decl (rest.plug code)
  | .objectSet fvarId index value rest, code =>
      .oset fvarId index value (rest.plug code)
  | .usizeSet fvarId index valueId rest, code =>
      .uset fvarId index valueId (rest.plug code)
  | .scalarSet fvarId index offset valueId type rest, code =>
      .sset fvarId index offset valueId type (rest.plug code)
  | .setTag fvarId tag rest, code =>
      .setTag fvarId tag (rest.plug code)
  | .increment fvarId count check persistent rest, code =>
      .inc fvarId count check persistent (rest.plug code)
  | .decrement fvarId count check persistent objects rest, code =>
      .dec fvarId count check persistent objects (rest.plug code)
  | .delete fvarId rest, code => .del fvarId (rest.plug code)

/--
Semantic certificate for moving one increment backward through a
basic-block context.

The certificate is deliberately stated over complete executions. It therefore
records every observation and state effect that an intervening instruction
must preserve, rather than assuming that reference counts are unobservable.
-/
def BlockContext.CommutesIncrementAt
    (context : BlockContext) (rt : RuntimeModel)
    (fvarId : FVarId) (count : Nat)
    (check persistent : Bool) (state : rt.State) : Prop :=
  ∀ joins next result,
    Exec rt joins state
        (context.plug (.inc fvarId count check persistent next))
        result ↔
      Exec rt joins state
        (.inc fvarId count check persistent (context.plug next))
        result

/--
State-indexed form of context coalescing.

The side condition is required only for states actually reached by the first
increment. This is the form used to carry liveness and non-observation facts
from preceding compiler passes.
-/
theorem Exec.incrementsAcrossContextAt_iff
    (joins : JoinEnv) (state : rt.State)
    (fvarId : FVarId) (first second : Nat)
    (check persistent : Bool) (context : BlockContext)
    (next : Code .impure) (result : ExecResult rt)
    (laws : rt.IncrementAdditive)
    (hcommutes :
      ∀ value middle,
        rt.read state fvarId = some value →
        rt.increment value first check persistent state middle →
        BlockContext.CommutesIncrementAt context rt
          fvarId second check persistent middle) :
    Exec rt joins state
        (.inc fvarId first check persistent
          (context.plug
            (.inc fvarId second check persistent next)))
        result ↔
      Exec rt joins state
        (.inc fvarId (first + second) check persistent
          (context.plug next))
        result := by
  constructor
  · intro hexec
    cases hexec with
    | increment hreadFirst hincFirst hthrough =>
        have hsecond :=
          (hcommutes _ _ hreadFirst hincFirst joins next result).mp
            hthrough
        exact
          (Exec.adjacentIncrements_iff laws joins state fvarId
            first second check persistent (context.plug next) result).mp
            (.increment hreadFirst hincFirst hsecond)
  · intro hexec
    have hadjacent :=
      (Exec.adjacentIncrements_iff laws joins state fvarId
        first second check persistent (context.plug next) result).mpr
        hexec
    cases hadjacent with
    | increment hreadFirst hincFirst hsecond =>
        exact .increment hreadFirst hincFirst
          ((hcommutes _ _ hreadFirst hincFirst joins next result).mpr
            hsecond)

end LeanCodegen

namespace LeanCodegen.Runtime

open Lean

open Lean.Compiler.LCNF

/-- Incrementing a live reference count by `count` leaves its `sharedFlag` unchanged when `count = 0` or the count is
not `.singleThreaded 1`. -/
theorem RefCount.sharedFlag_increment_eq_of_live
    (references : RefCount) (count : Nat)
    (hlive : references.Live)
    (hstable :
      count = 0 ∨ references ≠ .singleThreaded 1) :
    (references.increment count).sharedFlag =
      references.sharedFlag := by
  cases references with
  | uncounted =>
      simp [RefCount.increment, RefCount.sharedFlag,
        RefCount.isExclusive]
  | singleThreaded current =>
      cases current with
      | zero =>
          simp [RefCount.Live] at hlive
      | succ current =>
          cases current with
          | zero =>
              rcases hstable with hcount | hne
              · simp [hcount, RefCount.increment]
              · exact (hne rfl).elim
          | succ current =>
              have hbefore : current + 1 + 1 ≠ 1 := by omega
              have hafter : current + 1 + 1 + count ≠ 1 := by omega
              simp only [RefCount.increment]
              split
              · simp [RefCount.sharedFlag,
                  RefCount.isExclusive_singleThreaded_eq_false _ hafter,
                  RefCount.isExclusive_singleThreaded_eq_false _ hbefore]
              · simp [RefCount.sharedFlag, RefCount.isExclusive]
  | multiThreaded current =>
      simp only [RefCount.increment]
      split <;> simp [RefCount.sharedFlag, RefCount.isExclusive]
  | stuck =>
      simp [RefCount.increment, RefCount.sharedFlag,
        RefCount.isExclusive]

/-- If `state` is well formed, holds `object` at `address`, and an increment of `.heap address` by `count` leads to
`state'`, where `count = 0` or the object's reference count is not `.singleThreaded 1`, then `isShared` of
`.heap address` in `state'` returns the object's original `sharedFlag`. -/
theorem Increment.preserves_isShared_of_stable
    (address : Address) (object : HeapObject)
    (count : Nat) (check persistent : Bool)
    (state state' : State)
    (hstate : state.WellFormed limits)
    (hlookup : state.heap address = some object)
    (hincrement :
      Increment (.heap address) count check persistent state state')
    (hstable :
      count = 0 ∨
        object.header.references ≠ .singleThreaded 1) :
    IsShared (.heap address) state' state'
      (.scalar (.uint8 object.header.references.sharedFlag)) := by
  cases hincrement with
  | persistent =>
      exact .heap hlookup
  | heap hlookup' =>
      have hobject : _ = object :=
        Option.some.inj (hlookup'.symm.trans hlookup)
      have hflag :=
        RefCount.sharedFlag_increment_eq_of_live
          object.header.references count
          (hstate.validObjects address object hlookup).1
          hstable
      have hnew :
          (state.replaceObject address
            (object.withReferences
              (object.header.references.increment count))).heap address =
            some
              (object.withReferences
                (object.header.references.increment count)) := by
        simp [State.replaceObject]
      simpa [hobject, HeapObject.withReferences, hflag] using
        (IsShared.heap hnew)

/--
The condition under which incrementing one value cannot change an
`isShared` observation of another value.

Only aliases of the same heap address need a reference-count side condition.
-/
def SharedObservationStable
    (incremented observed : Value) (count : Nat) (state : State) : Prop :=
  ∀ address object,
    incremented = .heap address →
    observed = .heap address →
    state.heap address = some object →
    count = 0 ∨ object.header.references ≠ .singleThreaded 1

/-- Incrementing a live reference count by a positive `count` never yields `.singleThreaded 1`. -/
theorem RefCount.increment_ne_singleThreaded_one_of_positive
    (references : RefCount) (count : Nat)
    (hlive : references.Live) (hpositive : 0 < count) :
    references.increment count ≠ .singleThreaded 1 := by
  cases references with
  | uncounted =>
      simp [RefCount.increment]
  | singleThreaded current =>
      simp only [RefCount.Live] at hlive
      simp only [RefCount.increment]
      split
      · intro heq
        injection heq with heq
        omega
      · nofun
  | multiThreaded current =>
      simp only [RefCount.increment]
      split <;> nofun
  | stuck =>
      simp [RefCount.increment]

/-- After a non-persistent increment of `incremented` by a positive count from a well-formed state, every value
satisfies `SharedObservationStable incremented observed second` in the resulting state, for any `second`. -/
theorem Increment.sharedObservationStable_after_positive
    (incremented : Value) (first second : Nat) (check : Bool)
    (state middle : State)
    (hstate : state.WellFormed limits)
    (hpositive : 0 < first)
    (hincrement :
      Increment incremented first check false state middle) :
    ∀ observed,
      SharedObservationStable incremented observed second middle := by
  intro observed address candidate hincremented _ hlookupAfter
  cases hincrement with
  | taggedChecked =>
      cases hincremented
  | @heap object targetAddress _ _ _ hlookup =>
      injection hincremented with haddress
      subst address
      have hcandidate :
          candidate =
            object.withReferences
              (object.header.references.increment first) := by
        apply Option.some.inj
        simpa [State.replaceObject] using hlookupAfter.symm
      subst candidate
      exact Or.inr <|
        RefCount.increment_ne_singleThreaded_one_of_positive
          object.header.references first
          (hstate.validObjects targetAddress object hlookup).1
          hpositive

/-- In a well-formed state, an `isShared` observation of `observed` survives an increment of `incremented` that
satisfies `SharedObservationStable incremented observed count state`, with the same result in the new state. -/
theorem Increment.preserves_isShared
    (incremented observed : Value)
    (count : Nat) (check persistent : Bool)
    (state state' : State) (result : Value)
    (hstate : state.WellFormed limits)
    (hincrement :
      Increment incremented count check persistent state state')
    (hshared : IsShared observed state state result)
    (hstable :
      SharedObservationStable incremented observed count state) :
    IsShared observed state' state' result := by
  cases hincrement with
  | persistent =>
      exact hshared
  | taggedChecked =>
      exact hshared
  | @heap targetObject targetAddress _ _ _ htarget =>
      cases hshared with
      | @heap observedObject observedAddress _ hobserved =>
          by_cases haddress : observedAddress = targetAddress
          · subst observedAddress
            have hobject : observedObject = targetObject :=
              Option.some.inj (hobserved.symm.trans htarget)
            subst observedObject
            exact Increment.preserves_isShared_of_stable
              targetAddress targetObject count check false state
              (state.replaceObject targetAddress
                (targetObject.withReferences
                  (targetObject.header.references.increment count)))
              hstate htarget (.heap htarget)
              (hstable targetAddress targetObject rfl rfl htarget)
          · apply IsShared.heap
            simpa [State.replaceObject, Heap.insert, haddress] using
              hobserved

/-- In a well-formed state, an increment of `incremented` satisfying
`SharedObservationStable incremented observed count state` does not change whether `isShared` of `observed` returns
`result`. -/
theorem Increment.isShared_iff
    (incremented observed : Value)
    (count : Nat) (check persistent : Bool)
    (state state' : State) (result : Value)
    (hstate : state.WellFormed limits)
    (hincrement :
      Increment incremented count check persistent state state')
    (hstable :
      SharedObservationStable incremented observed count state) :
    IsShared observed state state result ↔
      IsShared observed state' state' result := by
  constructor
  · intro hshared
    exact Increment.preserves_isShared incremented observed
      count check persistent state state' result
      hstate hincrement hshared hstable
  · intro hshared
    cases hincrement with
    | persistent =>
        exact hshared
    | taggedChecked =>
        exact hshared
    | @heap targetObject targetAddress _ _ _ htarget =>
        cases hshared with
        | @heap observedObject observedAddress _ hobserved =>
            by_cases haddress : observedAddress = targetAddress
            · subst observedAddress
              have hobject :
                  observedObject =
                    targetObject.withReferences
                      (targetObject.header.references.increment count) := by
                apply Option.some.inj
                simpa [State.replaceObject] using hobserved.symm
              subst observedObject
              have hflag :=
                RefCount.sharedFlag_increment_eq_of_live
                  targetObject.header.references count
                  (hstate.validObjects
                    targetAddress targetObject htarget).1
                  (hstable targetAddress targetObject rfl rfl htarget)
              simpa [HeapObject.withReferences, hflag] using
                (IsShared.heap htarget)
            · apply IsShared.heap
              simpa [State.replaceObject, Heap.insert, haddress] using
                hobserved

/-- The concrete runtime `model primitives` satisfies the increment additivity laws `RuntimeModel.IncrementAdditive`. -/
theorem model_incrementAdditive (primitives : Primitives) :
    (model primitives).IncrementAdditive where
  preservesRead := by
    intro value count check persistent state state' hstep fvarId
    exact Increment.preserves_read
      value count check persistent state state' hstep fvarId
  combine := by
    intro value first second check persistent state state' state''
      hfirst hsecond
    exact Increment.combine value first second check persistent
      state state' state'' hfirst hsecond
  split := by
    intro value first second check persistent state state'' hcombined
    exact Increment.split value first second check persistent
      state state'' hcombined

end LeanCodegen.Runtime

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

/--
Moving an increment backward through an `isShared` let-binding is
semantics preserving when the binding does not overwrite the incremented
local and the concrete heap observation is stable.
-/
theorem BlockContext.letIsShared_commutesIncrementAt
    (primitives : Runtime.Primitives) (limits : RuntimeLimits)
    (decl : LetDecl .impure) (observedId targetId : FVarId)
    (count : Nat) (check persistent : Bool) (state : Runtime.State)
    (hdecl : decl.value = .isShared observedId)
    (htarget : targetId.name ≠ decl.fvarId.name)
    (hstate : state.WellFormed limits)
    (hstable :
      ∀ incremented observed,
        state.read targetId = some incremented →
        state.read observedId = some observed →
        Runtime.SharedObservationStable
          incremented observed count state) :
    BlockContext.CommutesIncrementAt
      (.letDecl decl .hole) (Runtime.model primitives)
      targetId count check persistent state := by
  intro joins next result
  constructor
  · intro hexec
    change Exec (Runtime.model primitives) joins state
      (.let decl (.inc targetId count check persistent next)) result at hexec
    obtain ⟨letState, sharedResult, heval, hnext⟩ :=
      (Exec.let_iff (Runtime.model primitives) joins state decl
        (.inc targetId count check persistent next) result).mp hexec
    rw [hdecl] at heval
    obtain ⟨observed, hreadObserved, hshared⟩ :=
      (EvalLet.isShared_iff (Runtime.model primitives) state
        letState decl.type observedId sharedResult).mp heval
    have hsame := Runtime.IsShared.preservesState hshared
    rw [hsame] at hshared hnext
    obtain ⟨incremented, final, hreadTargetAfter,
        hincAfter, hcontinuation⟩ :=
      (Exec.increment_iff (Runtime.model primitives) joins
        (state.write decl.fvarId sharedResult)
        targetId count check persistent next result).mp hnext
    change
      (state.write decl.fvarId sharedResult).read targetId =
        some incremented at hreadTargetAfter
    have hreadTarget := hreadTargetAfter
    rw [Runtime.State.read_write_of_name_ne
      state decl.fvarId targetId sharedResult htarget] at hreadTarget
    change Runtime.Increment incremented count check persistent
      (state.write decl.fvarId sharedResult) final at hincAfter
    obtain ⟨middle, hinc, hfinal⟩ :=
      (Runtime.Increment.after_write_iff
        incremented count check persistent state final
        decl.fvarId sharedResult).mp hincAfter
    rw [hfinal] at hcontinuation
    have hreadObservedMiddle :
        middle.read observedId = state.read observedId := by
      exact Runtime.Increment.preserves_read
        incremented count check persistent state middle hinc observedId
    have hreadObserved' :
        middle.read observedId = some observed := by
      rw [hreadObservedMiddle]
      exact hreadObserved
    have hshared' :=
      (Runtime.Increment.isShared_iff
        incremented observed count check persistent state middle sharedResult
        hstate hinc
        (hstable incremented observed
          hreadTarget hreadObserved)).mp hshared
    have heval' :
        EvalLet (Runtime.model primitives) middle
          decl.type decl.value middle sharedResult := by
      rw [hdecl]
      exact .isShared hreadObserved' hshared'
    exact .increment hreadTarget hinc
      (.letStep
        heval'
        hcontinuation)
  · intro hexec
    change Exec (Runtime.model primitives) joins state
      (.inc targetId count check persistent (.let decl next)) result at hexec
    obtain ⟨incremented, middle, hreadTarget, hinc, hnext⟩ :=
      (Exec.increment_iff (Runtime.model primitives) joins state
        targetId count check persistent (.let decl next) result).mp hexec
    obtain ⟨letState, sharedResult, heval, hcontinuation⟩ :=
      (Exec.let_iff (Runtime.model primitives) joins middle
        decl next result).mp hnext
    rw [hdecl] at heval
    obtain ⟨observed, hreadObservedMiddle, hsharedMiddle⟩ :=
      (EvalLet.isShared_iff (Runtime.model primitives) middle
        letState decl.type observedId sharedResult).mp heval
    have hsame :=
      Runtime.IsShared.preservesState hsharedMiddle
    rw [hsame] at hsharedMiddle hcontinuation
    have hreadObservedBefore :
        state.read observedId = some observed := by
      change middle.read observedId = some observed at hreadObservedMiddle
      have hreadStable :=
        Runtime.Increment.preserves_read
          incremented count check persistent state middle hinc observedId
      rw [hreadStable] at hreadObservedMiddle
      exact hreadObservedMiddle
    have hsharedBefore :=
      (Runtime.Increment.isShared_iff
        incremented observed count check persistent state middle sharedResult
        hstate hinc
        (hstable incremented observed hreadTarget
          hreadObservedBefore)).mpr hsharedMiddle
    have hincAfter :
        Runtime.Increment incremented count check persistent
          (state.write decl.fvarId sharedResult)
          (middle.write decl.fvarId sharedResult) :=
      (Runtime.Increment.after_write_iff
        incremented count check persistent state
        (middle.write decl.fvarId sharedResult)
        decl.fvarId sharedResult).mpr ⟨middle, hinc, rfl⟩
    have hreadTargetAfter :
        (state.write decl.fvarId sharedResult).read targetId =
          some incremented := by
      rw [Runtime.State.read_write_of_name_ne
        state decl.fvarId targetId sharedResult htarget]
      exact hreadTarget
    have hevalBefore :
        EvalLet (Runtime.model primitives) state
          decl.type decl.value state sharedResult := by
      rw [hdecl]
      exact .isShared hreadObservedBefore hsharedBefore
    exact .letStep
      hevalBefore
      (.increment hreadTargetAfter hincAfter hcontinuation)

/--
The concrete two-increment rewrite across an intervening
`isShared` binding.

The positive first increment discharges the reference-count observation
condition needed by the state-indexed context theorem.
-/
theorem Exec.incrementsAcrossIsSharedLet_iff
    (primitives : Runtime.Primitives) (limits : RuntimeLimits)
    (joins : JoinEnv) (state : Runtime.State)
    (decl : LetDecl .impure) (observedId targetId : FVarId)
    (first second : Nat) (check : Bool)
    (next : Code .impure)
    (result : ExecResult (Runtime.model primitives))
    (hdecl : decl.value = .isShared observedId)
    (htarget : targetId.name ≠ decl.fvarId.name)
    (hstate : state.WellFormed limits)
    (hpositive : 0 < first) :
    Exec (Runtime.model primitives) joins state
        (.inc targetId first check false
          (.let decl
            (.inc targetId second check false next)))
        result ↔
      Exec (Runtime.model primitives) joins state
        (.inc targetId (first + second) check false
          (.let decl next))
        result := by
  apply Exec.incrementsAcrossContextAt_iff
    joins state targetId first second check false
      (.letDecl decl .hole) next result
      (Runtime.model_incrementAdditive primitives)
  intro incremented middle hreadTarget hinc
  change Runtime.Increment incremented first check false
    state middle at hinc
  apply BlockContext.letIsShared_commutesIncrementAt
    primitives limits decl observedId targetId
      second check false middle hdecl htarget
  · exact Runtime.Increment.preserves_wellFormed
      incremented first check false state middle hinc hstate
  · intro moved observed hreadMoved hreadObserved
    change middle.read targetId = some moved at hreadMoved
    change state.read targetId = some incremented at hreadTarget
    have hreadStable :=
      Runtime.Increment.preserves_read
        incremented first check false state middle hinc targetId
    have hmoved : moved = incremented :=
      Option.some.inj
        (hreadMoved.symm.trans (hreadStable.trans hreadTarget))
    subst moved
    exact Runtime.Increment.sharedObservationStable_after_positive
      incremented first second check state middle
        hstate hpositive hinc observed

end LeanCodegen
