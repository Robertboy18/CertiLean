/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Fuel
public import CertiLean.Source.Program

/-!
# An ownership checker for the final impure LCNF

`check P W` decides whether every body of the recorded program `P` uses reference counts
consistently, given the witness `W`. It is a decision procedure only: no theorem in this module
says what an accepted program does at run time, and no total correctness claim and no `certify` route uses
`check`.

The checker walks each body once and keeps, for every variable in scope, a `Var`: its `Kind`
and what is known about its value.

* `Kind.owned n`: the variable holds `n` reference counts ("tokens"); it is dead at `n = 0`.
* `Kind.borrowed backers n`: no ownership of its own beyond `n` tokens added by `inc`. It is
  alive while it holds a token or while every backer is alive. A borrowed parameter has no
  backers (the caller keeps it alive for the whole call). The result of `oproj i x` has the
  backer `x`. The results of `Array.getInternalBorrowed` and `Array.ugetBorrowed` are backed by
  the array. The result of `Array.get!InternalBorrowed` is backed by both the array and the
  `Inhabited` instance.
* `Kind.scalar`: not a reference, by its type (anything but `obj` and `tobj`).
* `Kind.persistent`: the value of a constant (`fap c #[]`). It is never freed, and its
  reference-count operations are no-ops.
* `Kind.token flag origin size`: the token of a `reset` (`flag = none`), or the token
  parameter `t` of an `ExpandResetReuse` `resetjp` (`flag = some f`, `f` the flag parameter).
  The latter is `box(0)` when `f = 1`, and when `f = 0` the exclusive cell of `origin` whose
  `size` object fields have all had their ownership moved out.
* `Kind.flag`: the flag parameter `f` of a `resetjp`, the result of `isShared origin`. Its only
  use is as the discriminant of a reuse switch (below).

## `isShared`: the accepted shape

`isShared` is accepted only inside the two shapes below, and nowhere else (`Rule.isSharedShape`).
They are modelled on the expansion `ExpandResetReuse` emits, and the conditions listed here are
exactly what `check` tests; correct 4.37 output outside them is rejected (see the end of this
docstring). The *`isShared` switch* is a join point followed by exactly this code:

```
jp j (t : tobj) (f : u8) := B           -- `t` and `f` owned, `t` of type `obj` or `tobj`,
let c := isShared x                     -- `f` of a scalar type
cases c
| _ (cidx 0) => (let u := oproj[i] x; dec u)*; jmp j x c
| _ (cidx 1) => (inc z)*; dec x; jmp j ◾ c
```

The `cases` has exactly these two constructor alternatives, in this order, and every `dec u`,
`inc z` and `dec x` has count 1, `check = true`, `persistent = false` and no object count. `x`
holds exactly one token and is known to be a pointer. The token may be that of a borrow
(`let x := oproj[i] y; inc x` before the switch, with no jump in between, as in
`ExceptT.finally`). This is sound: a borrow with a token is alive without its backers, and the
switch spends that token as it spends an owned one. A run takes the arm `c = 0` only when the
cell of `x` has the count 1, the token of `x`. So no other live variable, and no field of a live
cell, refers to it, and its backers can be used as before. A jump already treats a borrow with
tokens as owned (`normalize`). Every `z` is a live borrowed projection
`oproj[i] x` (the projections whose `inc` `ExpandResetReuse` erased). The field indices of the
`z` and of the `u` are distinct and are together `0, …, n - 1`, where `n` is their number and,
when the constructor of `x` is known, its number of object fields. The two arms are checked as a
whole, each under its value of `c`: in the arm `c = 0` every `z` takes the ownership of its field,
every `u` releases its field, `x`'s token moves into `t`, and `t` has kind
`Kind.token (some f) x n`; in the arm `c = 1` every `z` gets a token, `x` is released and `t` is
`box(0)`. So `c` is used only as the discriminant and as the flag argument of the two jumps, and
only these two jumps reach `j`, the only join point with a token or flag parameter.

In the body of `j` (also inside its nested join points), the *reuse switch* on `f` is

```
cases f
| _ (cidx 0) => [setTag t k]; (oset t[i] := v)*; jmp r t
| _ (cidx 1) => let a := ctor info args; (sset a[i, o] : τ := y | uset a[i] := y)*; jmp r a
```

with exactly these two alternatives, in this order, `r` a join point in scope (`ExpandResetReuse`
puts its `reusejp` just before the `cases`), `info` with `n` object fields and `args` with `n`
entries, and moreover:

* the `oset` positions are distinct and below `n`, each stores `args[i]`, and every position `i`
  it does not store holds an argument bound by `oproj[i] x` (the self stores `ExpandResetReuse`
  omits on the fast arm, `mkFastPath`);
* every scalar store of the slow arm stores a variable bound by `sproj[i, o] x` with the same
  `i`, `o` and type `τ` (for `sset`; `τ` a constant type), or by `uproj[i] x` with the same `i`
  (for `uset`), and no `sset` or `uset` ran between that projection and the switch
  (`Rule.scalarStore`). These are the self stores `ExpandResetReuse` keeps only on the slow
  arm (`partitionSelfSets`, which compares the origin, the index and the offset); it puts every
  other store after the `reusejp`, shared by both arms. So in every slot the slow arm stores,
  the cell the fast arm keeps holds the same value;
* the tag and the layout: the `setTag`, when present, sets `info.cidx`. The
  constructor of `x` is known (`Rule.reuseCtorUnknown`, also when the fast arm sets the tag:
  the `n` object fields the `isShared` switch accounts for need not be all the fields of the
  cell, nor its `USize` and scalar fields), and it has the layout of `info` (the same numbers of
  object fields, `USize` fields and scalar bytes) and, when there is no `setTag`, the index
  `info.cidx` (`Rule.reuseLayout`). The constructor of `x` is known only from evidence in the body
  that `check` checks itself: the `ctor` or `reuse` that bound `x`, the alternative of a
  `cases` on `x` the switch is in, or the entry of a join point parameter, which `check`
  compares with every jump to it (`Var.implies`); or, for a parameter `x` of the declaration,
  the constructor that the argument `ctors` of `check` assumes of it (`assumedState`). That one
  is an assumption about the arguments of every call of the declaration. `check P W ctors calls`
  compares the constructors that `calls` assumes with the arguments of every call `f args` in a
  body of `P` that the walk checks against the borrow flags of `f` (`signature`;
  `Rule.argCtorUnknown`: the argument at a position with an assumed constructor at a reference
  layout is a variable whose record knows that constructor), so `check P W ctors ctors` checks
  the assumption `ctors` there; no check compares it with the arguments of a partial application
  of the declaration or of a call from outside `P`.
  Nothing the witness supplies about `x` is taken without a comparison.

Both arms consume `args` and pass an owned object of the constructor `info` to `r`; `t` is spent
in both. The values `y` the slow arm stores are alive and are not tokens or flags. Both arms start
from the state without the facts that the stores of the fast arm can make false
(`State.forgetCell`): the reference constructor of a variable that may read the cell (one with no
token, not a scalar or a constant, and the origin of no other token), and every field or slot
fact whose origin may read it.

Outside these two shapes, `isShared` is rejected, a `cases` on a flag is rejected, and a flag in
any other position (returned, stored, passed to a call, a constructor or a jump, the operand of
a `let` or of `inc`/`dec`) is rejected with `Rule.isSharedShape`. `oset` and `setTag` are
rejected outside the fast arm of a reuse switch (`Rule.osetShared`, `Rule.setTagShared`). A
`resetjp` token is spent by `del t` or by a reuse switch, nowhere else.

Since `oset` happens only in that fast arm, where the cell of `x` is spent, no projection can
outlive a store into its field: there is no refill of moved fields, and a
position the fast arm does not store must hold the argument projected from it, read as a
projection of the origin `x` itself.

## The rules, by construct

* `let`. A `ctor`, `fap`, `reuse`, `box`, `lit` or `erased` value whose type is `obj` or `tobj`
  is owned with one token; any other result type, and a constructor without fields (the
  scalar `box(cidx)`), gives a scalar. `ctor` and `reuse` consume
  each argument. A call consumes the arguments in owned positions; every argument in a borrowed
  position must still be alive after those consumptions, and be a scalar or an ordinary
  reference, not a token or a flag. The borrow flags are the callee's
  `Param.borrow` when the callee is a declaration of `P` (for an extern these are its `@&`
  marks), else `Witness.imports`. Calls to `Array.getInternalBorrowed`,
  `Array.get!InternalBorrowed` and `Array.ugetBorrowed` consume nothing, take live scalars or
  ordinary references in every position (the `Inhabited` one included), and give a derived
  borrow. `oproj i x` gives a borrow of `x`, and from then on `x` is known to be a pointer.
  This is sound because the projection reads a field of the cell `x` points to:
  `Runtime.ObjectProjection` steps only on a heap value, and Lean's `lean_ctor_get` dereferences
  `x`. Since `x` is never rebound, every run that reaches the continuation has a pointer in `x`.
  This is what lets a `tobj` (a polymorphic field, or the result of a call or of
  `ST.Prim.Ref.take`) that is projected before its `isShared` switch pass that switch.
  `uproj`, `sproj`, `unbox` and `box` need a live operand that is not a token or a flag;
  `uproj[i] y` and `sproj[i, o] y` record the slot of `y` they read (`Var.slot?`), for the
  scalar self stores of a reuse switch. `reset n x` consumes a token of a pointer `x` and
  gives a `reset` token. `reuse` consumes a `reset` token of matching size. `isShared` is
  rejected (it is accepted only in the switch above). A partial application (`pap`) at a
  reference type consumes each argument, as `ctor` (each `lean_closure_set` moves the reference
  into the closure), and gives an owned pointer with one token; at another type it is rejected.
  A closure application `f args` (`fvar`) at a reference type consumes the closure `f` and every
  argument, as a call whose parameters are all owned (`lean_apply_n` takes the reference of the
  closure and of each argument), and gives an owned result; at `tagged` it consumes the same and
  gives a scalar; at another type it is rejected.
* `inc x n check persistent`: `x` must be a live reference, or known to be `box(cidx)` (bound
  to a constructor without fields, or the discriminant in such an alternative).
  `persistent = true` requires a persistent `x`, and `check = false` requires `x` to be known to
  be a pointer (type `obj`, a constructor alternative with fields, or a projection of `x`
  before). It adds `n` tokens; on a persistent `x` or a `box(cidx)` it does nothing. This is
  sound for `box(cidx)`: the flag rules leave only `check = true`, and a checked `inc`
  (`lean_inc`) tests `lean_is_scalar` first and does nothing on a scalar
  (`Runtime.Increment.taggedChecked`).
* `dec x n check persistent objs?`: `n = 1`, with the same rules as `inc` (a checked `dec` of
  `box(cidx)` does nothing, as `lean_dec` tests `lean_is_scalar` first). `objs? = some k`
  requires the constructor of `x` to be known with `k` object fields. It removes one token. The
  `dec` of a `reset` token spends it; the `dec` of a `resetjp` token is rejected.
* `del x`: `x` must be a token; `del x` spends it.
* `sset x … y` and `uset x … y`: `x` and `y` must be alive and not tokens or flags. Afterwards no
  variable keeps a recorded slot (`State.forgetSlots`), since the store may write the slot of a
  cell another variable also points to.
* `cases x`: `x` must be alive and not a token, and each alternative is checked on its own. A
  constructor alternative records the constructor of a reference discriminant, or the value of a
  scalar one. In the alternative of a constructor without fields, the discriminant is the scalar
  `box(cidx)` and its tokens are dropped. A `cases` on a flag is a reuse switch.
* `return x`: consumes one token of `x` (nothing for scalars and persistent values). No variable
  may hold a token afterwards.
* `jp`: the entry state of the body comes from `Witness.joins`. It must list exactly the
  variables in scope and the parameters. A parameter's kind must follow its type and borrow
  flag: scalar, `borrowed _ 0` or `owned 1`; the parameters of the `resetjp` of an `isShared`
  switch have the token and flag kinds above.
* `jmp`: no argument may be a token or a flag. An owned parameter takes a token of its argument.
  A borrowed parameter needs a live argument with the backers of the entry; a scalar argument
  has no backers (it is never freed). Then every variable in scope at the `jp` must have
  exactly its entry kind and at least the entry's knowledge, except that a variable known to be
  `box(cidx)` satisfies an entry `owned n` for every `n` (the entry's tokens of a scalar
  refer to no cell, and the entry is then not known to be a pointer, so the body can release
  them only with checked `dec`s, which do nothing on a scalar). Variables bound after the `jp`
  may hold no tokens.
* `unreach` is accepted.
* Entries: a `_boxed` declaration and every name in `Witness.exported` must own all their
  parameters.

## What `check` does NOT guarantee

* It rejects closure application at a type that is neither a reference type nor `tagged`.
* It trusts `Witness.imports` (the borrow flags of other modules' functions) and
  `Witness.exported` (the exported names). `Tactic.Ownership.Search` fills both from a
  `Recording`; nothing here ties them to the recording.
* The two arms of the `isShared` switch, and of the reuse switch, are checked each on its own,
  under its own value of the flag. That the counted run, which takes one arm by the count of
  `x`, and the logical run, which has no counts, compute the same result (the two-branch
  correspondence for these shapes) is not proved.
* When the constructor of `x` is not known (a structure no `cases` matched), the number of
  fields `n` of the `isShared` switch is the number of fields its arms account for. A larger
  real number is not detected: the fields beyond `n` leak when the cell is freed by `del`, but
  they are never freed twice or used after they are freed.
* The scalar slots of `info` that the slow arm of a reuse switch does not store are not checked
  to be stored (after the `reusejp`) before they are read: there the fast arm keeps the
  origin's value and the slow arm has the fresh cell's. Lean 4.37 stores every scalar field
  after an allocation.
* Correct 4.37 output is rejected when the constructor of the reused cell is known only from
  its type: a structure, which the 4.37 output does not match with a `cases` (`simpCase` runs
  after `insertResetReuse` and removes a `cases` with one reachable alternative), or the result
  of a call or of a projection. A reuse switch on such an origin fails with
  `Rule.reuseCtorUnknown`, with or without `setTag`: impure LCNF erases the types (`obj`,
  `tobj`) that would give the constructor, so the final body carries no evidence of it. For a
  parameter, the argument `ctors` of `check` can assume the constructor; for the result of a
  call or of a projection, nothing can.
* `sset` and `uset` are not checked for exclusivity, and types are not checked beyond the
  `obj`, `tobj` and scalar split.
* Only the borrow flags of a call are checked, not its arity or types beyond the argument
  count.
* No theorem relates acceptance to the runtime heap of `Runtime.Ownership`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- Whether a type is a possible reference: `some true` for `obj` (a pointer for sure),
`some false` for `tobj` (a pointer or a boxed scalar), `none` for every other type. -/
def refType : Expr → Option Bool
  | .const `obj [] => some true
  | .const `tobj [] => some false
  | _ => none

/-- Whether a type is `tagged`, the impure type of a scalar kept in a tagged pointer. -/
def isTaggedType : Expr → Bool
  | .const `tagged [] => true
  | _ => false

/-- The name `n` of a type `.const n []`: the scalar types of impure LCNF (`UInt8`, `UInt16`,
`UInt32`, `UInt64`, `USize`, `Float`, `Float32`). -/
def scalarTypeName? : Expr → Option Name
  | .const n [] => some n
  | _ => none

/-- A scalar slot of a constructor cell. `usize i` is the `USize` field `i`, read by `uproj[i]`
and written by `uset _[i]`; `scalar i offset type` is the scalar of type `type` at byte `offset`
after the first `i` words, read by `sproj[i, offset]` and written by `sset _[i, offset] : type`.
These are the slots `ExpandResetReuse` compares (`isSelfUset`, `isSelfSset`), with the type
compared as well. -/
inductive Slot where
  | usize (i : Nat)
  | scalar (i offset : Nat) (type : Name)
  deriving BEq

/-- How a variable holds its value; see the module docstring. -/
inductive Kind where
  | scalar
  | owned (tokens : Nat)
  | borrowed (backers : List FVarId) (tokens : Nat)
  | persistent
  | token (flag : Option FVarId) (origin : FVarId) (size : Nat)
  | flag
  deriving BEq

/-- The tokens a kind holds. -/
def Kind.tokens : Kind → Nat
  | .owned n => n
  | .borrowed _ n => n
  | _ => 0

/-- Whether two lists have the same elements. -/
def sameElements {α : Type} [BEq α] (left right : List α) : Bool :=
  left.all (right.contains ·) && right.all (left.contains ·)

/-- Whether a list of numbers has no repeated element. -/
def distinct : List Nat → Bool
  | [] => true
  | i :: rest => !rest.contains i && distinct rest

/-- Kinds agree, comparing the backers of borrows as sets. -/
def Kind.agrees : Kind → Kind → Bool
  | .borrowed left n, .borrowed right m => n == m && sameElements left right
  | left, right => left == right

/-- The state of one variable: its kind and what is known about its value. -/
structure Var where
  kind : Kind
  /-- The value is a pointer (type `obj`, a constructor alternative with fields, or an
  `oproj i x` of it that has run). -/
  definite : Bool := false
  /-- The constructor of the value, from a `ctor`, `reuse` or a constructor alternative. -/
  ctor? : Option CtorInfo := none
  /-- `some (x, i)` when the variable was bound by `oproj i x`. -/
  field? : Option (FVarId × Nat) := none
  /-- `some (x, s)` when the variable was bound by the scalar projection of the slot `s` of `x`
  (`uproj` or `sproj`) and no `sset` or `uset` has run since. -/
  slot? : Option (FVarId × Slot) := none
  /-- The value of a scalar, from a constructor alternative. -/
  known? : Option Nat := none

/-- `entry` claims no more about a value than `site` knows. -/
def Var.implies (site entry : Var) : Bool :=
  (!entry.definite || site.definite) &&
  (entry.ctor?.isNone || site.ctor? == entry.ctor?) &&
  (entry.field?.isNone || site.field? == entry.field?) &&
  (entry.slot?.isNone || site.slot? == entry.slot?) &&
  (entry.known?.isNone || site.known? == entry.known?)

/-- The value is known to be `box(cidx)`: a scalar whose constructor, one without fields, is
known (bound by `ctor` or refined by a constructor alternative). -/
def Var.isBox (var : Var) : Bool :=
  var.kind == .scalar &&
    match var.ctor? with
    | some info => !info.isRef
    | none => false

/-- The checker's state: every variable in scope, newest first. -/
abbrev State := List (FVarId × Var)

/-- The state of `x`. -/
def State.get? (state : State) (x : FVarId) : Option Var :=
  (state.find? (·.1 == x)).map (·.2)

/-- Replace the state of `x`. -/
def State.set (state : State) (x : FVarId) (var : Var) : State :=
  state.map fun entry => if entry.1 == x then (x, var) else entry

/-- Forget every scalar projection provenance (`Var.slot?`): after an `sset` or `uset`, which
may write the slot of any cell. -/
def State.forgetSlots (state : State) : State :=
  state.map fun (x, var) => (x, { var with slot? := none })

/-- Whether a variable of this kind may read the cell that a reuse switch reuses: it holds no
token and is neither a scalar nor a constant. -/
def Kind.mayRead : Kind → Bool
  | .scalar | .persistent => false
  | kind => kind.tokens == 0

/-- Whether `x`, with the record `var`, may read the cell that the reuse switch of the `resetjp`
token `t` reuses: its kind may (`Kind.mayRead`), and `x` is the origin of no other token. -/
def State.mayReadCell (state : State) (t x : FVarId) (var : Var) : Bool :=
  var.kind.mayRead && !state.any fun (u, w) => u != t && match w.kind with
    | .token _ origin _ => origin == x
    | _ => false

/-- Whether some record of `x` in `state` may read the reused cell (`State.mayReadCell`). -/
def State.mayReadCellAt (state : State) (t x : FVarId) : Bool :=
  state.any fun (y, var) => y == x && state.mayReadCell t y var

/-- The record `var` of `x` without the facts that the fast arm of the reuse switch of `t` can
make false: a constructor with fields when `x` may read the cell, and a field or slot fact whose
origin may read it. -/
def State.forgetCellVar (state : State) (t x : FVarId) (var : Var) : Var :=
  { var with
    ctor? := var.ctor?.filter fun info => !(info.isRef && state.mayReadCell t x var)
    field? := var.field?.filter fun fact => !state.mayReadCellAt t fact.1
    slot? := var.slot?.filter fun fact => !state.mayReadCellAt t fact.1 }

/-- Forget, before the arms of the reuse switch of the `resetjp` token `t`, the facts about the
reused cell that its fast arm makes false (`State.forgetCellVar`). -/
def State.forgetCell (state : State) (t : FVarId) : State :=
  state.map fun entry => (entry.1, state.forgetCellVar t entry.1 entry.2)

/-- The entry state of a join point: its parameters and every variable in scope at it. It is a
`State`; the second name marks the states that `Witness.joins` supplies and `check` verifies. -/
abbrev Entry := State

/-- The rule a rejected program breaks. -/
inductive Rule where
  /-- The traversal budget ran out. -/
  | outOfFuel
  /-- A variable is not in scope. -/
  | unbound
  /-- A use of a variable whose value may have been freed. -/
  | dead
  /-- A value without a token in an owned position (call, constructor, `return`, `jmp`). -/
  | borrowedConsumed
  /-- A reset token used as an ordinary value. -/
  | tokenEscapes
  /-- `isShared` outside the `isShared` switch of `ExpandResetReuse`, a `cases` on an `isShared`
  result or a `resetjp` flag whose arms are not the expansion's, or a flag used other than as
  the discriminant of a reuse switch (see the module docstring). -/
  | isSharedShape
  /-- A reference-count operation on a scalar. -/
  | notReference
  /-- `inc` or `dec` with `check = false` on a value not known to be a pointer. -/
  | uncheckedOnScalar
  /-- A `persistent` reference-count operation on a value that is not persistent. -/
  | persistentFlag
  /-- `dec x n` with `n ≠ 1`. -/
  | decCount
  /-- `dec` with an object count that does not match the known constructor. -/
  | decObjects
  /-- `dec` of a `resetjp` token. -/
  | decToken
  /-- `del` of a value that is not a token. -/
  | delNonToken
  /-- `oset` outside the fast arm of a reuse switch. -/
  | osetShared
  /-- `setTag` outside the fast arm of a reuse switch. -/
  | setTagShared
  /-- `reset` of a value without a token or not known to be a pointer, or an `isShared` switch
  on a variable that does not hold exactly one token or is not known to be a pointer. -/
  | resetBorrowed
  /-- `reuse` of something that is not a `reset` token, or of a token of another size; a reuse
  switch whose constructor or arguments do not have the size of the token. -/
  | reuseNonToken
  /-- A scalar store of the slow arm of a reuse switch that does not store the value projected
  from the same slot of the origin (the fast arm keeps the origin's value). -/
  | scalarStore
  /-- A reuse switch whose origin has a known constructor of another layout than the allocation
  of the slow arm, or of another tag when the fast arm sets none. -/
  | reuseLayout
  /-- A reuse switch whose origin has no known constructor. -/
  | reuseCtorUnknown
  /-- A closure application (`fvar`) bound at a type that is neither a reference type nor
  `tagged`. -/
  | closureApplication
  /-- A partial application (`pap`) bound at a type that is not a reference type. -/
  | partialApplication
  /-- A call to a function with no known borrow flags. -/
  | unknownSignature
  /-- A call or a jump with the wrong number of arguments. -/
  | arity
  /-- An argument in a borrowed position is dead after the owned arguments are consumed. -/
  | borrowedDead
  /-- A token is left at `return`, or held by a variable bound after the join point at `jmp`. -/
  | leak
  /-- A jump to a join point not in scope. -/
  | unknownJoin
  /-- The witness has no entry for a join point. -/
  | missingEntry
  /-- The entry does not list exactly the variables in scope and the parameters. -/
  | entryDomain
  /-- A parameter's entry kind does not follow its type and borrow flag. -/
  | entryKind
  /-- The state at a jump does not match the entry. -/
  | entryMismatch
  /-- An exported or `_boxed` declaration has a borrowed parameter. -/
  | entryBorrows
  /-- A call passes, for a parameter whose constructor the callee assumes, an argument not known
  to hold that constructor. -/
  | argCtorUnknown

/-- The untrusted and the assumed inputs of `check`. -/
structure Witness where
  /-- Borrow flags of functions of other modules, by name (assumed, from `impureSigExt`). -/
  imports : List (Name × List Bool) := []
  /-- The exported declarations (assumed, from the `export` attribute). -/
  exported : List Name := []
  /-- The entry state of every join point, per declaration (a hint; `check` verifies it). -/
  joins : List (Name × List (FVarId × Entry)) := []

/-- What a join point in scope needs at a jump. -/
structure Join where
  params : List (Param .impure)
  /-- The variables in scope at the join point. -/
  domain : List FVarId
  /-- The entry state (from the witness; empty while searching). -/
  entry : Entry

/-- The checker's context. -/
structure Ctx where
  program : Program
  witness : Witness
  /-- The entries of the current declaration's join points. -/
  entries : List (FVarId × Entry)
  joins : List (FVarId × Join) := []
  /-- Search mode records jump states instead of checking them against `entries`. -/
  search : Bool := false
  /-- The constructors assumed of the parameters of the declarations of the program, by name
  and position (none by default), which every call must meet. -/
  calls : List (Name × List (Option CtorInfo)) := []

/-- What a walk returns: in search mode the states at jumps to join points and the computed
join point entries; in check mode nothing. -/
structure Out where
  sites : List (FVarId × Entry) := []
  joins : List (FVarId × Entry) := []

/-- Concatenate two outputs. -/
def Out.append (left right : Out) : Out :=
  ⟨left.sites ++ right.sites, left.joins ++ right.joins⟩

/-- Fail with `rule` unless `condition` holds. -/
def require (condition : Bool) (rule : Rule) : Except Rule Unit :=
  if condition then .ok () else .error rule

/-- The state of `x`, or `Rule.unbound`. -/
def lookup (state : State) (x : FVarId) : Except Rule Var :=
  match State.get? state x with
  | some var => .ok var
  | none => .error .unbound

/-- Whether `x` is alive: it holds a token, or it is a borrow all of whose backers are alive.
`fuel` bounds the chain of backers. -/
def aliveWithFuel (state : State) : Nat → FVarId → Bool
  | 0, _ => false
  | fuel + 1, x =>
      match State.get? state x with
      | none => false
      | some var =>
          match var.kind with
          | .owned n => 0 < n
          | .borrowed backers n => 0 < n || backers.all (aliveWithFuel state fuel)
          | _ => true

/-- Liveness with enough fuel for any chain of backers in `state`. -/
def State.alive (state : State) (x : FVarId) : Bool := aliveWithFuel state (state.length + 1) x

/-- Fail with `Rule.dead` unless `x` is alive. -/
def requireAlive (state : State) (x : FVarId) : Except Rule Var := do
  let var ← lookup state x
  require (State.alive state x) .dead
  return var

/-- Fail unless `x` is not a token (`Rule.tokenEscapes`) or a `resetjp` flag
(`Rule.isSharedShape`): the values a borrowed position, a jump argument or a scalar operand
accepts. -/
def requireOrdinary (state : State) (x : FVarId) : Except Rule Unit :=
  match State.get? state x with
  | some { kind := .token .., .. } => .error .tokenEscapes
  | some { kind := .flag, .. } => .error .isSharedShape
  | _ => .ok ()

/-- Fail unless `x` is a live ordinary reference (not a scalar, token or flag). -/
def requireReference (state : State) (x : FVarId) : Except Rule Var := do
  let var ← requireAlive state x
  match var.kind with
  | .owned _ | .borrowed _ _ | .persistent => return var
  | .scalar => .error .notReference
  | .flag => .error .isSharedShape
  | .token .. => .error .tokenEscapes

/-- `requireReference`, or a variable known to be `box(cidx)`: the operands of `inc` and `dec`
(see the module docstring). -/
def requireCounted (state : State) (x : FVarId) : Except Rule Var :=
  match State.get? state x with
  | some var => if var.isBox then .ok var else requireReference state x
  | none => requireReference state x

/-- `requireOrdinary` for every variable argument. -/
def requireOrdinaryArgs (state : State) : List (Arg .impure) → Except Rule Unit
  | [] => .ok ()
  | .fvar x :: args => do
      requireOrdinary state x
      requireOrdinaryArgs state args
  | _ :: args => requireOrdinaryArgs state args

/-- Whether the argument paired with each constructor at a reference layout of `ctors` is a
variable whose record knows that constructor. -/
def argsHaveCtors (state : State) (args : List (Arg .impure))
    (ctors : List (Option CtorInfo)) : Bool :=
  (args.zip ctors).all fun entry => match entry.2 with
    | some info => !info.isRef || match entry.1 with
        | .fvar y => (State.get? state y).any fun var => var.ctor? == some info
        | _ => false
    | none => true

/-- Consume one token of `x`; scalars and persistent values cost nothing. -/
def consume (state : State) (x : FVarId) : Except Rule State := do
  let var ← lookup state x
  match var.kind with
  | .scalar | .persistent => return state
  | .owned (n + 1) => return State.set state x { var with kind := .owned n }
  | .borrowed backers (n + 1) => return State.set state x { var with kind := .borrowed backers n }
  | .owned 0 => .error .dead
  | .borrowed _ 0 => .error .borrowedConsumed
  | .flag => .error .isSharedShape
  | .token .. => .error .tokenEscapes

/-- Consume every variable argument. -/
def consumeArgs (state : State) : List (Arg .impure) → Except Rule State
  | [] => .ok state
  | .fvar x :: args => do consumeArgs (← consume state x) args
  | _ :: args => consumeArgs state args

/-- A fresh variable of type `type`: owned with one token, or a scalar. -/
def freshVar (type : Expr) : Var :=
  match refType type with
  | some definite => { kind := .owned 1, definite }
  | none => { kind := .scalar }

/-- The initial state of a parameter of a declaration. -/
def paramVar (param : Param .impure) : Var :=
  match refType param.type with
  | some definite =>
      { kind := if param.borrow then .borrowed [] 0 else .owned 1, definite }
  | none => { kind := .scalar }

/-- The initial state of the walk over a declaration with the parameters `params` (`walkDecl`):
each parameter with `paramVar`, the last one first. -/
def paramState (params : List (Param .impure)) : State :=
  params.reverse.map fun param => (param.fvarId, paramVar param)

/-- `state` with the variables of `ctors` known to hold their constructors: the variable `x` of
the first entry `(x, info)` of `ctors` for `x` gets the constructor `info` (`ctor?`); the other
variables keep their records. -/
def State.assume (state : State) (ctors : List (FVarId × CtorInfo)) : State :=
  state.map fun entry =>
    (entry.1, { entry.2 with ctor? := (ctors.lookup entry.1).or entry.2.ctor? })

/-- The parameters of `params` with the constructors that `ctors` assumes of them, by position. -/
def paramCtors (params : List (Param .impure)) (ctors : List (Option CtorInfo)) :
    List (FVarId × CtorInfo) :=
  (params.zip ctors).filterMap fun entry => entry.2.map (entry.1.fvarId, ·)

/-- The initial state of the walk over a declaration with the parameters `params` whose
constructors `ctors` assumes, by position (`walkDecl`): `paramState params`, where a parameter at
the position of `some info` holds the constructor `info`. -/
def assumedState (params : List (Param .impure)) (ctors : List (Option CtorInfo)) : State :=
  State.assume (paramState params) (paramCtors params ctors)

/-- The borrow flags of `f`: its parameters' when it is a declaration of the program, else
the imported ones. -/
def signature (ctx : Ctx) (f : Name) : Option (List Bool) :=
  match ctx.program.decls.find? (·.name == f) with
  | some decl => some (decl.params.toList.map (·.borrow))
  | none => ctx.witness.imports.lookup f

/-- The parents of a derived borrow from an `Array` access, by argument position. -/
def derivedParents (f : Name) : Option (List Nat) :=
  if f == `Array.getInternalBorrowed then some [1]
  else if f == `Array.get!InternalBorrowed then some [1, 2]
  else if f == `Array.ugetBorrowed then some [1]
  else none

/-- The variable arguments at `positions`. -/
def argsAt (args : List (Arg .impure)) (positions : List Nat) : List FVarId :=
  positions.filterMap fun i =>
    match (args[i]? : Option (Arg .impure)) with
    | some (.fvar x) => some x
    | _ => none

/-- Fail unless every variable argument is alive. -/
def requireAliveArgs (state : State) (args : List (Arg .impure)) : Except Rule Unit :=
  require (args.all fun (arg : Arg .impure) => match arg with
    | .fvar x => State.alive state x
    | _ => true) .dead

/-- A call with borrow flags `flags`: consume the owned positions, then require the borrowed
ones to be alive. -/
def call (state : State) (flags : List Bool) (args : List (Arg .impure)) :
    Except Rule State := do
  require (flags.length == args.length) .arity
  requireAliveArgs state args
  let pairs := flags.zip args
  let owned := pairs.filterMap fun (borrow, arg) => if borrow then none else some arg
  let state ← consumeArgs state owned
  let borrowed := pairs.filterMap fun (borrow, arg) => if borrow then some arg else none
  require (borrowed.all fun (arg : Arg .impure) => match arg with
    | .fvar x => State.alive state x
    | _ => true) .borrowedDead
  requireOrdinaryArgs state borrowed
  return state

/-- The state after `let decl`, before the continuation. -/
def letValue (ctx : Ctx) (state : State) (decl : LetDecl .impure) : Except Rule State := do
  let x := decl.fvarId
  let fresh := freshVar decl.type
  match decl.value with
  | .lit _ | .erased => return (x, fresh) :: state
  | .fvar f args =>
      -- `lean_apply_n` takes the reference of the closure and of each argument.
      if (refType decl.type).isSome || isTaggedType decl.type then
        return (x, fresh) :: (← call state (List.replicate (args.size + 1) false)
          (.fvar f :: args.toList))
      else .error .closureApplication
  | .pap _ args _ =>
      -- `lean_alloc_closure` takes no reference and each `lean_closure_set` moves the reference
      -- of one argument into the closure: a partial application consumes every argument.
      if (refType decl.type).isSome then
        requireAliveArgs state args.toList
        let state ← consumeArgs state args.toList
        return (x, { kind := .owned 1, definite := true }) :: state
      else .error .partialApplication
  | .ctor info args _ =>
      requireAliveArgs state args.toList
      let state ← consumeArgs state args.toList
      if info.isRef then
        return (x, { fresh with definite := true, ctor? := some info }) :: state
      else
        -- A constructor without fields is `box(cidx)`: it holds no reference.
        return (x, { kind := .scalar, ctor? := some info }) :: state
  | .oproj i y _ =>
      let parent ← requireAlive state y
      match parent.kind with
      | .token .. => .error .tokenEscapes
      | .flag => .error .isSharedShape
      | .scalar => .error .notReference
      | _ =>
          -- `oproj i y` reads a field of the cell `y` points to, so in the continuation `y` is
          -- known to be a pointer (see the module docstring).
          let state := State.set state y { parent with definite := true }
          match refType decl.type with
          | some definite =>
              return (x, { kind := .borrowed [y] 0, definite, field? := some (y, i) }) :: state
          | none => return (x, fresh) :: state
  | .uproj i y _ =>
      discard <| requireAlive state y
      requireOrdinary state y
      return (x, { fresh with slot? := some (y, .usize i) }) :: state
  | .sproj i offset y _ =>
      discard <| requireAlive state y
      requireOrdinary state y
      let slot? := (scalarTypeName? decl.type).map fun type => (y, Slot.scalar i offset type)
      return (x, { fresh with slot? }) :: state
  | .unbox y _ | .box _ y _ =>
      discard <| requireAlive state y
      requireOrdinary state y
      return (x, fresh) :: state
  | .isShared _ _ => .error .isSharedShape
  | .fap f args _ =>
      if args.isEmpty then
        match refType decl.type with
        | some definite => return (x, { kind := .persistent, definite }) :: state
        | none => return (x, fresh) :: state
      else
        match derivedParents f with
        | some positions =>
            requireAliveArgs state args.toList
            requireOrdinaryArgs state args.toList
            let parents := (argsAt args.toList positions).filter fun y =>
              match State.get? state y with
              | some var => !(var.kind == .scalar)
              | none => false
            match refType decl.type with
            | some definite => return (x, { kind := .borrowed parents 0, definite }) :: state
            | none => return (x, fresh) :: state
        | none =>
            match signature ctx f with
            | none => .error .unknownSignature
            | some flags =>
                require (argsHaveCtors state args.toList ((ctx.calls.lookup f).getD []))
                  .argCtorUnknown
                return (x, fresh) :: (← call state flags args.toList)
  | .reset size y _ =>
      let var ← requireAlive state y
      require (var.definite && 0 < var.kind.tokens) .resetBorrowed
      let state ← consume state y
      return (x, { kind := .token none y size }) :: state
  | .reuse token info _ args _ =>
      let var ← lookup state token
      match var.kind with
      | .token none _ size =>
          require (size == info.size) .reuseNonToken
          requireAliveArgs state args.toList
          let state ← consumeArgs (State.set state token { var with kind := .owned 0 }) args.toList
          return (x, { fresh with definite := fresh.definite || info.isRef, ctor? := some info }) ::
            state
      | _ => .error .reuseNonToken
  | .proj _ _ _ h => nomatch h
  | .const _ _ _ h => nomatch h

/-- The flag rules shared by `inc` and `dec`. -/
def rcFlags (var : Var) (check persistent : Bool) : Except Rule Unit := do
  require (!persistent || var.kind == .persistent) .persistentFlag
  require (check || var.definite) .uncheckedOnScalar

/-- No variable holds a token or a reset token. -/
def noTokens (state : State) : Bool :=
  state.all fun (_, var) =>
    match var.kind with
    | .owned n | .borrowed _ n => n == 0
    | .token .. => false
    | _ => true

/-- The state in alternative `alt` of `cases discr`. -/
def refineAlt (state : State) (discr : FVarId) (alt : Alt .impure) : State :=
  match alt with
  | .ctorAlt info _ _ =>
      match State.get? state discr with
      | some var =>
          if var.kind == .scalar then State.set state discr { var with known? := some info.cidx }
          else if info.isRef then
            State.set state discr { var with definite := true, ctor? := some info }
          else
            -- A constructor without fields is `box(cidx)`: it holds no reference.
            State.set state discr { var with kind := .scalar, ctor? := some info }
      | none => state
  | .default _ => state
  | .alt _ _ _ h => nomatch h

/-- The code of an alternative. -/
def altCode : Alt .impure → Code .impure
  | .ctorAlt _ code _ => code
  | .default code => code
  | .alt _ _ _ h => nomatch h

/-- At a jump: dead variables become `owned 0`, and borrows with tokens become owned. -/
def normalize (state : State) : State :=
  state.map fun (x, var) =>
    if !State.alive state x then (x, { var with kind := .owned 0 })
    else match var.kind with
      | .borrowed _ (n + 1) => (x, { var with kind := .owned (n + 1) })
      | _ => (x, var)

/-- The backers of a borrowed argument at a jump, through borrows without tokens. -/
def backing (state : State) : Nat → FVarId → List FVarId
  | 0, _ => []
  | fuel + 1, x =>
      match State.get? state x with
      | some { kind := .borrowed backers 0, .. } => backers.flatMap (backing state fuel)
      | some { kind := .persistent, .. } => []
      -- A scalar is never freed: a borrow of it needs no backer.
      | some { kind := .scalar, .. } => []
      | _ => [x]

/-- Transfer the owned arguments of a jump, given the entry kind of each parameter. -/
def transfer (state : State) : List (Var × Arg .impure) → Except Rule State
  | [] => .ok state
  | (entry, arg) :: rest => do
      let state ← match entry.kind, arg with
        | .owned _, .fvar x => do
            discard <| requireAlive state x
            consume state x
        | _, _ => pure state
      transfer state rest

/-- Whether `entry` is a valid entry kind for a parameter of a join point other than the
`resetjp` of an `isShared` switch: it follows the type and borrow flag. -/
def paramEntryKind (param : Param .impure) (var : Var) : Bool :=
  match refType param.type, var.kind with
  | none, .scalar => true
  | some _, .borrowed _ 0 => param.borrow
  | some _, .owned 1 => !param.borrow
  | _, _ => false

/-- The entry a search proposes for a parameter from one jump. Borrowed parameters use the
state after the owned arguments were transferred. -/
def proposeParam (before after : State) (param : Param .impure) (arg : Arg .impure) : Var :=
  match refType param.type with
  | none => { kind := .scalar }
  | some definite =>
      match arg with
      | .fvar x =>
          let var := (State.get? before x).getD { kind := .owned 0 }
          if param.borrow then
            { var with kind := .borrowed (backing after (after.length + 1) x) 0,
                       definite := definite || var.definite }
          else { var with kind := .owned 1, definite := definite || var.definite }
      | _ =>
          if param.borrow then { kind := .borrowed [] 0, definite }
          else { kind := .owned 1, definite }

/-- The common knowledge of two entries of one join point (search mode). -/
def meetVar (left right : Var) : Var :=
  { kind := match left.kind, right.kind with
      | .token .., _ => left.kind
      | _, .token .. => right.kind
      -- A `box(cidx)` satisfies an owned entry (see `jump`).
      | .scalar, .owned n => if left.isBox then .owned n else left.kind
      | _, _ => left.kind
    definite := left.definite && right.definite
    ctor? := if left.ctor? == right.ctor? then left.ctor? else none
    field? := if left.field? == right.field? then left.field? else none
    slot? := if left.slot? == right.slot? then left.slot? else none
    known? := if left.known? == right.known? then left.known? else none }

/-- The meet of two entries, key by key. -/
def meetEntry (left right : Entry) : Entry :=
  left.map fun (x, var) =>
    match right.lookup x with
    | some other => (x, meetVar var other)
    | none => (x, var)

/-- `entry` lists exactly the variables of `state` and the parameters. -/
def entryDomain (state : State) (params : List (Param .impure)) (entry : Entry) : Bool :=
  entry.length == state.length + params.length &&
  state.all (fun (x, _) => entry.any (·.1 == x)) &&
  params.all (fun param => entry.any (·.1 == param.fvarId))

/-- What the entry of a parameter claims about its value holds of the argument (`none` for
`box(0)`), counting the parameter's own type. -/
def paramImplies (param : Param .impure) (argument : Option Var) (entry : Var) : Bool :=
  let site := argument.getD { kind := .scalar }
  { site with definite := site.definite || refType param.type == some true }.implies entry

/-- A jump to join point `join` with arguments `args`. In check mode it returns the empty
output after comparing with the entry; in search mode it returns the proposed entry.
`fixed? = some params` is the jump of an `isShared` switch to its `resetjp`: the caller has
moved the tokens, and `params` are the parameter kinds a search proposes. -/
def jump (ctx : Ctx) (state : State) (target : FVarId) (join : Join)
    (args : List (Arg .impure)) (fixed? : Option (List Var) := none) : Except Rule Out := do
  require (join.params.length == args.length) .arity
  requireOrdinaryArgs state args
  let pairs := join.params.zip args
  -- The entry kinds of the parameters: proposed (search) or from the witness (check).
  let first := pairs.map fun (param, arg) =>
    if ctx.search then proposeParam state state param arg
    else (join.entry.lookup param.fvarId).getD { kind := .owned 0 }
  let state' ← if fixed?.isSome then pure state else transfer state (first.zip args)
  let params := if ctx.search then
      fixed?.getD (pairs.map fun (param, arg) => proposeParam state state' param arg)
    else first
  let site := normalize state'
  -- Borrowed parameters: a live argument with the entry's backers.
  for ((param, arg), entry) in pairs.zip params do
    match arg, param.borrow, entry.kind with
    | .fvar x, true, .borrowed backers 0 =>
        require (State.alive state' x) .borrowedDead
        require (sameElements (backing state' (state'.length + 1) x) backers) .entryMismatch
    | .fvar x, true, _ =>
        require (State.alive state' x) .borrowedDead
    | _, _, _ => pure ()
  let visible := site.filter fun (x, _) => join.domain.contains x
  let local_ := site.filter fun (x, _) => !join.domain.contains x
  require (noTokens local_) .leak
  if ctx.search then
    return { sites := [(target, (join.params.map (·.fvarId)).zip params ++ visible)] }
  else
    require (visible.all fun (x, var) =>
      match join.entry.lookup x with
      | some entry =>
          -- A `box(cidx)` satisfies an entry `owned n` (see the module docstring).
          (var.kind.agrees entry.kind || var.isBox && entry.kind matches .owned _) &&
            var.implies entry
      | none => false) .entryMismatch
    require ((pairs.zip params).all fun ((param, arg), entry) =>
      paramImplies param (match arg with
        | .fvar x => State.get? state x
        | _ => none) entry) .entryMismatch
    return {}

/-! ### The `isShared` switch and the reuse switch -/

/-- The fast arm of the `isShared` switch on `x` with result `c` before the `resetjp` `j`:
`(let u := oproj[i] x; dec u)*; jmp j x c`. Returns the pairs `(u, i)`. `fuel` bounds the
length. -/
def releasedFields (j x c : FVarId) : Nat → Code .impure → Option (List (FVarId × Nat))
  | 0, _ => none
  | fuel + 1, .let { fvarId := u, value := .oproj i y _, .. } (.dec u' 1 true false none next _) =>
      if y == x && u' == u then (releasedFields j x c fuel next).map ((u, i) :: ·) else none
  | _ + 1, .jmp j' args => if j' == j && args.toList == [.fvar x, .fvar c] then some [] else none
  | _ + 1, _ => none

/-- The slow arm of the `isShared` switch on `x` with result `c` before the `resetjp` `j`:
`(inc z)*; dec x; jmp j ◾ c`. Returns the variables `z`. `fuel` bounds the length. -/
def maskedFields (j x c : FVarId) : Nat → Code .impure → Option (List FVarId)
  | 0, _ => none
  | fuel + 1, .inc z 1 true false next _ => (maskedFields j x c fuel next).map (z :: ·)
  | _ + 1, .dec x' 1 true false none (.jmp j' args) _ =>
      if x' == x && j' == j && args.toList == [.erased, .fvar c] then some [] else none
  | _ + 1, _ => none

/-- The `isShared` switch of `ExpandResetReuse` after the join point `j (t f)` (see the module
docstring), read off the code. -/
structure ResetSwitch where
  /-- The token parameter `t` of the `resetjp`. -/
  token : FVarId
  /-- The flag parameter `f` of the `resetjp`. -/
  flag : FVarId
  /-- The result `c` of `isShared x`. -/
  check : FVarId
  /-- The tested variable `x`. -/
  origin : FVarId
  /-- The fields the fast arm releases, with the variables that project them. -/
  released : List (FVarId × Nat)
  /-- The variables the slow arm increments. -/
  masked : List FVarId

/-- The number of object fields of the cell of an `isShared` switch. -/
def ResetSwitch.size (sw : ResetSwitch) : Nat := sw.masked.length + sw.released.length

/-- The `isShared` switch that follows the join point `decl`, when the continuation `next` has
its shape. `fuel` bounds the length of the arms. -/
def resetSwitchOf? (fuel : Nat) (decl : FunDecl .impure) (next : Code .impure) :
    Option ResetSwitch :=
  match decl.params.toList, next with
  | [t, f], .let { fvarId := c, value := .isShared x _, .. } (.cases (.mk _ _ discr alts)) =>
      match alts.toList with
      | [.ctorAlt fastInfo fast _, .ctorAlt slowInfo slow _] =>
          if discr == c && c != x && fastInfo.cidx == 0 && slowInfo.cidx == 1 &&
              !t.borrow && !f.borrow && (refType t.type).isSome && (refType f.type).isNone then
            match releasedFields decl.fvarId x c fuel fast,
                maskedFields decl.fvarId x c fuel slow with
            | some released, some masked =>
                some { token := t.fvarId, flag := f.fvarId, check := c, origin := x, released,
                       masked }
            | _, _ => none
          else none
      | _ => none
  | _, _ => none

/-- Whether `entry` gives the parameters of the `resetjp` of `sw` their kinds: the token
`Kind.token (some f) x n` and the flag `Kind.flag`. -/
def ResetSwitch.entryKinds (sw : ResetSwitch) (entry : Entry) : Bool :=
  (entry.lookup sw.token).map (·.kind) == some (.token (some sw.flag) sw.origin sw.size) &&
  (entry.lookup sw.flag).map (·.kind) == some .flag

/-- Whether the variables of `sw` are distinct where its arms need it: every variable `u` that
the fast arm projects differs from `x`, from `c` and from every variable of `state`, every
variable `z` that the slow arm increments differs from `c` and from `x`, and `c` is not a variable
of `state`. -/
def ResetSwitch.namesFresh (sw : ResetSwitch) (state : State) : Bool :=
  sw.released.all (fun p => p.1 != sw.origin && p.1 != sw.check && (State.get? state p.1).isNone) &&
    sw.masked.all (· != sw.check) && sw.masked.all (· != sw.origin) &&
    (State.get? state sw.check).isNone

/-- The `isShared` switch `sw` before its `resetjp` `target`: its variables are distinct
(`ResetSwitch.namesFresh`), both arms are checked as a whole, each under its value of `c`, and
each jumps to `target` with the parameter kinds of `ResetSwitch.entryKinds`. -/
def resetSwitch (ctx : Ctx) (state : State) (target : FVarId) (join : Join)
    (sw : ResetSwitch) : Except Rule Out := do
  require (sw.namesFresh state) .isSharedShape
  let x := sw.origin
  let var ← lookup state x
  require (var.kind.tokens == 1 && var.definite) .resetBorrowed
  -- Every incremented variable is a live borrowed projection of `x`.
  let some masked := sw.masked.mapM (fun z =>
      match State.get? state z with
      | some { kind := .borrowed backers m, field? := some (y, i), .. } =>
          if y == x && State.alive state z then some (z, backers, m, i) else none
      | _ => none) | .error .isSharedShape
  let size := sw.size
  let indices := masked.map (·.2.2.2) ++ sw.released.map (·.2)
  require (distinct indices && indices.all (· < size) &&
    (var.ctor?.all (·.size == size))) .isSharedShape
  let params : List Var := [{ kind := .token (some sw.flag) x size }, { kind := .flag }]
  -- `c = 0`: every masked projection owns its field, and the token of `x` moves into `t`.
  let fast := masked.foldl (init := state) fun state (z, _, m, _) =>
    match State.get? state z with
    | some other => State.set state z { other with kind := .owned (m + 1) }
    | none => state
  let fast := (sw.check, { kind := .scalar, known? := some 0 }) ::
    State.set fast x { var with kind := .owned 0 }
  let fastOut ← jump ctx fast target join [.fvar x, .fvar sw.check] (some params)
  -- `c = 1`: every masked projection gets a token, and `x` is released; `t` is `box(0)`.
  let slow := masked.foldl (init := state) fun state (z, backers, m, _) =>
    match State.get? state z with
    | some other => State.set state z { other with kind := .borrowed backers (m + 1) }
    | none => state
  let slow := (sw.check, { kind := .scalar, known? := some 1 }) ::
    State.set slow x { var with kind := .owned 0 }
  let slowOut ← jump ctx slow target join [.erased, .fvar sw.check] (some params)
  return fastOut.append slowOut

/-- `(oset t[i] := v)*; jmp r t`: the stores and `r`. `fuel` bounds the length. -/
def storedFields (t : FVarId) : Nat → Code .impure → Option (List (Nat × Arg .impure) × FVarId)
  | 0, _ => none
  | fuel + 1, .oset t' i v next _ =>
      if t' == t then (storedFields t fuel next).map fun (stores, r) => ((i, v) :: stores, r)
      else none
  | _ + 1, .jmp r args => if args.toList == [.fvar t] then some ([], r) else none
  | _ + 1, _ => none

/-- `(sset a[i, offset] : type := y | uset a[i] := y)*; jmp r a`: the stores, each with its slot
(`none` when the type of an `sset` is not a constant), and `r`. `fuel` bounds the length. -/
def storedScalars (a : FVarId) :
    Nat → Code .impure → Option (List (Option Slot × FVarId) × FVarId)
  | 0, _ => none
  | fuel + 1, .sset a' i offset y type next _ =>
      if a' == a then
        (storedScalars a fuel next).map fun (ys, r) =>
          (((scalarTypeName? type).map (Slot.scalar i offset), y) :: ys, r)
      else none
  | fuel + 1, .uset a' i y next _ =>
      if a' == a then (storedScalars a fuel next).map fun (ys, r) => ((some (.usize i), y) :: ys, r)
      else none
  | _ + 1, .jmp r args => if args.toList == [.fvar a] then some ([], r) else none
  | _ + 1, _ => none

/-- The reuse switch of `ExpandResetReuse` on the flag of a `resetjp` token (see the module
docstring), read off its two arms. -/
structure ReuseSwitch where
  /-- The tag the fast arm sets, if it sets one. -/
  tag? : Option Nat
  /-- The object fields the fast arm stores, with their values. -/
  stores : List (Nat × Arg .impure)
  /-- The allocation of the slow arm. -/
  alloc : LetDecl .impure
  /-- The constructor of the allocation. -/
  info : CtorInfo
  /-- The arguments of the allocation. -/
  args : List (Arg .impure)
  /-- The scalar stores of the slow arm into the allocation: the slot and the stored variable. -/
  scalars : List (Option Slot × FVarId)
  /-- The join point both arms jump to. -/
  target : FVarId

/-- The reuse switch on the token `t`, when the alternatives `alts` have its shape. `fuel`
bounds the length of the arms. -/
def reuseSwitchOf? (fuel : Nat) (t : FVarId) (alts : List (Alt .impure)) :
    Option ReuseSwitch :=
  match alts with
  | [.ctorAlt fastInfo fast _, .ctorAlt slowInfo slow _] =>
      let fast? := match fast with
        | .setTag t' cidx next _ =>
            if t' == t then (storedFields t fuel next).map fun (stores, r) => (some cidx, stores, r)
            else none
        | _ => (storedFields t fuel fast).map fun (stores, r) => (none, stores, r)
      match fast?, slow with
      | some (tag?, stores, target), .let alloc next =>
          match alloc.value with
          | .ctor info args _ =>
              match storedScalars alloc.fvarId fuel next with
              | some (scalars, target') =>
                  if fastInfo.cidx == 0 && slowInfo.cidx == 1 && target == target' then
                    some { tag?, stores, alloc, info, args := args.toList, scalars, target }
                  else none
              | none => none
          | _ => none
      | _, _ => none
  | _ => none

/-- The `resetjp` token whose flag is `f`, with its origin and size. -/
def State.tokenOf? (state : State) (f : FVarId) : Option (FVarId × FVarId × Nat) :=
  state.findSome? fun (t, var) =>
    match var.kind with
    | .token (some flag) origin size => if flag == f then some (t, origin, size) else none
    | _ => none

/-- The reuse switch `cases f` on the flag `f` of a `resetjp` token `t`: both arms consume the
arguments of the constructor and pass an owned object to the same join point, and `t` is spent
in both. Both start from the state without the facts about the cell of `t` that the stores of the
fast arm can make false (`State.forgetCell`). -/
def reuseSwitch (ctx : Ctx) (state : State) (fuel : Nat) (cases : Cases .impure) :
    Except Rule Out := do
  let some (t, origin, size) := State.tokenOf? state cases.discr | .error .isSharedShape
  let some sw := reuseSwitchOf? fuel t cases.alts.toList | .error .isSharedShape
  let some join := ctx.joins.lookup sw.target | .error .unknownJoin
  require (sw.info.size == size && sw.args.length == size) .reuseNonToken
  -- The fast arm stores arguments at distinct positions, and a position it does not store
  -- holds the argument projected from that position of `origin`.
  let self := (List.range size).all fun i =>
    match sw.stores.lookup i, sw.args[i]? with
    | some value, some arg => value == arg
    | none, some (.fvar y) => ((State.get? state y).bind (·.field?)) == some (origin, i)
    | _, _ => false
  require (distinct (sw.stores.map (·.1)) && sw.stores.all (·.1 < size) && self) .isSharedShape
  -- The tag: the fast arm sets that of the allocation, or the known constructor of `origin` has
  -- it. The layout: that of the known constructor of `origin`, which is known only from the body
  -- (see the module docstring). Without it the reuse is rejected, also with a `setTag`: the
  -- fields the `isShared` switch counted need not be all the fields of the cell.
  require (sw.tag?.all (· == sw.info.cidx)) .isSharedShape
  let some info := (State.get? state origin).bind (·.ctor?) | .error .reuseCtorUnknown
  require (info.size == sw.info.size && info.usize == sw.info.usize &&
    info.ssize == sw.info.ssize && (sw.tag?.isSome || info.cidx == sw.info.cidx)) .reuseLayout
  -- Every scalar store of the slow arm stores the value projected from the same slot of
  -- `origin` (`ExpandResetReuse` puts the other stores after the `reusejp`): the fast arm keeps
  -- that value in the reused cell.
  require (sw.scalars.all fun (slot?, y) => match slot? with
    | some slot => ((State.get? state y).bind (·.slot?)) == some (origin, slot)
    | none => false) .scalarStore
  -- The fast arm stores into the cell of `t`: forget the facts about it that its stores can make
  -- false.
  let state := State.forgetCell state t
  let ctor? := some sw.info
  -- `f = 0`: the cell `t` takes the arguments.
  requireAliveArgs state sw.args
  let fast ← consumeArgs state sw.args
  let fast := State.set fast t { kind := .owned 1, definite := true, ctor? }
  let fastOut ← jump ctx fast sw.target join [.fvar t]
  -- `f = 1`: `t` is `box(0)`, and a new allocation takes the arguments.
  let slow ← letValue ctx (State.set state t { kind := .owned 0 }) sw.alloc
  for (_, y) in sw.scalars do
    discard <| requireAlive slow y
    requireOrdinary slow y
  let slowOut ← jump ctx slow sw.target join [.fvar sw.alloc.fvarId]
  return fastOut.append slowOut

/-! ### The walk -/

/-- The ownership walk of a body with explicit fuel. -/
def checkCodeWithFuel : Nat → Ctx → State → Code .impure → Except Rule Out
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, ctx, state, code =>
      match code with
      | .let decl next => do
          checkCodeWithFuel fuel ctx (← letValue ctx state decl) next
      | .jp decl next => do
          let target := decl.fvarId
          let params := decl.params.toList
          let join : Join := ⟨params, state.map (·.1), []⟩
          let reset? := resetSwitchOf? fuel decl next
          if ctx.search then
            let ctxNext := { ctx with joins := (target, join) :: ctx.joins }
            let outNext ← match reset? with
              | some sw => resetSwitch ctxNext state target join sw
              | none => checkCodeWithFuel fuel ctxNext state next
            let sites := (outNext.sites.filter (·.1 == target)).map (·.2)
            let default := params.map (fun param => (param.fvarId, paramVar param)) ++ state
            let entry := match sites with
              | [] => default
              | site :: rest => rest.foldl meetEntry site
            let outBody ← checkCodeWithFuel fuel ctx entry decl.value
            return { sites := outNext.sites.filter (·.1 != target) ++ outBody.sites
                     joins := (target, entry) :: outNext.joins ++ outBody.joins }
          else
            let some entry := ctx.entries.lookup target | .error .missingEntry
            require (entryDomain state params entry) .entryDomain
            require (match reset? with
              | some sw => sw.entryKinds entry
              | none => params.all fun param =>
                  match entry.lookup param.fvarId with
                  | some var => paramEntryKind param var
                  | none => false) .entryKind
            discard <| checkCodeWithFuel fuel ctx entry decl.value
            let ctxNext := { ctx with joins := (target, { join with entry }) :: ctx.joins }
            match reset? with
            | some sw => resetSwitch ctxNext state target { join with entry } sw
            | none => checkCodeWithFuel fuel ctxNext state next
      | .jmp target args => do
          let some join := ctx.joins.lookup target | .error .unknownJoin
          jump ctx state target join args.toList
      | .cases cases => do
          let var ← requireAlive state cases.discr
          if var.kind == .flag then reuseSwitch ctx state fuel cases
          else do
            requireOrdinary state cases.discr
            cases.alts.toList.foldlM (init := {}) fun out alt => do
              let alt' := refineAlt state cases.discr alt
              return out.append (← checkCodeWithFuel fuel ctx alt' (altCode alt))
      | .return x => do
          discard <| requireAlive state x
          let state ← consume state x
          require (noTokens state) .leak
          return {}
      | .unreach _ => return {}
      | .oset .. => .error .osetShared
      | .setTag .. => .error .setTagShared
      | .uset x _ y next _ | .sset x _ _ y _ next _ => do
          discard <| requireAlive state x
          requireOrdinary state x
          discard <| requireAlive state y
          requireOrdinary state y
          checkCodeWithFuel fuel ctx state.forgetSlots next
      | .inc x n check persistent next _ => do
          let var ← requireCounted state x
          rcFlags var check persistent
          match var.kind with
          | .owned m =>
              checkCodeWithFuel fuel ctx
                (State.set state x { var with kind := .owned (m + n) }) next
          | .borrowed backers m =>
              checkCodeWithFuel fuel ctx
                (State.set state x { var with kind := .borrowed backers (m + n) }) next
          | _ => checkCodeWithFuel fuel ctx state next
      | .dec x n check persistent objects next _ => do
          require (n == 1) .decCount
          let var ← lookup state x
          match var.kind with
          | .token none _ _ =>
              checkCodeWithFuel fuel ctx (State.set state x { var with kind := .owned 0 }) next
          | .token .. => .error .decToken
          | _ =>
              let var ← requireCounted state x
              rcFlags var check persistent
              require (objects.isNone ||
                (var.definite && (var.ctor?.map (·.size)) == objects)) .decObjects
              if var.kind == .persistent then checkCodeWithFuel fuel ctx state next
              else checkCodeWithFuel fuel ctx (← consume state x) next
      | .del x next _ => do
          let var ← lookup state x
          match var.kind with
          | .token .. =>
              checkCodeWithFuel fuel ctx (State.set state x { var with kind := .owned 0 }) next
          | _ => .error .delNonToken
      | .fun _ _ h => nomatch h
termination_by structural fuel => fuel

/-- Whether `name` is the boxed entry `f._boxed`. -/
def isBoxed : Name → Bool
  | .str _ "_boxed" => true
  | _ => false

/-- Run the walk over one declaration, given its join point entries, from the state of its
parameters with the constructors that `ctors` assumes of them, by position (`assumedState`; an
assumption about the arguments of every call of the declaration, none by default). At each call
`f args` of the body, the arguments must meet the constructors that `calls` assumes of the
parameters of `f` (`argsHaveCtors`, `Rule.argCtorUnknown`; none by default). -/
def walkDecl (P : Program) (W : Witness) (search : Bool) (decl : Decl .impure)
    (ctors : List (Option CtorInfo) := []) (calls : List (Name × List (Option CtorInfo)) := []) :
    Except Rule Out := do
  if isBoxed decl.name || W.exported.contains decl.name then
    require (decl.params.all (!·.borrow)) .entryBorrows
  match decl.value with
  | .extern _ => return {}
  | .code code =>
      let entries := (W.joins.lookup decl.name).getD []
      let state := assumedState decl.params.toList ctors
      checkCodeWithFuel (codeFuel code + 1)
        { program := P, witness := W, entries, search, calls } state code

/-- Check one declaration whose parameters' constructors `ctors` assumes, by position (none by
default); `.error rule` names the first rule it breaks. -/
def checkDecl (P : Program) (W : Witness) (decl : Decl .impure)
    (ctors : List (Option CtorInfo) := []) (calls : List (Name × List (Option CtorInfo)) := []) :
    Except Rule Unit :=
  discard <| walkDecl P W false decl ctors calls

/-- The body walk of `checkDecl` for code `code` with initial state `state`, in check mode. -/
def checkCode (P : Program) (W : Witness) (entries : List (FVarId × Entry)) (state : State)
    (code : Code .impure) : Except Rule Unit :=
  discard <|
    checkCodeWithFuel (codeFuel code + 1) { program := P, witness := W, entries } state code

/-- `check P W ctors calls`: every declaration of `P` passes `checkDecl`, with the constructors of
its parameters that `ctors` assumes, by declaration name and position (none by default), and at
every call `f args` of its body that the walk checks, arguments that meet the constructors that
`calls` assumes of the parameters of `f` (none by default; `check P W ctors ctors` checks the
assumption `ctors` at these calls). -/
def check (P : Program) (W : Witness) (ctors : List (Name × List (Option CtorInfo)) := [])
    (calls : List (Name × List (Option CtorInfo)) := []) : Bool :=
  P.decls.all fun decl =>
    (checkDecl P W decl ((ctors.lookup decl.name).getD []) calls matches .ok ())

/-- What `argsHaveCtors` checks, for every argument paired with a constructor at a reference
layout. -/
theorem argsHaveCtors_eq_true {state : State} {args : List (Arg .impure)}
    {ctors : List (Option CtorInfo)} (h : argsHaveCtors state args ctors = true) :
    ∀ arg info, (arg, some info) ∈ args.zip ctors → info.isRef = true →
      ∃ x var, arg = .fvar x ∧ State.get? state x = some var ∧
        (var.ctor? == some info) = true := by
  intro arg info hmem hisRef
  have hentry := List.all_eq_true.mp h _ hmem
  simp only [hisRef, Bool.not_true, Bool.false_or] at hentry
  cases arg with
  | fvar x =>
      cases hget : State.get? state x with
      | none => simp [hget] at hentry
      | some var =>
          refine ⟨x, var, rfl, hget, ?_⟩
          simpa [hget] using hentry
  | _ => simp at hentry

end CertiLean.Source.Ownership

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `else_eq`
lemmas below. -/
attribute [local simp] CertiLean.Source.Ownership.refType._sparseCasesOn_4.else_eq
