/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.KeepOpt.Source
import CertiLean.Tactic.Certify.Record
import CertiLean.Tactic.Ownership.Search

/-!
# Tests of the ownership checker

Each test runs `Source.Ownership.checkDecl` on one small body, with the witness that
`Tactic.Ownership.search` computes, and the kernel checks the result (`decide +kernel`). For a
rejected body with a join point the test reports the rule of the search walk (`rejectionIn`):
when the walk fails, the search records no entries, and `check` stops at the first join point
with `Rule.missingEntry`.

Accepted:

* `keepOpt`, the recorded `inc p; return p` of `CertiLeanExamples.KeepOpt`;
* `natIdentity` (`inc n; return n`) and `listLength` (a `List.length`-shaped recursion over a
  borrowed list), recorded from Lean 4.35; for `listLength`, also every declaration of the
  recording (`firstRejectionOf`);
* `appendLength`, whose 4.35 output ends in `dec[ref] _x.2` after the call `String.length _x.2`;
* `mapSucc` (a `List.map`-shaped recursion) and `bumpHead`, whose 4.35 output is the
  `resetjp`/`reusejp` expansion of `ExpandResetReuse`: the `isShared` switch and the reuse
  switch of the checker's module docstring, on a list cell matched by a `cases`;
* `reuseSelf`, hand-built: the smallest such expansion, a cell of one field reused with its own
  field, under `cases x | C`; `scalarStoreSelf`, a cell with a scalar field whose slow arm
  stores the projection of that field (a scalar self store);
* `revAcc` and `optMap`, whose `[]` and `none` branches drop the owned discriminant without a
  `dec`: it is the scalar `box(0)`;
* `projectThenDec`, hand-built: `let z := oproj[0] x; inc z; dec x; return z`.

Rejected, hand-built, with the rule `check` or the search walk reports:

* `droppedInc`: `natIdentity` without its `inc` (`Rule.borrowedConsumed`);
* `decBeforeDerivedUse`: `let z := oproj[0] x; dec x; inc z; return z` (`Rule.dead`);
* `resetBorrowed`: a `reset` of a borrowed parameter (`Rule.resetBorrowed`). Lean 4.35 never
  emits this, so the body is written by hand;
* `delBorrowed` and `delOwned`: `del` of a borrowed and of an owned parameter, neither of which
  is a token (`Rule.delNonToken`);
* `osetShared`: an `oset` outside the fast arm of a reuse switch (`Rule.osetShared`);
* an observed `isShared` result, all `Rule.isSharedShape`: `isSharedObserved`
  (`let c := isShared x; return c`), and in the expansion shape
  the flag of the `resetjp` returned (`flagReturned`), stored in a constructor (`flagStored`),
  passed to a call (`flagPassed`) or to another join point (`flagJumped`), an `isShared` switch
  whose slow arm passes `x` instead of `◾` (`resetArmsOther`), and a reuse switch whose slow arm
  allocates nothing (`reuseArmsOther`); `forgedToken`, a witness whose `resetjp` entry makes the
  token parameter an owned object, is rejected by `check` with `Rule.entryKind`;
* a stale projection, `Rule.isSharedShape`: `staleProjection` (an owned projection `p` of
  `x[0]`, `oset x[0] := w`, `q := x[0]`, `dec q`, and a jump that would refill
  the cell with `p`), and `staleProjectionReuse`, its transcription into the fast arm of a reuse
  switch;
* the reuse switch: `scalarStoreOther`, whose slow arm stores a scalar parameter where the fast
  arm keeps the cell's scalar field (`Rule.scalarStore`); `reuseUnknownTag`, `reuseSelf` without
  its `cases x | C`, on an `x` of unknown constructor, whose fast arm sets no tag
  (`Rule.reuseCtorUnknown`); `reuseOtherTag` and `reuseOtherLayout`, the same under a
  `cases` alternative of another tag and of another layout (`Rule.reuseLayout`);
* the recorded structure updates `swapPair` and `setName` (`Rule.reuseCtorUnknown`):
  correct 4.35 output whose reused cell has no `cases` and no `setTag`, so its constructor is
  known only from its type, which impure LCNF does not record;
* the constructor of a reuse origin only from checked evidence: `scalarStoreSelfOrigin`,
  `scalarStoreSelf` without its `cases x | D`
  (`Rule.reuseCtorUnknown`); and a witness cannot supply the constructor: with the witness of
  `reuseSelf`, whose join point entries know that `x` is a `C`, `check` rejects
  `reuseUnknownTag` (`reuseUnknownTag_forgedOrigin_rejected`), and with that of
  `scalarStoreSelf` it rejects `scalarStoreSelfOrigin`
  (`scalarStoreSelfOrigin_forgedOrigin_rejected`), both with `Rule.entryMismatch`: `check`
  compares the entry with the jumps of the `isShared` switch, where `x` is a parameter of
  unknown constructor;
* the layout of a reuse origin of unknown constructor: `reuseSetTag`, `reuseUnknownTag` whose
  fast arm sets the tag of `C`, is rejected (`Rule.reuseCtorUnknown`), and so is it in the
  program with `wideCaller`, which `check` accepts and which passes it a cell of the
  constructor `W` of two object fields: the fast arm would keep
  that cell, with its second field, as a `C` of one object field (`reuseSetTag_wide_rejected`);
  with `C` assumed of its parameter (`setTagCtors`) and checked at the calls, `check` accepts
  `reuseSetTag` and `narrowCaller`, which passes it a cell of `C`, and rejects `wideCaller` with
  `Rule.argCtorUnknown`: every call the walk checks must pass arguments known to hold the
  constructors assumed of the callee's parameters; with the assumption not checked at the calls
  it accepts `wideCaller` (`setTag_assumed_calls`);
* a token or a cell passed in a borrowed position: `tokenBorrowed`, the `resetjp` token passed in
  the borrowed position of `keepBorrowed` (`Rule.tokenEscapes`); `cellBorrowed` and
  `jpBorrowedCell`, which call `isShared` outside the expansion shape (`Rule.isSharedShape`;
  `check` stops at the join point of `jpBorrowedCell` with `Rule.missingEntry`).

Rules of the `isShared` switch for the 4.35 library:

* `swapHeadPairs`, recorded: the switch on `head.3 := oproj[0] x.1`, a `tobj` (the field type of
  `List.cons`), which the checker knows to be a pointer because `oproj[0] head.3` ran (the
  walk then rejects the reuse of the pair `head.3` with `Rule.reuseCtorUnknown`); with
  `releaseProjected` (accepted) and `releaseUnprojected` (rejected, `Rule.resetBorrowed`), the
  same hand-built switch on a `tobj` parameter with and without that projection before it;
* `secondSome`, recorded: the switch on `snd.3 := oproj[1] x.1` after `inc snd.3`, a borrow with
  one token of its own; with `borrowWithToken` (accepted) and `borrowWithoutToken` (rejected,
  `Rule.resetBorrowed`), the same hand-built switch on a projection with and without its `inc`.

`box(cidx)` operands and borrows of scalars:

* `bumpLeaf`, recorded: a checked `inc` of the `box(0)` of a `leaf` alternative; with
  `boxIncChecked` (accepted) and `boxIncUnchecked` (rejected, `Rule.uncheckedOnScalar`);
* `countSome`, recorded: a jump with the `box(0)` of `none` to an entry `owned 1`; with
  `boxJoinChecked` (accepted) and `boxJoinUnchecked` (rejected, `Rule.uncheckedOnScalar`: the
  entry is not known to be a pointer, so an unchecked `dec` of it is rejected);
* `addEither`, recorded: a literal passed to a borrowed join point parameter; with
  `literalBorrow` (accepted) and `ownerBorrow` (rejected, `Rule.dead`: a reference argument keeps
  its backer).
-/

namespace CertiLeanTest.Ownership

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Source.Ownership CertiLean.Tactic.Ownership

deriving instance DecidableEq for Rule

/-- `n`, recorded below. -/
def natIdentity (n : Nat) : Nat := n

/-- The length of a list, by structural recursion. -/
def listLength : List Nat → Nat
  | [] => 0
  | _ :: rest => listLength rest + 1

/-- The length of `s ++ "a"`. -/
def appendLength (s : String) : Nat := (s ++ "a").length

/-- Add one to every element of a list, by structural recursion: `List.map (· + 1)`. -/
def mapSucc : List Nat → List Nat
  | [] => []
  | x :: rest => (x + 1) :: mapSucc rest

/-- Add one to the head of a list. -/
def bumpHead : List Nat → List Nat
  | [] => []
  | x :: rest => (x + 1) :: rest

/-- Swap the components of a pair. -/
def swapPair (p : Nat × String) : String × Nat := (p.2, p.1)

/-- A structure with a scalar field between two object fields. -/
structure Labelled where
  /-- The name. -/
  name : String
  /-- A count, stored as a scalar field. -/
  count : UInt32
  /-- A note. -/
  note : String

/-- Replace the name of a `Labelled`. -/
def setName (s : Labelled) (x : String) : Labelled := { s with name := x }

/-- Reverse onto an accumulator; the `[]` branch drops the boxed `List.nil` without a `dec`. -/
def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

/-- `Option.map String.length`; the `none` branch returns a fresh `Option.none`. -/
def optMap (o : Option String) : Option Nat := o.map String.length

certilean_record natIdentity
certilean_record listLength
certilean_record appendLength
certilean_record mapSucc
certilean_record bumpHead
certilean_record swapPair
certilean_record setName
certilean_record revAcc
certilean_record optMap

/-- The local declarations of a recording, as a program without modeled externs. -/
def programOf (r : EndToEnd.Recording) : Source.Program :=
  { decls := r.localDeclarations.toList, prims := [] }

/-- The borrow flags of the other modules' functions in a recording. -/
def importsOf (r : EndToEnd.Recording) : List (Name × List Bool) :=
  r.otherModuleDeclarations.toList.map fun s => (s.name, s.params.toList.map (·.borrow))

/-- The names the recording's `exportName?` table maps to an export name. -/
def exportedOf (r : EndToEnd.Recording) : List Name :=
  r.environment.exportName?.entries.filterMap fun (name, exported) =>
    if exported.isSome then some name else none

/-- The witness `search` computes for a recording, with the constructors of parameters that
`ctors` assumes (none by default). -/
def witnessOf (r : EndToEnd.Recording) (ctors : List (Name × List (Option CtorInfo)) := []) :
    Witness :=
  search (programOf r) (importsOf r) (exportedOf r) ctors

/-- The rule `check` reports for declaration `decl` alone, with the searched witness and no
imports; `none` when it accepts. -/
def ruleOfDecl (decl : Decl .impure) : Option Rule :=
  let P : Source.Program := { decls := [decl], prims := [] }
  match checkDecl P (search P [] []) decl with
  | .ok () => none
  | .error rule => some rule

/-- The first declaration of `P` that `W` does not certify, with the rule it breaks. -/
def firstRejection (P : Source.Program) (W : Witness) : Option (Name × Rule) :=
  P.decls.findSome? fun decl =>
    match checkDecl P W decl with
    | .ok () => none
    | .error rule => some (decl.name, rule)

/-- The first rejection of a recording: the declaration and the rule, from the search walk
when it fails and from `check` otherwise. -/
def firstRejectionOf (r : EndToEnd.Recording) : Option (Name × Rule) :=
  let P := programOf r
  let W : Witness := { imports := importsOf r, exported := exportedOf r }
  match P.decls.findSome? fun decl =>
      match walkDecl P W true decl with
      | .ok _ => none
      | .error rule => some (decl.name, rule) with
  | some rejection => some rejection
  | none => firstRejection P (witnessOf r)

/-- The rule `check` reports for the declaration `name` of a recording, with the witness of
`witnessOf`, when it assumes the constructors `ctors` of the parameters of `name` (none by
default); `none` when it accepts. A missing declaration is reported as `Rule.unbound`. -/
def ruleOfRecording (r : EndToEnd.Recording) (name : Name) (ctors : List (Option CtorInfo) := []) :
    Option Rule :=
  match (programOf r).decls.find? (·.name == name) with
  | some decl =>
      match checkDecl (programOf r) (witnessOf r [(name, ctors)]) decl ctors with
      | .ok () => none
      | .error rule => some rule
  | none => some .unbound

/-- The rule the search walk reports for the declaration `name` of a recording, else the rule of
`ruleOfRecording`, both assuming the constructors `ctors` of the parameters of `name` (none by
default); `none` when both accept. -/
def rejectionOfRecording (r : EndToEnd.Recording) (name : Name)
    (ctors : List (Option CtorInfo) := []) : Option Rule :=
  match (programOf r).decls.find? (·.name == name) with
  | some decl =>
      let W : Witness := { imports := importsOf r, exported := exportedOf r }
      match walkDecl (programOf r) W true decl ctors with
      | .error rule => some rule
      | .ok _ => ruleOfRecording r name ctors
  | none => some .unbound

/-- `checkDecl` accepts `keepOpt` with the searched witness. -/
theorem keepOpt_accepted : ruleOfDecl EndToEnd.KeepOpt.declaration = none := by decide +kernel

/-- `checkDecl` accepts `natIdentity` with the searched witness. -/
theorem natIdentity_accepted :
    ruleOfRecording natIdentity.certified.record ``natIdentity = none := by
  decide +kernel

/-- `checkDecl` accepts `listLength` with the searched witness. -/
theorem listLength_accepted :
    ruleOfRecording listLength.certified.record ``listLength = none := by
  decide +kernel

/-- `checkDecl` accepts every declaration of the recording of `listLength`. -/
theorem listLength_recording_accepted :
    firstRejectionOf listLength.certified.record = none := by
  decide +kernel

/-- `checkDecl` accepts `appendLength` with the searched witness. -/
theorem appendLength_accepted :
    ruleOfRecording appendLength.certified.record ``appendLength = none := by
  decide +kernel

/-- `checkDecl` accepts `mapSucc` with the searched witness: the `isShared` switch and the reuse
switch of the `List.cons` branch. -/
theorem mapSucc_accepted :
    ruleOfRecording mapSucc.certified.record ``mapSucc = none := by
  decide +kernel

/-- `checkDecl` accepts `bumpHead` with the searched witness. -/
theorem bumpHead_accepted :
    ruleOfRecording bumpHead.certified.record ``bumpHead = none := by
  decide +kernel

/-- The search walk rejects `swapPair` with `Rule.reuseCtorUnknown`: the 4.35 output reuses
the pair `p` with no `setTag` and no `cases` on `p`, so the constructor of the reused cell is
known only from the type of `p`, which impure LCNF does not record. It is correct output;
`swapPair_accepted` checks it with the constructor of `p` assumed. -/
theorem swapPair_rejected :
    rejectionOfRecording swapPair.certified.record ``swapPair = some .reuseCtorUnknown := by
  decide +kernel

/-- The constructor `Prod.mk`: two object fields, no scalar area. -/
def prodMk : CtorInfo := { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- With the constructor `Prod.mk` of its parameter `p` assumed (`assumedState`), the search walk
and `checkDecl` accept `swapPair`: the reuse switch on `p` knows the layout of the cell. -/
theorem swapPair_accepted :
    rejectionOfRecording swapPair.certified.record ``swapPair [some prodMk] = none := by
  decide +kernel

/-- The search walk rejects `setName` with `Rule.reuseCtorUnknown`, for the reason of
`swapPair_rejected`: a structure update; `setName_accepted` checks it with the constructor of
`s` assumed. -/
theorem setName_rejected :
    rejectionOfRecording setName.certified.record ``setName = some .reuseCtorUnknown := by
  decide +kernel

/-- The constructor `Labelled.mk`: the object fields `name` and `note` and the four bytes of
`count` in the scalar area. -/
def labelledMk : CtorInfo :=
  { name := ``Labelled.mk, cidx := 0, size := 2, usize := 0, ssize := 4 }

/-- With the constructor `Labelled.mk` of its parameter `s` assumed (`assumedState`), the search
walk and `checkDecl` accept `setName`. -/
theorem setName_accepted :
    rejectionOfRecording setName.certified.record ``setName [some labelledMk, none] = none := by
  decide +kernel

/-- `checkDecl` accepts `revAcc` with the searched witness. -/
theorem revAcc_accepted : ruleOfRecording revAcc.certified.record ``revAcc = none := by decide +kernel

/-- `checkDecl` accepts `optMap` with the searched witness. -/
theorem optMap_accepted : ruleOfRecording optMap.certified.record ``optMap = none := by decide +kernel

/-- The impure type `obj`. -/
def obj : Expr := .const `obj []

/-- The impure type `tobj`. -/
def tobj : Expr := .const `tobj []

/-- Parameter `_uniq.index` of type `type`. -/
def param (index : Nat) (type : Expr) (borrow : Bool) : Param .impure where
  fvarId := uniqFVarId index
  binderName := .num `x index
  type := type
  borrow := borrow

/-- A declaration `name` with parameters `params` and body `code`. -/
def decl (name : Name) (params : List (Param .impure)) (code : Code .impure) : Decl .impure where
  name := name
  levelParams := []
  type := tobj
  params := params.toArray
  value := .code code
  inlineAttr? := none

/-- `let z := oproj[0] x` with `z = _uniq.2` and `x = _uniq.1`. -/
def projection : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `z, type := tobj, value := .oproj 0 (uniqFVarId 1) }

/-- `let r := 0`, a scalar result `_uniq.3`. -/
def zero : LetDecl .impure :=
  { fvarId := uniqFVarId 3, binderName := `r, type := tobj, value := .lit (.nat 0) }

/-- `inc z; dec x; return z`: the projection is taken before its parent is released. -/
def projectThenDec : Decl .impure :=
  decl `projectThenDec [param 1 obj false]
    (.let projection (.inc (uniqFVarId 2) 1 true false
      (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 2)))))

/-- `checkDecl` accepts `projectThenDec` with the searched witness. -/
theorem projectThenDec_accepted : ruleOfDecl projectThenDec = none := by decide +kernel

/-- `natIdentity` without its `inc`: `return n` of a borrowed `n`. -/
def droppedInc : Decl .impure :=
  decl `droppedInc [param 1 tobj true] (.return (uniqFVarId 1))

/-- `checkDecl` rejects `droppedInc` with `Rule.borrowedConsumed`. -/
theorem droppedInc_rejected : ruleOfDecl droppedInc = some .borrowedConsumed := by decide +kernel

/-- `dec x; inc z; return z` with `z = oproj[0] x`: the parent is released before the last use
of its derived borrow. -/
def decBeforeDerivedUse : Decl .impure :=
  decl `decBeforeDerivedUse [param 1 obj false]
    (.let projection (.dec (uniqFVarId 1) 1 false false none
      (.inc (uniqFVarId 2) 1 true false (.return (uniqFVarId 2)))))

/-- `checkDecl` rejects `decBeforeDerivedUse` with `Rule.dead`. -/
theorem decBeforeDerivedUse_rejected :
    ruleOfDecl decBeforeDerivedUse = some .dead := by
  decide +kernel

/-- `let t := reset[2] x; dec t; return 0` on a borrowed `x`. -/
def resetBorrowed : Decl .impure :=
  decl `resetBorrowed [param 1 obj true]
    (.let
      { fvarId := uniqFVarId 4, binderName := `t, type := tobj, value := .reset 2 (uniqFVarId 1) }
      (.dec (uniqFVarId 4) 1 true false none (.let zero (.return (uniqFVarId 3)))))

/-- `checkDecl` rejects `resetBorrowed` with `Rule.resetBorrowed`. -/
theorem resetBorrowed_rejected : ruleOfDecl resetBorrowed = some .resetBorrowed := by decide +kernel

/-- `del x; return 0` on a borrowed `x`. -/
def delBorrowed : Decl .impure :=
  decl `delBorrowed [param 1 obj true] (.del (uniqFVarId 1) (.let zero (.return (uniqFVarId 3))))

/-- `checkDecl` rejects `delBorrowed` with `Rule.delNonToken`. -/
theorem delBorrowed_rejected : ruleOfDecl delBorrowed = some .delNonToken := by decide +kernel

/-- `del x; return 0` on an owned `x`: an owned object is not a token either. -/
def delOwned : Decl .impure :=
  decl `delOwned [param 1 obj false] (.del (uniqFVarId 1) (.let zero (.return (uniqFVarId 3))))

/-- `checkDecl` rejects `delOwned` with `Rule.delNonToken`. -/
theorem delOwned_rejected : ruleOfDecl delOwned = some .delNonToken := by decide +kernel

/-- `oset x[0] := y; return x` on owned `x` and `y`, outside the fast arm of a reuse switch. -/
def osetShared : Decl .impure :=
  decl `osetShared [param 1 obj false, param 5 obj false]
    (.oset (uniqFVarId 1) 0 (.fvar (uniqFVarId 5)) (.return (uniqFVarId 1)))

/-- `checkDecl` rejects `osetShared` with `Rule.osetShared`. -/
theorem osetShared_rejected : ruleOfDecl osetShared = some .osetShared := by decide +kernel

/-- The rule `check` reports for the declaration `decl` of the program `decls`, with the
searched witness and no imports; `none` when it accepts. -/
def ruleOfIn (decls : List (Decl .impure)) (decl : Decl .impure) : Option Rule :=
  let P : Source.Program := { decls := decls, prims := [] }
  match checkDecl P (search P [] []) decl with
  | .ok () => none
  | .error rule => some rule

/-- A constructor `name` with index `cidx` and `size` object fields. -/
def ctorInfo (name : Name) (cidx size : Nat) : CtorInfo :=
  { name := name, cidx := cidx, size := size, usize := 0, ssize := 0 }

/-- `g (y : @& obj) := inc y; let z := ctor C[y]; return z`: keeps its borrowed argument in a
new object. -/
def keepBorrowed : Decl .impure :=
  decl `g [param 1 obj true]
    (.inc (uniqFVarId 1) 1 true false
      (.let { fvarId := uniqFVarId 2, binderName := `z, type := obj,
              value := .ctor (ctorInfo `C 0 1) #[.fvar (uniqFVarId 1)] }
        (.return (uniqFVarId 2))))

/-- The rule the search walk reports for the declaration `decl` of the program `decls`, else the
rule `check` reports with the searched witness; `none` when both accept. -/
def rejectionIn (decls : List (Decl .impure)) (decl : Decl .impure) : Option Rule :=
  let P : Source.Program := { decls := decls, prims := [] }
  match walkDecl P (search P [] []) true decl with
  | .error rule => some rule
  | .ok _ =>
      match checkDecl P (search P [] []) decl with
      | .ok () => none
      | .error rule => some rule

/-- The type `u8` of an `isShared` result, written `UInt8`: not a reference type. -/
def u8 : Expr := .const `UInt8 []

/-- The `false` alternative of a `cases` on a `UInt8`. -/
def falseAlt (code : Code .impure) : Alt .impure := .ctorAlt (ctorInfo `Bool.false 0 0) code

/-- The `true` alternative of a `cases` on a `UInt8`. -/
def trueAlt (code : Code .impure) : Alt .impure := .ctorAlt (ctorInfo `Bool.true 1 0) code

/-- `cases c` on the `UInt8` `c` with alternatives `false` and `true`. -/
def boolCases (c : FVarId) (onFalse onTrue : Code .impure) : Code .impure :=
  .cases (.mk ``Bool u8 c #[falseAlt onFalse, trueAlt onTrue])

/-- `let c := isShared x` with `c = _uniq.13` and `x = _uniq.1`. -/
def isSharedCheck : LetDecl .impure :=
  { fvarId := uniqFVarId 13, binderName := `c, type := u8, value := .isShared (uniqFVarId 1) }

/-- `let z := oproj[0] x; jp j (t : tobj) (f : u8) := body; let c := isShared x; cases c |
false => onFalse | true => onTrue` on an owned parameter `x` and the parameters `extra`, with
`x = _uniq.1`, `z = _uniq.2`, `j = _uniq.10`, `t = _uniq.11`, `f = _uniq.12` and
`c = _uniq.13`. -/
def resetWith (name : Name) (extra : List (Param .impure)) (body onFalse onTrue : Code .impure) :
    Decl .impure :=
  decl name (param 1 obj false :: extra)
    (.let projection
      (.jp (.mk (uniqFVarId 10) `j #[param 11 tobj false, param 12 u8 false] tobj body)
        (.let isSharedCheck (boolCases (uniqFVarId 13) onFalse onTrue))))

/-- `resetWith` with the arms of the `isShared` switch of `ExpandResetReuse` for a constructor
of one object field: `false => jmp j x c` and `true => inc z; dec x; jmp j ◾ c`. -/
def resetShape (name : Name) (extra : List (Param .impure)) (body : Code .impure) :
    Decl .impure :=
  resetWith name extra body
    (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])
    (.inc (uniqFVarId 2) 1 true false
      (.dec (uniqFVarId 1) 1 true false none
        (.jmp (uniqFVarId 10) #[.erased, .fvar (uniqFVarId 13)])))

/-- `jp r (a : tobj) := return a; cases f | false => fast | true => slow` with `r = _uniq.20`,
`a = _uniq.21` and `f = _uniq.12`. -/
def reuseWith (fast slow : Code .impure) : Code .impure :=
  .jp (.mk (uniqFVarId 20) `r #[param 21 tobj false] tobj (.return (uniqFVarId 21)))
    (boolCases (uniqFVarId 12) fast slow)

/-- `let a := ctor C[args]; jmp r a` with `a = _uniq.22` and `r = _uniq.20`: the slow arm of the
reuse switch for the constructor `C` of one object field. -/
def reuseAlloc (args : Array (Arg .impure)) : Code .impure :=
  .let { fvarId := uniqFVarId 22, binderName := `a, type := obj,
         value := .ctor (ctorInfo `C 0 1) args }
    (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 22)])

/-- The reuse switch that keeps the field: `false => jmp r t` and `true => let a := ctor C[z];
jmp r a`. -/
def reuseKeep : Code .impure :=
  reuseWith (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)]) (reuseAlloc #[.fvar (uniqFVarId 2)])

/-- `d` with its body `b` replaced by `f b`. -/
def mapBody (f : Code .impure → Code .impure) (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code code => { d with value := .code (f code) }
  | .extern _ => d

/-- `cases x | info => code` on `x = _uniq.1`: in `code` the checker knows the constructor of
`x`. -/
def underCases (info : CtorInfo) (code : Code .impure) : Code .impure :=
  .cases (.mk `T tobj (uniqFVarId 1) #[.ctorAlt info code])

/-- `resetShape` with the `resetjp` body `reuseKeep`, under `cases x | C`: the expansion of
`ExpandResetReuse` for a `reset` in the `C` alternative of `cases x`, where `C` is the
constructor of index 0 with one object field. -/
def reuseSelf : Decl .impure :=
  mapBody (underCases (ctorInfo `C 0 1)) (resetShape `reuseSelf [] reuseKeep)

/-- `checkDecl` accepts `reuseSelf` with the searched witness. -/
theorem reuseSelf_accepted : ruleOfDecl reuseSelf = none := by decide +kernel

/-- `resetShape` with the `resetjp` body `reuseKeep`, on an `x` of unknown constructor. When `x`
is a cell of count 1 with tag 1 and one object field, the fast arm returns that cell, of tag 1,
and the slow arm a `C` of tag 0. -/
def reuseUnknownTag : Decl .impure := resetShape `reuseUnknownTag [] reuseKeep

/-- The search walk rejects `reuseUnknownTag` with `Rule.reuseCtorUnknown`: the fast arm sets no tag
and the constructor of `x` is not known. -/
theorem reuseUnknownTag_rejected :
    rejectionIn [reuseUnknownTag] reuseUnknownTag = some .reuseCtorUnknown := by
  decide +kernel

/-- `reuseSelf` under `cases x | C'`, where `C'` is the constructor of index 1 with one object
field: the fast arm keeps tag 1 and the slow arm allocates a `C`, of tag 0. -/
def reuseOtherTag : Decl .impure :=
  mapBody (underCases (ctorInfo `C' 1 1)) (resetShape `reuseOtherTag [] reuseKeep)

/-- The search walk rejects `reuseOtherTag` with `Rule.reuseLayout`. -/
theorem reuseOtherTag_rejected :
    rejectionIn [reuseOtherTag] reuseOtherTag = some .reuseLayout := by
  decide +kernel

/-- `reuseUnknownTag` whose fast arm is `setTag t 0; jmp r t`: the reused cell gets the tag of
`C`, and the object field it keeps is the projection `z` of `x[0]` that the slow arm stores. -/
def reuseSetTag : Decl .impure :=
  resetShape `reuseSetTag []
    (reuseWith (.setTag (uniqFVarId 11) 0 (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)]))
      (reuseAlloc #[.fvar (uniqFVarId 2)]))

/-- The search walk rejects `reuseSetTag` with `Rule.reuseCtorUnknown`: the constructor of `x` is
not known, so neither is its layout, also when the fast arm sets the tag. -/
theorem reuseSetTag_rejected :
    rejectionIn [reuseSetTag] reuseSetTag = some .reuseCtorUnknown := by
  decide +kernel

/-- The constructor `W` of index 0 with two object fields. -/
def ctorW : CtorInfo := ctorInfo `W 0 2

/-- `wideCaller (p q : obj) := let w := ctor W[p, q]; let r := reuseSetTag w; return r`, with
`p = _uniq.30`, `q = _uniq.31`, `w = _uniq.32` and `r = _uniq.33`: it passes `reuseSetTag` a
cell with two object fields, which the `isShared` switch of `reuseSetTag`, accounting for one
field, does not see. -/
def wideCaller : Decl .impure :=
  decl `wideCaller [param 30 obj false, param 31 obj false]
    (.let { fvarId := uniqFVarId 32, binderName := `w, type := obj,
            value := .ctor ctorW #[.fvar (uniqFVarId 30), .fvar (uniqFVarId 31)] }
      (.let { fvarId := uniqFVarId 33, binderName := `r, type := tobj,
              value := .fap `reuseSetTag #[.fvar (uniqFVarId 32)] }
        (.return (uniqFVarId 33))))

/-- In the program of `reuseSetTag` and `wideCaller`, the walk accepts `wideCaller`, and rejects
`reuseSetTag` with `Rule.reuseCtorUnknown`: an origin whose number of object fields (2, of `W`)
is not that of the reuse constructor (1, of `C`) does not pass the reuse switch, whose fast
arm would keep the second field of the cell under the tag of `C`. -/
theorem reuseSetTag_wide_rejected :
    rejectionIn [reuseSetTag, wideCaller] wideCaller = none ∧
      rejectionIn [reuseSetTag, wideCaller] reuseSetTag = some .reuseCtorUnknown := by
  decide +kernel

/-- The constructor `D` of index 0 with one object field and one byte of scalar fields. -/
def ctorD : CtorInfo := { name := `D, cidx := 0, size := 1, usize := 0, ssize := 1 }

/-- `reuseSelf` under `cases x | D`: the slow arm allocates a `C`, which has no scalar field. -/
def reuseOtherLayout : Decl .impure :=
  mapBody (underCases ctorD) (resetShape `reuseOtherLayout [] reuseKeep)

/-- The search walk rejects `reuseOtherLayout` with `Rule.reuseLayout`. -/
theorem reuseOtherLayout_rejected :
    rejectionIn [reuseOtherLayout] reuseOtherLayout = some .reuseLayout := by
  decide +kernel

/-- `jp r (a : tobj) := let v := sproj[1, 0] a : UInt8; dec a; return v; cases f | false =>
jmp r t | true => let a := ctor D[z]; sset a[1, 0] : UInt8 := y; jmp r a`: the reuse switch for
`D`, whose slow arm stores `y` in the scalar field, and whose continuation reads that field.
Here `v = _uniq.23`. -/
def reuseScalar (y : FVarId) : Code .impure :=
  .jp (.mk (uniqFVarId 20) `r #[param 21 tobj false] u8
      (.let { fvarId := uniqFVarId 23, binderName := `v, type := u8,
              value := .sproj 1 0 (uniqFVarId 21) }
        (.dec (uniqFVarId 21) 1 true false none (.return (uniqFVarId 23)))))
    (boolCases (uniqFVarId 12) (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)])
      (.let { fvarId := uniqFVarId 22, binderName := `a, type := obj,
              value := .ctor ctorD #[.fvar (uniqFVarId 2)] }
        (.sset (uniqFVarId 22) 1 0 y u8 (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 22)]))))

/-- `resetShape` under `cases x | D`, on a scalar parameter `y = _uniq.7`, with the `resetjp`
body `reuseScalar y`. When `x` is a `D` of count 1 whose scalar field is 0 and `y` is 1, the fast
arm keeps 0 in the reused cell and returns 0; the slow arm stores 1 and returns 1. -/
def scalarStoreOther : Decl .impure :=
  mapBody (underCases ctorD)
    (resetShape `scalarStoreOther [param 7 u8 false] (reuseScalar (uniqFVarId 7)))

/-- The search walk rejects `scalarStoreOther` with `Rule.scalarStore`: `y` is not the projection of
the scalar field of `x`. -/
theorem scalarStoreOther_rejected :
    rejectionIn [scalarStoreOther] scalarStoreOther = some .scalarStore := by
  decide +kernel

/-- `let w := sproj[1, 0] x : UInt8`, with `w = _uniq.8`: the scalar field of a `D`. -/
def scalarField : LetDecl .impure :=
  { fvarId := uniqFVarId 8, binderName := `w, type := u8, value := .sproj 1 0 (uniqFVarId 1) }

/-- `scalarStoreOther` with `y` replaced by `w := sproj[1, 0] x`, bound before the `resetjp`:
the slow arm stores the scalar field of `x`, a self store of `ExpandResetReuse`. -/
def scalarStoreSelf : Decl .impure :=
  mapBody (fun code => underCases ctorD (.let scalarField code))
    (resetShape `scalarStoreSelf [] (reuseScalar (uniqFVarId 8)))

/-- `checkDecl` accepts `scalarStoreSelf` with the searched witness. -/
theorem scalarStoreSelf_accepted : ruleOfDecl scalarStoreSelf = none := by decide +kernel

/-- The rule `check` reports for the declaration `decl` alone with the witness `W`; `none` when
it accepts. -/
def ruleWith (W : Witness) (decl : Decl .impure) : Option Rule :=
  match checkDecl { decls := [decl], prims := [] } W decl with
  | .ok () => none
  | .error rule => some rule

/-- The witness `search` computes for the declaration `source` alone, with its join point entries
filed under the name `target`. -/
def witnessFrom (source : Decl .impure) (target : Name) : Witness :=
  let W := search { decls := [source], prims := [] } [] []
  { W with joins := W.joins.map fun (_, entries) => (target, entries) }

/-- A witness cannot supply the constructor of a reuse origin: the witness of `reuseSelf`, whose
join point entries record that `x` is a `C` (the body of
`reuseSelf` is that of `reuseUnknownTag` under `cases x | C`, with the same variables), makes
`check` reject `reuseUnknownTag` with `Rule.entryMismatch`. Checked against these entries, the
reuse switch passes, but `check` compares each entry with the jumps of the `isShared` switch,
where `x` is a parameter of unknown constructor. -/
theorem reuseUnknownTag_forgedOrigin_rejected :
    ruleWith (witnessFrom reuseSelf `reuseUnknownTag) reuseUnknownTag = some .entryMismatch := by
  decide +kernel

/-- `scalarStoreSelf` without the `cases x | D`: the slow arm stores the projection of the scalar
field of `x`, but the constructor of `x` is not known. -/
def scalarStoreSelfOrigin : Decl .impure :=
  mapBody (.let scalarField) (resetShape `scalarStoreSelfOrigin [] (reuseScalar (uniqFVarId 8)))

/-- The search walk rejects `scalarStoreSelfOrigin` with `Rule.reuseCtorUnknown`: the fast
arm sets no tag, and the allocation `D` has a scalar field. -/
theorem scalarStoreSelfOrigin_rejected :
    rejectionIn [scalarStoreSelfOrigin] scalarStoreSelfOrigin = some .reuseCtorUnknown := by
  decide +kernel

/-- With the witness of `scalarStoreSelf`, whose entries record that `x` is a `D`, `check` rejects
`scalarStoreSelfOrigin` with `Rule.entryMismatch`, for the reason of
`reuseUnknownTag_forgedOrigin_rejected`. -/
theorem scalarStoreSelfOrigin_forgedOrigin_rejected :
    ruleWith (witnessFrom scalarStoreSelf `scalarStoreSelfOrigin) scalarStoreSelfOrigin =
      some .entryMismatch := by
  decide +kernel

/-- `let c := isShared x; return c` on a borrowed `x`: the result observes the count. -/
def isSharedObserved : Decl .impure :=
  { decl `isSharedObserved [param 1 obj true] (.let isSharedCheck (.return (uniqFVarId 13))) with
    type := u8 }

/-- `checkDecl` rejects `isSharedObserved` with `Rule.isSharedShape`: an `isShared` outside the
`isShared` switch of `ExpandResetReuse`. The counted run answers 0 at
count 1 where a logical run answers 1. -/
theorem isSharedObserved_rejected :
    ruleOfDecl isSharedObserved = some .isSharedShape := by
  decide +kernel

/-- `resetShape` whose `resetjp` body is `return f`: the flag is returned. -/
def flagReturned : Decl .impure := resetShape `flagReturned [] (.return (uniqFVarId 12))

/-- The search walk rejects `flagReturned` with `Rule.isSharedShape`. -/
theorem flagReturned_rejected :
    rejectionIn [flagReturned] flagReturned = some .isSharedShape := by
  decide +kernel

/-- `resetShape` whose `resetjp` body is `let a := ctor C[f]; return a`: the flag is stored in
a constructor field. -/
def flagStored : Decl .impure :=
  resetShape `flagStored []
    (.let { fvarId := uniqFVarId 22, binderName := `a, type := obj,
            value := .ctor (ctorInfo `C 0 1) #[.fvar (uniqFVarId 12)] }
      (.return (uniqFVarId 22)))

/-- The search walk rejects `flagStored` with `Rule.isSharedShape`. -/
theorem flagStored_rejected :
    rejectionIn [flagStored] flagStored = some .isSharedShape := by
  decide +kernel

/-- `resetShape` whose `resetjp` body is `let y := g f; return y`, with `g = keepBorrowed`: the
flag is passed to a call. -/
def flagPassed : Decl .impure :=
  resetShape `flagPassed []
    (.let { fvarId := uniqFVarId 40, binderName := `y, type := obj,
            value := .fap `g #[.fvar (uniqFVarId 12)] }
      (.return (uniqFVarId 40)))

/-- The search walk rejects `flagPassed` with `Rule.isSharedShape`. -/
theorem flagPassed_rejected :
    rejectionIn [keepBorrowed, flagPassed] flagPassed = some .isSharedShape := by
  decide +kernel

/-- `resetShape` whose `resetjp` body is `jp k (b : u8) := return b; jmp k f`: the flag is a jump
argument that is not the flag of a `resetjp`. -/
def flagJumped : Decl .impure :=
  resetShape `flagJumped []
    (.jp (.mk (uniqFVarId 30) `k #[param 31 u8 false] u8 (.return (uniqFVarId 31)))
      (.jmp (uniqFVarId 30) #[.fvar (uniqFVarId 12)]))

/-- The search walk rejects `flagJumped` with `Rule.isSharedShape`. -/
theorem flagJumped_rejected :
    rejectionIn [flagJumped] flagJumped = some .isSharedShape := by
  decide +kernel

/-- `reuseSelf` whose `isShared` switch has the slow arm `inc z; dec x; jmp j x c`: it passes the
released `x` where the expansion passes `◾`. -/
def resetArmsOther : Decl .impure :=
  resetWith `resetArmsOther []
    reuseKeep
    (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])
    (.inc (uniqFVarId 2) 1 true false
      (.dec (uniqFVarId 1) 1 true false none
        (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])))

/-- The search walk rejects `resetArmsOther` with `Rule.isSharedShape`. -/
theorem resetArmsOther_rejected :
    rejectionIn [resetArmsOther] resetArmsOther = some .isSharedShape := by
  decide +kernel

/-- `reuseSelf` whose reuse switch has the slow arm `jmp r t`: it allocates nothing. -/
def reuseArmsOther : Decl .impure :=
  resetShape `reuseArmsOther []
    (reuseWith (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)])
      (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)]))

/-- The search walk rejects `reuseArmsOther` with `Rule.isSharedShape`. -/
theorem reuseArmsOther_rejected :
    rejectionIn [reuseArmsOther] reuseArmsOther = some .isSharedShape := by
  decide +kernel

/-- `W` with the entry of the join point `_uniq.10` changed to make its parameter `_uniq.11` an
owned object. -/
def forgeToken (W : Witness) : Witness :=
  { W with joins := W.joins.map fun (name, entries) =>
      (name, entries.map fun (j, entry) =>
        (j, if j == uniqFVarId 10 then
              State.set entry (uniqFVarId 11) { kind := .owned 1, definite := true }
            else entry)) }

/-- `checkDecl` rejects `reuseSelf` with `Rule.entryKind` when the witness claims that the token
parameter of its `resetjp` is an owned object. -/
theorem forgedToken_rejected :
    (match checkDecl { decls := [reuseSelf], prims := [] }
        (forgeToken (search { decls := [reuseSelf], prims := [] } [] [])) reuseSelf with
      | .ok () => none
      | .error rule => some rule) = some Rule.entryKind := by
  decide +kernel

/-- `let p := oproj[0] x; jp k (y : obj) := dec y; let r := 0; return r; let c := isShared x;
cases c | false => oset x[0] := w; let q := oproj[0] x; dec q; jmp k x | true => dec w; jmp k x`
on owned `x` and `w`: the owned projection `p` of `x[0]` survives the `oset`, `dec q` can free
`w`, and a checker that refilled `x[0]` with `p` at `jmp k x` would let `dec y` release the freed
`w`. -/
def staleProjection : Decl .impure :=
  decl `staleProjection [param 1 obj false, param 5 obj false]
    (.let projection
      (.jp (.mk (uniqFVarId 30) `k #[param 31 obj false] tobj
          (.dec (uniqFVarId 31) 1 true false none (.let zero (.return (uniqFVarId 3)))))
        (.let isSharedCheck
          (boolCases (uniqFVarId 13)
            (.oset (uniqFVarId 1) 0 (.fvar (uniqFVarId 5))
              (.let { fvarId := uniqFVarId 6, binderName := `q, type := tobj,
                      value := .oproj 0 (uniqFVarId 1) }
                (.dec (uniqFVarId 6) 1 true false none
                  (.jmp (uniqFVarId 30) #[.fvar (uniqFVarId 1)]))))
            (.dec (uniqFVarId 5) 1 true false none
              (.jmp (uniqFVarId 30) #[.fvar (uniqFVarId 1)]))))))

/-- The search walk rejects `staleProjection` with `Rule.isSharedShape`. -/
theorem staleProjection_rejected :
    rejectionIn [staleProjection] staleProjection = some .isSharedShape := by
  decide +kernel

/-- `staleProjection` in the expansion shape: `resetShape` with the owned `w = _uniq.5` and the
reuse switch `false => oset t[0] := w; let q := oproj[0] t; dec q; jmp r t | true => let a :=
ctor C[z]; jmp r a`. -/
def staleProjectionReuse : Decl .impure :=
  resetShape `staleProjectionReuse [param 5 obj false]
    (reuseWith
      (.oset (uniqFVarId 11) 0 (.fvar (uniqFVarId 5))
        (.let { fvarId := uniqFVarId 6, binderName := `q, type := tobj,
                value := .oproj 0 (uniqFVarId 11) }
          (.dec (uniqFVarId 6) 1 true false none (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)]))))
      (reuseAlloc #[.fvar (uniqFVarId 2)]))

/-- The search walk rejects `staleProjectionReuse` with `Rule.isSharedShape`: the fast arm of a
reuse switch only stores and jumps. -/
theorem staleProjectionReuse_rejected :
    rejectionIn [staleProjectionReuse] staleProjectionReuse = some .isSharedShape := by
  decide +kernel

/-- `resetShape` whose `resetjp` body is `let y := g t; del t; return y`, with `g = keepBorrowed`:
the token `t` is passed in a borrowed position that keeps it, so `del t` would free an object of
count 2. -/
def tokenBorrowed : Decl .impure :=
  resetShape `tokenBorrowed []
    (.let { fvarId := uniqFVarId 40, binderName := `y, type := obj,
            value := .fap `g #[.fvar (uniqFVarId 11)] }
      (.del (uniqFVarId 11) (.return (uniqFVarId 40))))

/-- The search walk rejects `tokenBorrowed` with `Rule.tokenEscapes`. -/
theorem tokenBorrowed_rejected :
    rejectionIn [keepBorrowed, tokenBorrowed] tokenBorrowed = some .tokenEscapes := by
  decide +kernel

/-- `let c := isShared x; cases c | false => let z := g x; del x; return z | true => let z :=
g x; dec x; return z` on an owned `x`, which passes `x` after `isShared x` to the borrowed
parameter of `g = keepBorrowed`. -/
def cellBorrowed : Decl .impure :=
  let call : LetDecl .impure :=
    { fvarId := uniqFVarId 4, binderName := `z, type := obj,
      value := .fap `g #[.fvar (uniqFVarId 1)] }
  decl `f [param 1 obj false]
    (.let isSharedCheck
      (boolCases (uniqFVarId 13)
        (.let call (.del (uniqFVarId 1) (.return (uniqFVarId 4))))
        (.let call (.dec (uniqFVarId 1) 1 true false none (.return (uniqFVarId 4))))))

/-- `checkDecl` rejects `cellBorrowed` with `Rule.isSharedShape`: its `isShared` is not in the
expansion shape. -/
theorem cellBorrowed_rejected :
    ruleOfIn [keepBorrowed, cellBorrowed] cellBorrowed = some .isSharedShape := by
  decide +kernel

/-- `jp j (p : @& obj) := let c := isShared x; cases c | false => let z := g p; del x; return z
| true => let z := g p; dec x; return z; jmp j x` on an owned `x`: the join point variant of
`cellBorrowed`. -/
def jpBorrowedCell : Decl .impure :=
  let call : LetDecl .impure :=
    { fvarId := uniqFVarId 4, binderName := `z, type := obj,
      value := .fap `g #[.fvar (uniqFVarId 2)] }
  let body : Code .impure :=
    .let isSharedCheck
      (boolCases (uniqFVarId 13)
        (.let call (.del (uniqFVarId 1) (.return (uniqFVarId 4))))
        (.let call (.dec (uniqFVarId 1) 1 true false none (.return (uniqFVarId 4)))))
  decl `f [param 1 obj false]
    (.jp (.mk (uniqFVarId 5) `j #[param 2 obj true] obj body)
      (.jmp (uniqFVarId 5) #[.fvar (uniqFVarId 1)]))

/-- The search walk over `jpBorrowedCell` fails with `Rule.isSharedShape`: its `isShared` is not
in the expansion shape. -/
theorem jpBorrowedCell_search :
    (match walkDecl { decls := [keepBorrowed, jpBorrowedCell], prims := [] }
        (search { decls := [keepBorrowed, jpBorrowedCell], prims := [] } [] []) true
        jpBorrowedCell with
      | .ok _ => none
      | .error rule => some rule) = some Rule.isSharedShape := by
  decide +kernel

/-- `checkDecl` rejects `jpBorrowedCell`: the search found no entry for `j`, so the check stops at
the join point with `Rule.missingEntry`. -/
theorem jpBorrowedCell_rejected :
    ruleOfIn [keepBorrowed, jpBorrowedCell] jpBorrowedCell = some .missingEntry := by
  decide +kernel

/-! ### Rules of the `isShared` switch for the 4.35 library -/

/-- Swap the components of every pair of a list: the 4.35 output tests `isShared` on the head
`head.3 : tobj` (a polymorphic field of `List.cons`) after projecting it. -/
def swapHeadPairs : List (String × Nat) → List (Nat × String)
  | [] => []
  | (a, b) :: t => (b, a) :: swapHeadPairs t

/-- The second component plus one when the first is `none`: the 4.35 output tests `isShared` on
the borrow `snd.3 := oproj[1] x.1` right after `inc snd.3; dec[ref] x.1`, with no jump in
between, so `snd.3` is a borrow that holds one token of its own. -/
def secondSome : Option Nat × Option Nat → Option Nat
  | (none, some a) => some (a + 1)
  | (x, _) => x

certilean_record swapHeadPairs
certilean_record secondSome

/-- The search walk rejects `swapHeadPairs` with `Rule.reuseCtorUnknown`, at the reuse of
the pair `head.3`, a structure (see `swapPair_rejected`; correct output).
That reuse switch is in the body of the `resetjp` of `head.3`, which the walk checks only after
it accepts the `isShared` switch on `head.3`: there `oproj[0] head.3` makes the `tobj` `head.3`
a pointer. -/
theorem swapHeadPairs_rejected :
    rejectionOfRecording swapHeadPairs.certified.record ``swapHeadPairs = some .reuseCtorUnknown := by
  decide +kernel

/-- `checkDecl` accepts `secondSome` with the searched witness: the `isShared` switch spends the
token of the borrow `snd.3`. -/
theorem secondSome_accepted :
    ruleOfRecording secondSome.certified.record ``secondSome = none := by
  decide +kernel

/-- `jp j (t : tobj) (f : u8) := del t; return 0; let c := isShared x; cases c | false =>
let u := oproj[0] x; dec u; jmp j x c | true => dec x; jmp j ◾ c` on an owned `x : tobj`, the
`isShared` switch of a cell of one field whose fast arm releases it, preceded by
`let z := oproj[0] x` when `projected`. Here `u = _uniq.14`. -/
def releaseSwitch (name : Name) (projected : Bool) : Decl .impure :=
  let switch : Code .impure :=
    .jp (.mk (uniqFVarId 10) `j #[param 11 tobj false, param 12 u8 false] tobj
        (.del (uniqFVarId 11) (.let zero (.return (uniqFVarId 3)))))
      (.let isSharedCheck (boolCases (uniqFVarId 13)
        (.let { fvarId := uniqFVarId 14, binderName := `u, type := tobj,
                value := .oproj 0 (uniqFVarId 1) }
          (.dec (uniqFVarId 14) 1 true false none
            (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])))
        (.dec (uniqFVarId 1) 1 true false none
          (.jmp (uniqFVarId 10) #[.erased, .fvar (uniqFVarId 13)]))))
  decl name [param 1 tobj false] (if projected then .let projection switch else switch)

/-- `releaseSwitch` after a projection of `x`. -/
def releaseProjected : Decl .impure := releaseSwitch `releaseProjected true

/-- `releaseSwitch` with no projection of `x` before the switch. -/
def releaseUnprojected : Decl .impure := releaseSwitch `releaseUnprojected false

/-- `checkDecl` accepts `releaseProjected`: after `oproj[0] x` the `tobj` `x` is a pointer. -/
theorem releaseProjected_accepted :
    rejectionIn [releaseProjected] releaseProjected = none := by
  decide +kernel

/-- `checkDecl` rejects `releaseUnprojected` with `Rule.resetBorrowed`: the `tobj` `x` may be a
boxed scalar, which `isShared` must not read. -/
theorem releaseUnprojected_rejected :
    rejectionIn [releaseUnprojected] releaseUnprojected = some .resetBorrowed := by
  decide +kernel

/-- `let z := oproj[0] x; [inc z; dec x;] let w := oproj[0] z; jp j (t : tobj) (f : u8) :=
del t; return w; let c := isShared z; cases c | false => jmp j z c | true => inc w; dec z;
jmp j ◾ c` on an owned `x : obj`, with `w = _uniq.4` and `c = _uniq.15`: the `isShared` switch
on the borrow `z`, which holds a token of its own when `token`. -/
def borrowSwitch (name : Name) (token : Bool) : Decl .impure :=
  let inner : LetDecl .impure :=
    { fvarId := uniqFVarId 4, binderName := `w, type := tobj, value := .oproj 0 (uniqFVarId 2) }
  let check : LetDecl .impure :=
    { fvarId := uniqFVarId 15, binderName := `c, type := u8, value := .isShared (uniqFVarId 2) }
  let switch : Code .impure :=
    .let inner
      (.jp (.mk (uniqFVarId 10) `j #[param 11 tobj false, param 12 u8 false] tobj
          (.del (uniqFVarId 11) (.return (uniqFVarId 4))))
        (.let check (boolCases (uniqFVarId 15)
          (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 2), .fvar (uniqFVarId 15)])
          (.inc (uniqFVarId 4) 1 true false
            (.dec (uniqFVarId 2) 1 true false none
              (.jmp (uniqFVarId 10) #[.erased, .fvar (uniqFVarId 15)]))))))
  decl name [param 1 obj false]
    (.let projection (if token then
      .inc (uniqFVarId 2) 1 true false (.dec (uniqFVarId 1) 1 true false none switch)
    else switch))

/-- `borrowSwitch` where `z` holds a token of its own and `x` is released. -/
def borrowWithToken : Decl .impure := borrowSwitch `borrowWithToken true

/-- `borrowSwitch` where `z` holds no token and `x` still owns the cell of `z` through its
field. -/
def borrowWithoutToken : Decl .impure := borrowSwitch `borrowWithoutToken false

/-- `checkDecl` accepts `borrowWithToken`: the switch spends the token of the borrow `z`. -/
theorem borrowWithToken_accepted :
    rejectionIn [borrowWithToken] borrowWithToken = none := by
  decide +kernel

/-- `checkDecl` rejects `borrowWithoutToken` with `Rule.resetBorrowed`: the cell of `z` has the
count 1 of the field of `x`, so the fast arm would reuse a cell that `x` still refers to. -/
theorem borrowWithoutToken_rejected :
    rejectionIn [borrowWithoutToken] borrowWithoutToken = some .resetBorrowed := by
  decide +kernel

/-! ### `box(cidx)` operands of `inc`, `dec` and jumps, and borrows of scalars -/

/-- A binary tree with a fieldless `leaf`, the shape of `Std.DTreeMap.Internal.Impl`. -/
inductive Tree where
  /-- The empty tree, `box(0)` at run time. -/
  | leaf
  /-- A node with two subtrees and a value. -/
  | node (l : Tree) (v : Nat) (r : Tree)

/-- Bump the value of a node whose left subtree is a leaf: in the 4.35 output, the `leaf`
alternative of `cases l.2` runs `inc l.2` (checked) on the `box(0)` `l.2` before the `resetjp`
that keeps it, as `Std.DTreeMap.Internal.Impl.glue` does. -/
def bumpLeaf : Tree → Tree
  | .node l v r =>
    match l with
    | .leaf => .node l (v + 1) r
    | .node .. => r
  | .leaf => .leaf

/-- A sum of products of `n` and `m`, paired with `o`, where `n` depends on `o`: the 4.35 output
jumps to the continuation from both alternatives of `cases o`, with `o` the `box(0)` of `none`
in one and an owned pointer in the other. -/
def countSome (o : Option Nat) (m : Nat) : Nat × Option Nat × Nat :=
  let n := match o with
    | none => m
    | some a => a + m
  (n * n + m * n + 7, o, n * m * 3 + n)

/-- `k + n + k` with `k` either literal: the 4.35 output passes a literal of type `tagged` to the
borrowed parameter of the join point, as `Std.DTreeMap.Internal.Impl.maxView` does. -/
def addEither (b : Bool) (n : Nat) : Nat :=
  let k := if b then 1 else 2
  k + n + k

certilean_record bumpLeaf
certilean_record countSome
certilean_record addEither

/-- `checkDecl` accepts `bumpLeaf` with the searched witness: a checked `inc` of `box(0)` does
nothing. -/
theorem bumpLeaf_accepted : ruleOfRecording bumpLeaf.certified.record ``bumpLeaf = none := by
  decide +kernel

/-- `checkDecl` accepts `countSome` with the searched witness: at the jump from `none`, the
`box(0)` `o` satisfies the entry `owned 1`. -/
theorem countSome_accepted : ruleOfRecording countSome.certified.record ``countSome = none := by
  decide +kernel

/-- `checkDecl` accepts `addEither` with the searched witness: the literal argument of the
borrowed parameter needs no backer. -/
theorem addEither_accepted : ruleOfRecording addEither.certified.record ``addEither = none := by
  decide +kernel

/-- The impure type `tagged` of a literal: not a reference type. -/
def tagged : Expr := .const `tagged []

/-- `cases x : Option | none => inc x; return x | some => return x` on an owned `x : tobj`: the
`inc` is checked (`lean_inc`) when `check` and unchecked (`lean_inc_ref`) otherwise. -/
def boxInc (name : Name) (check : Bool) : Decl .impure :=
  decl name [param 1 tobj false]
    (.cases (.mk ``Option tobj (uniqFVarId 1)
      #[.ctorAlt (ctorInfo ``Option.none 0 0)
          (.inc (uniqFVarId 1) 1 check false (.return (uniqFVarId 1))),
        .ctorAlt (ctorInfo ``Option.some 1 1) (.return (uniqFVarId 1))]))

/-- `boxInc` with a checked `inc`. -/
def boxIncChecked : Decl .impure := boxInc `boxIncChecked true

/-- `boxInc` with an unchecked `inc`. -/
def boxIncUnchecked : Decl .impure := boxInc `boxIncUnchecked false

/-- `checkDecl` accepts `boxIncChecked`: a checked `inc` of `box(0)` does nothing. -/
theorem boxIncChecked_accepted : rejectionIn [boxIncChecked] boxIncChecked = none := by
  decide +kernel

/-- `checkDecl` rejects `boxIncUnchecked` with `Rule.uncheckedOnScalar`: `lean_inc_ref` would
write to the scalar `box(0)` as if it were a cell. -/
theorem boxIncUnchecked_rejected :
    rejectionIn [boxIncUnchecked] boxIncUnchecked = some .uncheckedOnScalar := by
  decide +kernel

/-- `jp j := dec x; let r := 0; return r; cases x : Option | none => jmp j | some => jmp j` on
an owned `x : tobj`: the `dec` is checked when `check` and unchecked otherwise. At the jump from
`none`, `x` is `box(0)`. -/
def boxJoin (name : Name) (check : Bool) : Decl .impure :=
  decl name [param 1 tobj false]
    (.jp (.mk (uniqFVarId 10) `j #[] tobj
        (.dec (uniqFVarId 1) 1 check false none (.let zero (.return (uniqFVarId 3)))))
      (.cases (.mk ``Option tobj (uniqFVarId 1)
        #[.ctorAlt (ctorInfo ``Option.none 0 0) (.jmp (uniqFVarId 10) #[]),
          .ctorAlt (ctorInfo ``Option.some 1 1) (.jmp (uniqFVarId 10) #[])])))

/-- `boxJoin` with a checked `dec`. -/
def boxJoinChecked : Decl .impure := boxJoin `boxJoinChecked true

/-- `boxJoin` with an unchecked `dec`. -/
def boxJoinUnchecked : Decl .impure := boxJoin `boxJoinUnchecked false

/-- `checkDecl` accepts `boxJoinChecked`: the `box(0)` at the jump from `none` satisfies the
entry `owned 1` of `x`. -/
theorem boxJoinChecked_accepted : rejectionIn [boxJoinChecked] boxJoinChecked = none := by
  decide +kernel

/-- `checkDecl` rejects `boxJoinUnchecked` with `Rule.uncheckedOnScalar`: the entry of `x`,
which one jump reaches with `box(0)`, is not known to be a pointer. -/
theorem boxJoinUnchecked_rejected :
    rejectionIn [boxJoinUnchecked] boxJoinUnchecked = some .uncheckedOnScalar := by
  decide +kernel

/-- `jp j (y : @& tobj) := dec x; inc y; return y`, then `let a := 1; jmp j a` with
`a = _uniq.4 : tagged` when `literal`, else `jmp j x`, on an owned `x : obj`. -/
def scalarBorrow (name : Name) (literal : Bool) : Decl .impure :=
  let one : LetDecl .impure :=
    { fvarId := uniqFVarId 4, binderName := `a, type := tagged, value := .lit (.nat 1) }
  decl name [param 1 obj false]
    (.jp (.mk (uniqFVarId 10) `j #[param 11 tobj true] tobj
        (.dec (uniqFVarId 1) 1 true false none
          (.inc (uniqFVarId 11) 1 true false (.return (uniqFVarId 11)))))
      (if literal then .let one (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 4)])
       else .jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1)]))

/-- `scalarBorrow` passing a literal. -/
def literalBorrow : Decl .impure := scalarBorrow `literalBorrow true

/-- `scalarBorrow` passing the owned `x`. -/
def ownerBorrow : Decl .impure := scalarBorrow `ownerBorrow false

/-- `checkDecl` accepts `literalBorrow`: the scalar `a` needs no backer, so `dec x` leaves `y`
alive. -/
theorem literalBorrow_accepted : rejectionIn [literalBorrow] literalBorrow = none := by
  decide +kernel

/-- `checkDecl` rejects `ownerBorrow` with `Rule.dead`: `y` is backed by `x`, which `dec x` may
free before `inc y`. -/
theorem ownerBorrow_rejected : rejectionIn [ownerBorrow] ownerBorrow = some .dead := by
  decide +kernel

/-- The constructor `C` assumed of the one parameter `x` of `reuseSetTag`. -/
def setTagCtors : List (Name × List (Option CtorInfo)) :=
  [(`reuseSetTag, [some (ctorInfo `C 0 1)])]

/-- `narrowCaller (p : obj) := let c := ctor C[p]; let r := reuseSetTag c; return r`, with
`p = _uniq.30`, `c = _uniq.32` and `r = _uniq.33`: it passes `reuseSetTag` a cell of `C`. -/
def narrowCaller : Decl .impure :=
  decl `narrowCaller [param 30 obj false]
    (.let { fvarId := uniqFVarId 32, binderName := `c, type := obj,
            value := .ctor (ctorInfo `C 0 1) #[.fvar (uniqFVarId 30)] }
      (.let { fvarId := uniqFVarId 33, binderName := `r, type := tobj,
              value := .fap `reuseSetTag #[.fvar (uniqFVarId 32)] }
        (.return (uniqFVarId 33))))

/-- The first declaration of `decls` that `check` rejects, with the rule, when it assumes the
constructors `ctors` of the parameters, with the witness `search` computes with them, and checks
them at the calls. -/
def rejectionAssuming (decls : List (Decl .impure))
    (ctors : List (Name × List (Option CtorInfo))) : Option (Name × Rule) :=
  let P : Source.Program := { decls := decls, prims := [] }
  decls.findSome? fun decl =>
    match checkDecl P (search P [] [] ctors) decl ((ctors.lookup decl.name).getD []) ctors with
    | .ok () => none
    | .error rule => some (decl.name, rule)

/-- `check` of the program `decls` with the constructors `ctors` assumed of the parameters, with
the witness `search` computes with them, checking the constructors `calls` at the calls. -/
def checkAssuming (decls : List (Decl .impure))
    (ctors calls : List (Name × List (Option CtorInfo))) : Bool :=
  let P : Source.Program := { decls := decls, prims := [] }
  Source.Ownership.check P (search P [] [] ctors) ctors calls

/-- With `C` assumed of the parameter of `reuseSetTag` and checked at the calls, `check` accepts
`reuseSetTag` and `narrowCaller`, which passes it a cell of `C`, and rejects `wideCaller`, which
passes it a cell of `W`, with `Rule.argCtorUnknown`; with the assumption not checked at the calls
(the default), it accepts `wideCaller` too. -/
theorem setTag_assumed_calls :
    rejectionAssuming [reuseSetTag, narrowCaller] setTagCtors = none ∧
      rejectionAssuming [reuseSetTag, wideCaller] setTagCtors =
        some (`wideCaller, .argCtorUnknown) ∧
      checkAssuming [reuseSetTag, narrowCaller] setTagCtors setTagCtors = true ∧
      checkAssuming [reuseSetTag, wideCaller] setTagCtors setTagCtors = false ∧
      checkAssuming [reuseSetTag, wideCaller] setTagCtors [] = true := by
  decide +kernel

end CertiLeanTest.Ownership
