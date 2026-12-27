/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Runtime.CalledExternals

/-!
# The checks of `CalledExternals` with the identifiers compared as numbers

`Source.Claim.callsClosedCheck` and `Source.Claim.calledExternalsCheck` look up identifiers in the
definitions of a program by `List.lookup` and test membership by `List.contains`, which compare two
`Clight.Positive` bit by bit: the kernel walks the bits of both identifiers at
each comparison, again for each lookup, and an identifier of the generated program is long
(`sourceIdentifier` appends eight bits per byte). This module gives the same checks with every
identifier compared through its number `Clight.Positive.toNat`, by `Nat.beq`: the kernel computes
the number of each identifier once (its cache), and compares two numbers by GMP, as
`natNodupCheck` does for the distinct names of `Closing.Input.check`. Each check is proved equal to
the original one at every program and list, so a proof by evaluation of the new check is one of
the original check:

* `natBeq_toNat`: `Nat.beq` of the numbers of two identifiers is their `==`;
* `containsKey` and `containsKey_toNat`: `List.contains` at the number of an identifier;
* `lookupKey`, `lookupKey_toNat` and `lookup_of_lookupKey`: `List.lookup` at the number of an
  identifier;
* `calleesOfKey`, `calledCalleeKey`, `callsClosedCheckKey` and `calledExternalsCheckKey`, with
  `calleesOfKey_eq`, `calledCalleeKey_eq`, `callsClosedCheckKey_eq` and
  `calledExternalsCheckKey_eq`: `calleesOf`, `calledCallee`, `callsClosedCheck` and
  `calledExternalsCheck` with those lookups and memberships;
* `callsClosedCheck_of_key` and `calledExternalsCheck_of_key`: the original checks from the new
  ones, the form in which `Tactic.Certify.Calls.layeredTotal` and
  `Tactic.Certify.ClosureRoute.closureTotal` give them to the total correctness theorems.

All hold for every program, list of identifiers and list of external functions.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- `Nat.beq` of the numbers of two identifiers is their Boolean equality
(`Clight.Positive.toNat_injective`). -/
theorem natBeq_toNat (left right : Clight.Positive) :
    Nat.beq left.toNat right.toNat = (left == right) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Nat.beq_eq]
  exact ⟨fun equal => Clight.Positive.toNat_injective equal, fun equal => equal ▸ rfl⟩

/-- Whether an identifier of `identifiers` has the number `key`. -/
def containsKey (key : Nat) : List Clight.Ident → Bool
  | [] => false
  | identifier :: rest =>
    match Nat.beq key identifier.toNat with
    | true => true
    | false => containsKey key rest

/-- `containsKey` at the number of an identifier is `List.contains` of the identifier. -/
theorem containsKey_toNat (identifier : Clight.Ident) :
    ∀ identifiers : List Clight.Ident,
      containsKey identifier.toNat identifiers = identifiers.contains identifier
  | [] => rfl
  | head :: rest => by
    rw [List.contains_cons, containsKey, natBeq_toNat, containsKey_toNat identifier rest]
    cases identifier == head <;> rfl

/-- The definition at the first identifier of `definitions` with the number `key`. -/
def lookupKey (key : Nat) : List (Clight.Ident × Clight.GlobDef) → Option Clight.GlobDef
  | [] => none
  | (identifier, definition) :: rest =>
    match Nat.beq key identifier.toNat with
    | true => some definition
    | false => lookupKey key rest

/-- `lookupKey` at the number of an identifier is `List.lookup` of the identifier. -/
theorem lookupKey_toNat (identifier : Clight.Ident) :
    ∀ definitions : List (Clight.Ident × Clight.GlobDef),
      lookupKey identifier.toNat definitions = definitions.lookup identifier
  | [] => rfl
  | (head, definition) :: rest => by
    rw [lookupKey, natBeq_toNat, List.lookup, lookupKey_toNat identifier rest]
    rfl

/-- `List.lookup` from `lookupKey` at the number of the identifier. -/
theorem lookup_of_lookupKey {identifier : Clight.Ident}
    {definitions : List (Clight.Ident × Clight.GlobDef)} {definition : Clight.GlobDef}
    (found : lookupKey identifier.toNat definitions = some definition) :
    definitions.lookup identifier = some definition :=
  (lookupKey_toNat identifier definitions).symm.trans found

/-- `calleesOf` with the lookups by `lookupKey`. -/
def calleesOfKey (program : CheckedProgram) (functions : List Clight.Ident) : List Clight.Ident :=
  functions.flatMap fun identifier =>
    match lookupKey identifier.toNat program.input.definitions with
    | some (.function (.internal function)) => function.body.calleeIdentifiers
    | _ => []

/-- `calleesOfKey` is `calleesOf`. -/
theorem calleesOfKey_eq (program : CheckedProgram) (functions : List Clight.Ident) :
    calleesOfKey program functions = calleesOf program functions := by
  simp only [calleesOfKey, calleesOf, lookupKey_toNat]
  rfl

/-- `calledCallee` with the callee identifiers `callees` given, and the lookups and memberships by
`lookupKey` and `containsKey`. -/
def calledCalleeKey (program : CheckedProgram) (functions callees : List Clight.Ident) :
    Clight.Expr → Bool
  | .variable identifier type =>
    containsKey identifier.toNat callees &&
      match lookupKey identifier.toNat program.input.definitions with
      | some (.function fundef) =>
        typeBeq type (ClightSemantics.fundefType fundef) &&
          match fundef with
          | .internal _ => containsKey identifier.toNat functions
          | .external .. => true
      | none => true
      | _ => false
  | _ => false

/-- `calledCalleeKey` at the callees `calleesOf program functions` is `calledCallee`. -/
theorem calledCalleeKey_eq (program : CheckedProgram) (functions : List Clight.Ident) :
    calledCalleeKey program functions (calleesOf program functions) =
      calledCallee program functions := by
  funext expression
  cases expression <;>
    simp only [calledCalleeKey, calledCallee, containsKey_toNat, lookupKey_toNat] <;> rfl

/-- `callsClosedCheck` with the lookups and memberships by `lookupKey` and `containsKey`. -/
def callsClosedCheckKey (program : CheckedProgram) (functions : List Clight.Ident) : Bool :=
  functions.all fun identifier =>
    match lookupKey identifier.toNat program.input.definitions with
    | some (.function (.internal function)) =>
      function.body.callsWithin
          (calledCalleeKey program functions (calleesOfKey program functions)) &&
        (calleesOfKey program functions).all fun callee =>
          !containsKey callee.toNat ((function.parameters ++ function.variables).map Prod.fst)
    | _ => false

/-- `callsClosedCheckKey` is `callsClosedCheck`. -/
theorem callsClosedCheckKey_eq (program : CheckedProgram) (functions : List Clight.Ident) :
    callsClosedCheckKey program functions = callsClosedCheck program functions := by
  simp only [callsClosedCheckKey, callsClosedCheck, calleesOfKey_eq, calledCalleeKey_eq,
    lookupKey_toNat, containsKey_toNat]
  rfl

/-- **`callsClosedCheck` from `callsClosedCheckKey`.** -/
theorem callsClosedCheck_of_key {program : CheckedProgram} {functions : List Clight.Ident}
    (check : callsClosedCheckKey program functions = true) :
    callsClosedCheck program functions = true :=
  (callsClosedCheckKey_eq program functions).symm.trans check

/-- `calledExternalsCheck` with the lookups by `lookupKey`. -/
def calledExternalsCheckKey (program : CheckedProgram) (functions : List Clight.Ident)
    (allowed : List Clight.ExternalFunction) : Bool :=
  (calleesOfKey program functions).all fun identifier =>
    match lookupKey identifier.toNat program.input.definitions with
    | some (.function (.external external _ _ _)) => allowed.contains external
    | _ => true

/-- `calledExternalsCheckKey` is `calledExternalsCheck`. -/
theorem calledExternalsCheckKey_eq (program : CheckedProgram) (functions : List Clight.Ident)
    (allowed : List Clight.ExternalFunction) :
    calledExternalsCheckKey program functions allowed =
      calledExternalsCheck program functions allowed := by
  simp only [calledExternalsCheckKey, calledExternalsCheck, calleesOfKey_eq, lookupKey_toNat]
  rfl

/-- **`calledExternalsCheck` from `calledExternalsCheckKey`.** -/
theorem calledExternalsCheck_of_key {program : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction}
    (check : calledExternalsCheckKey program functions allowed = true) :
    calledExternalsCheck program functions allowed = true :=
  (calledExternalsCheckKey_eq program functions allowed).symm.trans check

end CertiLean.Source.Claim
