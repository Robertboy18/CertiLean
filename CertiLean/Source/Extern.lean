/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import Lean

/-!
# The Lean names of the C functions of the source model

Lean 4.37 gives some C functions several Lean constants: `Nat.ble` and `Nat.decLe` are both
`@[extern "lean_nat_dec_le"]`, `Nat.beq` and `Nat.decEq` both `@[extern "lean_nat_dec_eq"]`.
EmitC emits a call of any of them as the call of that C function, so the source model
(`Source.Model.Prim`) gives each the step of the extern of the model with that C function. This
module holds the one table that says which names these are, generated from the `@[extern]`
attributes of the environment, and the kernel facts that make the names interchangeable:

* `extern_table name [f, …] except [g, …]`: the command that declares
  `name : List (String × List Name)`, for each extern `f` of the model its C name
  (`getExternNameFor env `c f`) and the constants of the environment with that C name other than
  the excluded `g, …`, `f` first and the others sorted, and the theorem `name_agree`:
  every other constant `g` of the entry of `f` is `f` on every argument, or the `Bool` that `f`
  decides when `f` decides a proposition (`Nat.ble n m = decide (n ≤ m)`), or, when `g` returns
  a bit vector and `f` its natural, the natural of `g` (`(USize.toBitVec n).toNat =
  USize.toNat n`: Lean represents a `BitVec` by its `Nat`). The command builds the statement
  from the types of `f` and `g` and fails when they differ elsewhere; the kernel checks each
  equation by `rfl` (definitional unfolding of `f` and `g`).
* `externTable`: the table of the externs of fragment F0⁻ (`Nat.add` … `Int.ofNat`), of
  `USize.toNat` (`lean_usize_to_nat`, also the C function of `USize.toBitVec`), of
  `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` (`lean_uint8_to_nat`, `lean_uint16_to_nat`,
  `lean_uint32_to_nat`, also the C functions of `UInt8.toBitVec`, `UInt16.toBitVec` and
  `UInt32.toBitVec`) and of `UInt64.toNat` (`lean_uint64_to_nat`, also the C function of
  `UInt64.toBitVec`), of `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat` and
  `USize.ofNat` (`lean_uint8_of_nat`, …, `lean_usize_of_nat`), and of `Int8.ofNat`, `Int16.ofNat`,
  `Int32.ofNat`, `Int64.ofNat` and `ISize.ofNat` (`lean_int8_of_nat`, …, `lean_isize_of_nat`, the
  C names of no other constant), and of `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt`
  and `ISize.ofInt` (`lean_int8_of_int`, …, `lean_isize_of_int`, also the C names of no other
  constant), and of `UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec` and
  `USize.ofBitVec` (`lean_uint8_of_nat_mk`, …, `lean_usize_of_nat_mk`, also the C names of no other
  constant), and of `Nat.div` (`lean_nat_div`), `Nat.mod` (`lean_nat_mod`), `Int.natAbs`
  (`lean_nat_abs`), `Nat.land` (`lean_nat_land`), `Nat.lor` (`lean_nat_lor`), `Nat.xor`
  (`lean_nat_lxor`) and `Nat.shiftRight` (`lean_nat_shiftr`), appended last; its agreement theorem is `externTable_agree`. The constants that
  share the five unsigned C names but take a proof as well
  (`UInt8.ofNatLT`, …, `USize.ofNatLT`, `USize.ofNat32`) or return a `Char` (`Char.ofNatAux`,
  also `lean_uint32_of_nat`) are excluded: they are not the extern on every argument, so a call
  of one of them has no source step. `Nat.modCore`, also `lean_nat_mod`, is excluded as well: it
  is `Nat.mod` on every argument only by a proof, not by `rfl`, so a call of it has no source step
  either. That theorem is a
  declaration-time guard: `extern_table` fails when an alias does not agree with its extern, so the
  table lists no alias that disagrees. The alias rule of the source model, `Model.Prim.cAlias`, does
  not use it: the rule steps an alias by the step of its extern (`canonical`). The rule is sound
  without the theorem because each certificate built on it is a theorem the kernel checks.
* `externNames`: every name of the table; `canonical name`: the extern of the model whose C
  function `name` calls (the head of its entry), `name` itself outside the table;
  `heads_canonical`: the head of every entry is its own canonical name (decided once), and
  `canonical_of_mem_heads` its form for one head, whose membership in the list of heads
  `mem_by_index` proves by its position.

The table only names constants of the environment of this module (Lean and its imports); a call
of another constant with one of these C names has no source step.
-/

@[expose] public section

namespace CertiLean.Source

open Lean Elab Command Meta

/-- The constants of `env` whose C name for the C backend is `symbol`, sorted by name. -/
meta def constantsWithCName (env : Environment) (symbol : String) : Array Name :=
  let found := env.constants.fold (init := #[]) fun found name _ =>
    if getExternNameFor env `c name == some symbol then found.push name else found
  found.qsort Name.lt

/-- The agreement of `alias` with the extern `extern` of the same C name: the statement
`∀ xs, alias xs = extern xs` (or `= decide p` when `extern xs : Decidable p`, and
`(alias xs).toNat = extern xs` when `alias xs : BitVec w`) and its proof by `rfl`, which the
kernel checks when the theorem is declared. -/
meta def agreement (extern alias : Name) : MetaM (Expr × Expr) := do
  let externType ← inferType (mkConst extern)
  forallTelescope externType fun xs body => do
    let applied := mkAppN (mkConst alias) xs
    let appliedType ← inferType applied
    let lhs := match appliedType.getAppFn.constName?, appliedType.getAppArgs with
      | some ``BitVec, #[width] => mkApp2 (mkConst ``BitVec.toNat) width applied
      | _, _ => applied
    let rhs := match body.getAppFn.constName?, body.getAppArgs with
      | some ``Decidable, #[p] => mkApp2 (mkConst ``Decidable.decide) p (mkAppN (mkConst extern) xs)
      | _, _ => mkAppN (mkConst extern) xs
    unless ← isDefEq (← inferType lhs) (← inferType rhs) do
      throwError "extern_table: {alias} and {extern} have the C name of {extern} but different \
        types"
    return (← mkForallFVars xs (← mkEq lhs rhs), ← mkLambdaFVars xs (← mkEqRefl lhs))

/-- `extern_table name [f, …]` declares the table `name` of the C names of the externs `f, …`
and the constants with each C name other than the excluded `g, …`, and the theorem `name_agree`
that every such constant agrees with its extern (see the module docstring). -/
elab "extern_table " id:ident " [" externs:ident,* "]" " except " "[" excluded:ident,* "]" :
    command => do
  let env ← getEnv
  let excludedNames ← excluded.getElems.mapM fun stx =>
    liftCoreM <| realizeGlobalConstNoOverload stx
  let mut entries : Array (String × List Name) := #[]
  for stx in externs.getElems do
    let extern ← liftCoreM <| realizeGlobalConstNoOverload stx
    let some symbol := getExternNameFor env `c extern
      | throwError "extern_table: {extern} has no C name"
    let aliases := (constantsWithCName env symbol).toList.filter fun alias =>
      alias != extern && !excludedNames.contains alias
    entries := entries.push (symbol, extern :: aliases)
  let entryType := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String)
    (mkApp (mkConst ``List [0]) (mkConst ``Name))
  let value ← liftTermElabM do
    let quoted := entries.toList.map fun (symbol, names) =>
      mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String)
        (mkApp (mkConst ``List [0]) (mkConst ``Name)) (toExpr symbol) (toExpr names)
    mkListLit entryType quoted
  let name := (← getCurrNamespace) ++ id.getId
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkApp (mkConst ``List [0]) entryType, value
    hints := .abbrev, safety := .safe }
  liftCoreM <| compileDecls #[name]
  addDocStringCore name s!"The C names of the externs `{entries.toList.map (·.2.head!)}` of the \
    source model and, for each, the constants of the environment with that C name (the extern \
    first): generated by `extern_table` from the `@[extern]` attributes."
  let (type, proof) ← liftTermElabM do
    let mut statements := #[]
    let mut proofs := #[]
    for (_, names) in entries do
      match names with
      | extern :: aliases =>
          for alias in aliases do
            let (statement, proof) ← agreement extern alias
            statements := statements.push statement
            proofs := proofs.push proof
      | [] => pure ()
    match statements.back?, proofs.back? with
    | some lastStatement, some lastProof =>
        let pairs := (statements.zip proofs).pop
        pairs.foldrM (init := (lastStatement, lastProof)) fun (statement, proof) (rest, restProof) =>
          return (mkApp2 (mkConst ``And) statement rest,
            mkApp4 (mkConst ``And.intro) statement rest proof restProof)
    | _, _ => return (mkConst ``True, mkConst ``True.intro)
  let agreeName := name.appendAfter "_agree"
  liftCoreM <| addDecl <| .thmDecl { name := agreeName, levelParams := [], type, value := proof }
  addDocStringCore agreeName s!"Every constant of `{id.getId}` agrees with the extern of its \
    entry on every argument (the `Bool` the extern decides, for a decision procedure), by \
    `rfl`: generated by `extern_table`."

-- The externs of fragment F0⁻, `USize.toNat`, `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat`,
-- `UInt64.toNat`, the ten `ofNat`, the five `ofInt` and the five `ofBitVec` conversions, the `Int`
-- arithmetic of `Source.Model.IntOp`, `Nat.div`, `Nat.mod`, `Int.natAbs`, `Nat.land`, `Nat.lor`,
-- `Nat.xor`, `Nat.shiftRight`, and the constants with their C names other than those that take a proof or return
-- a `Char`.
extern_table externTable [Nat.add, Nat.sub, Nat.mul, Nat.decEq, Nat.decLt, Nat.decLe, Int.decEq,
  Int.decLt, Int.decLe, Int.ofNat, USize.toNat, UInt8.toNat, UInt16.toNat, UInt32.toNat,
  UInt64.toNat, UInt8.ofNat, UInt16.ofNat, UInt32.ofNat, UInt64.ofNat, USize.ofNat, Int8.ofNat,
  Int16.ofNat, Int32.ofNat, Int64.ofNat, ISize.ofNat, Int8.ofInt, Int16.ofInt, Int32.ofInt,
  Int64.ofInt, ISize.ofInt, UInt8.ofBitVec, UInt16.ofBitVec, UInt32.ofBitVec, UInt64.ofBitVec,
  USize.ofBitVec, Int.neg, Int.add, Int.sub, Int.mul, Int.tdiv, Int.tmod, Int.ediv, Int.emod,
  Nat.div, Nat.mod, Int.natAbs, Nat.land, Nat.lor, Nat.xor, Nat.shiftRight]
  except [UInt8.ofNatLT, UInt16.ofNatLT, UInt32.ofNatLT, UInt64.ofNatLT, USize.ofNatLT,
    USize.ofNat32, Char.ofNatAux, Nat.modCore]

/-- Every name of `externTable`: the externs of F0⁻ and the other constants with their C
names. -/
def externNames : List Name := externTable.flatMap (·.2)

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The extern of `externTable` whose C function `name` calls: the head of the entry of
`name`; `name` itself when no entry lists it. The name is compared with those of the entries by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def canonical (name : Name) : Name :=
  ((externTable.find? (name ∈ ·.2)).bind (·.2.head?)).getD name

/-- A name outside `externNames` is its own canonical name. -/
theorem canonical_of_not_mem {name : Name} (h : name ∉ externNames) : canonical name = name := by
  unfold canonical
  rw [show externTable.find? (name ∈ ·.2) = none from List.find?_eq_none.2 fun entry member found =>
    h (List.mem_flatMap.2 ⟨entry, member, of_decide_eq_true found⟩)]
  rfl

/-- A name whose canonical name is `f` is `f` or a name of `externNames`. -/
theorem eq_or_mem_of_canonical {name f : Name} (h : canonical name = f) :
    name = f ∨ name ∈ externNames := by
  by_cases member : name ∈ externNames
  · exact .inr member
  · exact .inl ((canonical_of_not_mem member).symm.trans h)

/-- Every head of an entry of `externTable` is its own canonical name, decided once (the names
compared by `EmitC.Utf8.Name.bytesBEq`). -/
theorem heads_canonical : ∀ head ∈ externTable.filterMap (·.2.head?),
    (canonical head == head) = true := by
  decide

/-- A head of an entry of `externTable` is its own canonical name. A proof of the membership by
`mem_by_index` finds the entry by its position and compares no names; the types of this proof
match without unfolding `canonical`. -/
theorem canonical_of_mem_heads {head : Name} (h : head ∈ externTable.filterMap (·.2.head?)) :
    canonical head = head :=
  LawfulBEq.eq_of_beq (heads_canonical head h)

/-- A canonical name is the name itself, or a name of `externNames` that is its own canonical
name (the head of its entry). -/
theorem canonical_eq_or_mem (name : Name) :
    canonical name = name ∨
      canonical name ∈ externNames ∧ canonical (canonical name) = canonical name := by
  cases found : externTable.find? (name ∈ ·.2) with
  | none => exact .inl (by simp [canonical, found])
  | some entry =>
    have member := List.mem_of_find?_eq_some found
    cases head : entry.2.head? with
    | none => exact .inl (by simp [canonical, found, head])
    | some h =>
      have named : canonical name = h := by simp [canonical, found, head]
      rw [named]
      exact .inr ⟨List.mem_flatMap.2 ⟨entry, member, List.mem_of_mem_head? head⟩,
        canonical_of_mem_heads (List.mem_filterMap.2 ⟨entry, member, head⟩)⟩

/-- A name that is not its own canonical name has a canonical name of `externNames` that is its
own canonical name. -/
theorem canonical_of_ne {name : Name} (ne : name ≠ canonical name) :
    canonical name ∈ externNames ∧ canonical (canonical name) = canonical name :=
  (canonical_eq_or_mem name).resolve_left (Ne.symm ne)

end ByteComparisons

end CertiLean.Source
