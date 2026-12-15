/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CompCert4Lean.Driver.Compiler

/-!
# Evaluation of the compiler on one program

Tools that let the kernel check an equation `transf_clight_program … q = .OK tp` for one concrete
program, with `q` and `tp` computed by compiled code (none of them is specific to one program):
- `Lean.ToExpr` instances for the syntax of CompCert4Lean's Clight, LTL and x86 assembly programs, so
  that a program computed by compiled code becomes a closed term built from constructors;
- `def_eval n : T := e`, which evaluates `e` by compiled code and adds the definition `n : T := v`
  of the closed term `v` of its value, with no equation (for values that the kernel cannot compute,
  such as the answers of the compiler's oracles; `kernel_eval` also proves the equation);
- `Kernel.gen` and `#kernel_variant f`, which adds a copy `f.kernel` of `f` whose well-founded
  recursions reduce in the kernel, with the theorem `f.kernel_eq : f = f.kernel` (for all arguments).
-/

open Lean CompCert4Lean CompCert4Lean.Backend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Backend.Locations

namespace CertiLean

deriving instance ToExpr for Numbers.BinNums.positive
deriving instance ToExpr for Numbers.BinNums.Z
deriving instance ToExpr for Foundation.RocqString.Rocq.Coq.Strings.String.string
deriving instance ToExpr for PTree.tree'
deriving instance ToExpr for PTree.tree

/-- A word as the term `repr bits v` of its value (the kernel evaluates `repr`). -/
instance {bits : Nat} : ToExpr (Integers.WordCore.Word bits) where
  toExpr w := mkApp2 (mkConst ``Integers.WordCore.repr) (toExpr bits) (toExpr w.intval)
  toTypeExpr := mkApp (mkConst ``Integers.WordCore.Word) (toExpr bits)

instance : ToExpr ident := inferInstanceAs (ToExpr positive)
instance : ToExpr LTL.node := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Lib.Floats.float
deriving instance ToExpr for Lib.Floats.float32
deriving instance ToExpr for Integers.comparison
deriving instance ToExpr for typ
deriving instance ToExpr for xtype
deriving instance ToExpr for calling_convention
deriving instance ToExpr for signature
deriving instance ToExpr for memory_chunk
deriving instance ToExpr for external_function
deriving instance ToExpr for builtin_arg
deriving instance ToExpr for builtin_res
deriving instance ToExpr for mreg
deriving instance ToExpr for slot
deriving instance ToExpr for loc
deriving instance ToExpr for condition
deriving instance ToExpr for addressing
deriving instance ToExpr for operation
/-- A sum of types in `Type`, as the term of its constructor. -/
instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (α ⊕ β) where
  toExpr
    | .inl a => mkApp3 (mkConst ``Sum.inl [Level.zero, Level.zero]) (toTypeExpr α) (toTypeExpr β) (toExpr a)
    | .inr b => mkApp3 (mkConst ``Sum.inr [Level.zero, Level.zero]) (toTypeExpr α) (toTypeExpr β) (toExpr b)
  toTypeExpr := mkApp2 (mkConst ``Sum [Level.zero, Level.zero]) (toTypeExpr α) (toTypeExpr β)

deriving instance ToExpr for LTL.instruction
instance : ToExpr LTL.bblock := inferInstanceAs (ToExpr (List LTL.instruction))
instance : ToExpr LTL.code := inferInstanceAs (ToExpr (PTree.tree LTL.bblock))
deriving instance ToExpr for LTL.function
deriving instance ToExpr for init_data
deriving instance ToExpr for globvar
deriving instance ToExpr for globdef
deriving instance ToExpr for fundef
deriving instance ToExpr for program
instance : ToExpr LTL.program := inferInstanceAs (ToExpr (program (fundef LTL.function) Unit))


section
open CompCert4Lean.X86.Asm
deriving instance ToExpr for ireg
deriving instance ToExpr for freg
deriving instance ToExpr for crbit
deriving instance ToExpr for preg
instance : ToExpr label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for addrmode
deriving instance ToExpr for testcond
deriving instance ToExpr for X86.Asm.instruction
instance : ToExpr X86.Asm.code := inferInstanceAs (ToExpr (List X86.Asm.instruction))
deriving instance ToExpr for X86.Asm.function
instance : ToExpr X86.Asm.program := inferInstanceAs (ToExpr (program (fundef X86.Asm.function) Unit))
end

section
open CompCert4Lean.Cfrontend
deriving instance ToExpr for Numbers.BinNums.N
deriving instance ToExpr for Ctypes.signedness
deriving instance ToExpr for Ctypes.intsize
deriving instance ToExpr for Ctypes.floatsize
deriving instance ToExpr for Ctypes.attr
deriving instance ToExpr for Ctypes.type
deriving instance ToExpr for Ctypes.struct_or_union
deriving instance ToExpr for Ctypes.member
instance : ToExpr Ctypes.members := inferInstanceAs (ToExpr (List Ctypes.member))
deriving instance ToExpr for Ctypes.composite_definition
deriving instance ToExpr for Ctypes.fundef
deriving instance ToExpr for Cop.unary_operation
deriving instance ToExpr for Cop.binary_operation
deriving instance ToExpr for Clight.expr
instance : ToExpr Clight.label := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for Clight.statement
deriving instance ToExpr for Clight.function

/-- The composite environment that `build_composite_env types` returns (the empty one if it fails). -/
def envOf (types : List Ctypes.composite_definition) : Ctypes.composite_env :=
  match Ctypes.build_composite_env types with
  | .OK env => env
  | .Error _ => PTree.empty _

/-- A Clight program as the term of its fields, with its composite environment as `envOf` of its
composite definitions and the proof of `build_composite_env` as `Eq.refl`, which the kernel checks
by evaluating `build_composite_env` (it holds for every program, since a program carries such a proof). -/
instance {F : Type} [ToExpr F] : ToExpr (Ctypes.program F) where
  toExpr p :=
    let types := toExpr p.prog_types
    let build := mkApp (mkConst ``Ctypes.build_composite_env) types
    let resEnv := mkApp (mkConst ``Common.Errors.res [Level.zero]) (mkConst ``Ctypes.composite_env)
    mkAppN (mkConst ``Ctypes.program.mk) #[toTypeExpr F, toExpr p.prog_defs, toExpr p.prog_public,
      toExpr p.prog_main, types, mkApp (mkConst ``envOf) types,
      mkApp2 (mkConst ``Eq.refl [Level.one]) resEnv build]
  toTypeExpr := mkApp (mkConst ``Ctypes.program) (toTypeExpr F)

instance : ToExpr Clight.program := inferInstanceAs (ToExpr (Ctypes.program Clight.function))
end

open Lean Elab Command Meta Term in
/-- `def_eval n : T := e` evaluates `e : T` by compiled code and adds the definition `n : T := v`,
where `v` is the closed term `toExpr` gives for the computed value (so `v` is a term built from
constructors, never copied by hand). -/
elab doc?:(docComment)? "def_eval " n:ident " : " t:term " := " e:term : command => liftTermElabM do
  let ty ← elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let inst ← synthInstance (mkApp (mkConst ``ToExpr [Level.zero]) ty)
  let v ← elabTermEnsuringType e ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let ty ← instantiateMVars ty
  let q := mkApp3 (mkConst ``ToExpr.toExpr [Level.zero]) ty inst v
  let val ← unsafe evalExpr Expr (mkConst ``Expr) q
  let name := (← getCurrNamespace) ++ n.getId
  let decl : DefinitionVal :=
    { name := name, levelParams := [], type := ty, value := val, hints := .regular 0, safety := .safe }
  addAndCompile (Declaration.defnDecl decl)
  addDocString' name Syntax.missing doc?

namespace Kernel

/-- `gen n h`: a proof of `WellFounded r` whose `Acc` proofs reduce to `Acc.intro` for `2 ^ n`
nested steps before they reach `h`. -/
theorem gen {α : Sort u} {r : α → α → Prop} : Nat → WellFounded r → WellFounded r
  | 0, h => h
  | n + 1, h => ⟨fun x => Acc.intro x fun y _ => (gen n (gen n h)).apply y⟩

open Lean Meta Elab Command

/-- Replaces each constant of `sub` by its variant and each `WellFounded.fix h` by
`WellFounded.fix (gen 40 h)`. -/
def rewrite (sub : NameMap Name) (e : Expr) : Expr :=
  let e := e.replace fun x => match x with
    | .const n ls => (sub.find? n).map (Expr.const · ls)
    | _ => none
  e.replace fun x =>
    if x.isAppOfArity ``WellFounded.fix 4 then
      let a := x.getAppArgs
      let us := x.getAppFn.constLevels!
      some (mkAppN x.getAppFn #[a[0]!, a[1]!, a[2]!,
        mkApp4 (.const ``gen [us[0]!]) a[0]! a[2]! (mkRawNatLit 40) a[3]!])
    else none

/-- State: the variant of each visited constant (`none`: unchanged), and the constants whose
value contains `WellFounded.fix` directly. -/
structure S where
  done : NameMap (Option Name) := {}
  fixes : Array Name := #[]

/-- Adds the variant `n.kernel` of the definition `n` if `n` reaches a variant that exists already
or (when `wf` holds) `WellFounded.fix`, and returns its name. -/
partial def visit (wf : Bool) (n : Name) : StateRefT S CoreM (Option Name) := do
  if let some r := (← get).done.find? n then return r
  if (← getEnv).contains (n ++ `kernel) then return some (n ++ `kernel)
  modify fun s => { s with done := s.done.insert n none }
  let some (.defnInfo d) := (← getEnv).find? n | return none
  if d.safety != .safe then return none
  let mut sub : NameMap Name := {}
  for c in d.value.getUsedConstants do
    if let some c' ← visit wf c then sub := sub.insert c c'
  let fix := wf && (d.value.find? fun x => x.isConstOf ``WellFounded.fix).isSome
  if sub.isEmpty && !fix then return none
  if fix then modify fun s => { s with fixes := s.fixes.push n }
  let n' := n ++ `kernel
  addDecl (.defnDecl { d with name := n', value := rewrite sub d.value })
  addDocStringCore n' s!"`{n}` with each constant that reaches `WellFounded.fix` replaced by its variant \
    and each proof `h` of well-foundedness replaced by `Kernel.gen 40 h`, so that the kernel unfolds its \
    recursions; equal to `{n}` by `Eq.refl`."
  modify fun s => { s with done := s.done.insert n (some n') }
  return some n'

/-- `#kernel_variant f` adds `f.kernel`, the variants of every definition that `f` uses and that
reaches `WellFounded.fix`, and the theorem `f.kernel_eq : f = f.kernel`, checked by the kernel.
`#kernel_variant reuse f` copies only the definitions that reach a variant that exists already. -/
elab "#kernel_variant " r:("reuse ")? id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let (r, s) ← (visit r.isNone n).run {}
  match r with
  | none => logInfo m!"{n}: no well-founded recursion"
  | some n' =>
    let info ← getConstInfo n
    let lhs := Expr.const n (info.levelParams.map Level.param)
    let rhs := Expr.const n' (info.levelParams.map Level.param)
    let ty ← mkEq lhs rhs
    let pf ← mkEqRefl lhs
    let thm : TheoremVal := { name := n ++ `kernel_eq, levelParams := info.levelParams, type := ty, value := pf }
    addDecl (.thmDecl thm)
    addDocStringCore (n ++ `kernel_eq) s!"`{n}` equals its variant `{n'}` (for all arguments), \
      checked by the kernel (`Eq.refl`)."
    let copies : Nat := s.done.foldl (fun k _ v => if v.isSome then k + 1 else k) 0
    logInfo m!"{n'}: {copies} variants; WellFounded.fix in {s.fixes}"

end Kernel

/-- info: Nat.add: no well-founded recursion -/
#guard_msgs in
#kernel_variant Nat.add

end CertiLean
