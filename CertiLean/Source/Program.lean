/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Extern
public import CertiLean.Source.Header

import all CertiLean.Source.Extern

/-!
# Recorded programs and fragment F0⁻

A `Program` is the final impure LCNF that Lean's compiler produced for a root and its callees,
recorded as kernel constants, together with the modeled externs it calls. This module states
what the top half requires of one:

* `primNames`: `Source.externNames`, the externs of F0⁻ (`Nat.add`, `Nat.sub`, `Nat.mul`,
  `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, the `Int` comparisons, `Int.ofNat`), `USize.toNat`,
  `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` and `UInt64.toNat` with the core constants of
  their C names (`Nat.beq`, `Nat.ble`, `USize.toBitVec`, `UInt8.toBitVec`, `UInt16.toBitVec`,
  `UInt32.toBitVec`, `UInt64.toBitVec`), and the 268 externs of the header rows on
  unboxed integers, `Bool`s and floats, `UInt8.decEq` among them (`Source.rowNames`;
  tests/CertiLeanTest/Header/Rows.lean pins the number of rows); `Source.Model.prim` gives each
  its contract.
  `not_mem_rowNames_of_mem_externNames`: the two lists are disjoint.
* `Program.WF`: unique declaration names, no declaration named like an extern of `primNames` (the
  whole primitive domain, not only `P.prims`), every declaration has code, unique parameter names
  (on `FVarId.name`, the key of `Runtime.State.write`) and at least one parameter (this excludes
  `_closed_N` and `_boxed_const_N` constants), and lexically scoped join points (`JoinScoped`).
* `JoinScoped scope`: every `jmp` targets an enclosing join point, every `jp` binds a name that
  no enclosing join point has, and a join-point body is scoped against the join points around
  its definition only, so it cannot jump to itself. `Exec.jump` runs a body in the environment of
  the jump site; these conditions make that environment agree with the definition site on the
  join points the body can reach (`Source.JoinSummary`).
* `CodeInFragment callable`: the F0⁻ code forms (`let` of a `Nat`, `UInt8` or `UInt32` literal,
  `let` of a full application of a `callable` name, `cases` with impure alternatives, `return`)
  and its join-point stretch (`jp` with a body in the fragment, `jmp`).
  No `pap`, no closure application, no reference counting.
* `Program.InFragment`: every extern is in `primNames` and every body is in the fragment with the
  calls resolved to an extern or a declaration of the program.

`Source.Guard.check` decides both, by kernel evaluation (`Source.Guard.check_sound`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-- A recorded program: its declarations and the modeled externs it calls. -/
structure Program where
  decls : List (Decl .impure)
  prims : List Name

/-- The names of the declarations of `P`. -/
def Program.names (P : Program) : List Name := P.decls.map (·.name)

/-- The externs of fragment F0⁻: the `Nat` externs, the `Int` comparisons
`Int.decEq`, `Int.decLt` and `Int.decLe`, `Int.ofNat` (`@[extern "lean_nat_to_int"]`), the
`toNat` externs `USize.toNat`, `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` and `UInt64.toNat`,
and the other constants with their C names (`externNames`, generated from the `@[extern]`
attributes), `getObjTagNat` (`@[extern "lean_obj_tag_nat"]`, the extern of `T.ctorIdx._impl` that
Lean 4.37 compiles `T.ctorIdx` of a type with several constructors to; it reads the header of
its argument, `Source.Model.Prim.objTagNat`, and has no Lean definition to agree with), and the
externs of the header rows (`rowNames`), among them `UInt8.decEq`
(`@[extern "lean_uint8_dec_eq"]`). -/
def primNames : List Name :=
  externNames ++ ``getObjTagNat :: rowNames

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- No name of `externNames` has a header row. -/
theorem not_mem_rowNames_of_mem_externNames : ∀ name ∈ externNames, name ∉ rowNames := by
  decide +kernel

/-- A name of `externNames` has no header row. -/
theorem rowOf?_eq_none_of_mem_externNames {name : Name} (member : name ∈ externNames) :
    rowOf? name = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ found =>
    not_mem_rowNames_of_mem_externNames _ member (rowOf?_mem found)

/-- The join points of `c` are lexically scoped against `scope`, the names of the join points
bound around `c`: every `jmp` targets a name of `scope`; every `jp` binds a name outside `scope`,
its body is scoped against `scope` (it cannot jump to itself) and its continuation against
`scope` extended by its name. -/
inductive JoinScoped : List Name → Code .impure → Prop
  | «let» {scope : List Name} {d : LetDecl .impure} {k : Code .impure}
      (hk : JoinScoped scope k) : JoinScoped scope (.let d k)
  | cases {scope : List Name} {c : Cases .impure}
      (halts : ∀ alt ∈ c.alts.toList, JoinScoped scope alt.getCode) :
      JoinScoped scope (.cases c)
  | «return» {scope : List Name} (x : FVarId) : JoinScoped scope (.return x)
  | jp {scope : List Name} {decl : FunDecl .impure} {k : Code .impure}
      (hfresh : decl.fvarId.name ∉ scope) (hb : JoinScoped scope decl.value)
      (hk : JoinScoped (decl.fvarId.name :: scope) k) : JoinScoped scope (.jp decl k)
  | jmp {scope : List Name} {x : FVarId} (args : Array (Arg .impure)) (hx : x.name ∈ scope) :
      JoinScoped scope (.jmp x args)

/-- Well-formedness of a recorded program, including lexically scoped join points. No
declaration is named like a modeled extern: the primitive relation (`Source.Model.prim`)
answers every name of `primNames`, whatever `P.prims` lists, so a declaration with such a name
would give a call two meanings (`Source.Negative.clash_not_det`). -/
structure Program.WF (P : Program) : Prop where
  names_nodup : P.names.Nodup
  name_not_mem_primNames : ∀ d ∈ P.decls, d.name ∉ primNames
  code : ∀ d ∈ P.decls, ∃ body, d.value = .code body
  params_nodup : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup
  params_ne_nil : ∀ d ∈ P.decls, 0 < d.params.size
  joins_scoped : ∀ d ∈ P.decls, ∀ body, d.value = .code body → JoinScoped [] body

/-- The literals of F0⁻. -/
inductive LitInFragment : LitValue → Prop
  | nat (n : Nat) : LitInFragment (.nat n)
  | uint8 (v : UInt8) : LitInFragment (.uint8 v)
  | uint32 (v : UInt32) : LitInFragment (.uint32 v)

/-- The `let` values of F0⁻: a literal, or a full application of a `callable` name. -/
inductive LetInFragment (callable : Name → Prop) : LetValue .impure → Prop
  | lit {l : LitValue} (hl : LitInFragment l) : LetInFragment callable (.lit l)
  | fap {f : Name} {args : Array (Arg .impure)} (hf : callable f) :
      LetInFragment callable (.fap f args)

/-- The code forms of F0⁻ and its join-point stretch, with every full
application to a `callable` name: `let`, `cases`, `return`, join-point declarations and jumps. -/
inductive CodeInFragment (callable : Name → Prop) : Code .impure → Prop
  | «let» {d : LetDecl .impure} {k : Code .impure} (hv : LetInFragment callable d.value)
      (hk : CodeInFragment callable k) : CodeInFragment callable (.let d k)
  | cases {c : Cases .impure}
      (halts : ∀ alt ∈ c.alts.toList, CodeInFragment callable alt.getCode) :
      CodeInFragment callable (.cases c)
  | «return» (x : FVarId) : CodeInFragment callable (.return x)
  | jp {decl : FunDecl .impure} {k : Code .impure} (hb : CodeInFragment callable decl.value)
      (hk : CodeInFragment callable k) : CodeInFragment callable (.jp decl k)
  | jmp (x : FVarId) (args : Array (Arg .impure)) : CodeInFragment callable (.jmp x args)

/-- Every extern of `P` is in `primNames`, and every body is in the fragment with its calls resolved
to an extern or a declaration of `P`. -/
structure Program.InFragment (P : Program) : Prop where
  prims_mem : ∀ f ∈ P.prims, f ∈ primNames
  code : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
    CodeInFragment (fun f => f ∈ P.prims ∨ f ∈ P.names) body

end CertiLean.Source
