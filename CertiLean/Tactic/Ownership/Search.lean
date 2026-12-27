/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Check

/-!
# Computing an ownership witness

`search P imports exported` computes the `Witness` that `Source.Ownership.check` needs. It
fills the join point entries by running the checker's walk in search mode
(`Source.Ownership.walkDecl` with `search = true`). At a `jp`, that walk first walks the
continuation and records the state at every jump to the join point. The entry is the meet of
these states: the kinds of the first jump, and the knowledge shared by all jumps. The body is
then walked from that entry. A body whose search walk fails gets no entries, so `check`
rejects it.

The search is untrusted: `check` verifies its output. It keys states by `FVarId`; it does not
compute dense numeric keys.
-/

@[expose] public section

namespace CertiLean.Tactic.Ownership

open Lean Lean.Compiler.LCNF
open CertiLean.Source CertiLean.Source.Ownership

/-- The join point entries the search walk computes for `decl`, with the constructors of its
parameters that `ctors` assumes (`walkDecl`), or none if it fails. -/
def searchDecl (P : Program) (W : Witness) (decl : Decl .impure)
    (ctors : List (Option CtorInfo) := []) : List (FVarId × Entry) :=
  match walkDecl P W true decl ctors with
  | .ok out => out.joins
  | .error _ => []

/-- The witness for `P` with the given imported borrow flags and exported names, for the
constructors of parameters that `ctors` assumes (`check P W ctors`; none by default). -/
def search (P : Program) (imports : List (Name × List Bool)) (exported : List Name)
    (ctors : List (Name × List (Option CtorInfo)) := []) : Witness :=
  let W : Witness := { imports, exported }
  { W with joins := P.decls.map fun decl =>
      (decl.name, searchDecl P W decl ((ctors.lookup decl.name).getD [])) }

end CertiLean.Tactic.Ownership
