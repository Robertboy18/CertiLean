import CertiLean
import CertiLeanExamples

/-!
# Statements of the library

`lake env lean scripts/Statements.lean` writes one line per declaration whose name starts with `CertiLean`: the
name, its kind (`projection` for a structure field) and its elaborated type, separated by tabs. The type is pretty-printed on one line with full names,
without field notation and without `pp.all`, after renaming the universe parameters to `u_1`, `u_2`, ... in their
order. The output file is `$STATEMENTS_OUT` (default `statements.tsv`), sorted by name.

Declarations that Lean generates (recursors, `noConfusion`, `below`, matchers, equation lemmas, `injEq`, the
congruence lemmas `congr_simp` and `congr_eq_<i>`, internal names) are left out. `scripts/statements.py` compares
two such files.
-/

open Lean Meta

namespace Statements

/-- `name` is the `below` predicate of an inductive predicate, or one of its constructors. -/
def below (env : Environment) : Name → Bool
  | .str parent "below" => (env.find? parent).any (·.isInductive)
  | .str parent _ => match parent with
    | .str type "below" => (env.find? type).any (·.isInductive)
    | _ => false
  | _ => false

/-- Lean generated `name` for an inductive type or a definition: it is not a statement of the library. -/
def generated (env : Environment) (name : Name) : Bool :=
  name.isInternalDetail || isAuxRecursor env name || isNoConfusion env name || isRecCore env name ||
    isMatcherCore env name || below env name ||
    match name with
    | .str _ s => s == "injEq" || s == "inj" || s == "sizeOf_spec" || s == "ctorIdx" || s == "noConfusionType" ||
      s == "congr_simp" || s.startsWith "congr_eq_" || isEqnLikeSuffix s
    | _ => false

/-- The kind of a declaration, as a word: `projection` for the projection of a structure field. -/
def kind (env : Environment) : ConstantInfo → String
  | info@(.defnInfo _) | info@(.thmInfo _) => if env.isProjectionFn info.name then "projection"
    else if info matches .thmInfo _ then "theorem" else "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The type of `info` with its universe parameters renamed `u_1`, `u_2`, ..., on one line. -/
def statement (info : ConstantInfo) : MetaM String := do
  let levels := (List.range info.levelParams.length).map fun i => Level.param (.mkSimple s!"u_{i + 1}")
  let type := info.type.instantiateLevelParams info.levelParams levels
  let text ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.fieldNotation false
      |>.setBool `pp.all false |>.set `pp.maxSteps (1000000000 : Nat) |>.setBool `pp.deepTerms true) do
    return (← ppExpr type).pretty 1000000000
  return " ".intercalate ((text.splitOn "\n").map (·.trimAscii.toString))

end Statements

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let path := (← IO.getEnv "STATEMENTS_OUT").getD "statements.tsv"
  let names := env.constants.map₁.fold (init := #[]) fun names name _ =>
    if (`CertiLean).isPrefixOf name && !Statements.generated env name then names.push (toString name, name)
    else names
  let names := names.qsort (·.1 < ·.1)
  let handle ← IO.FS.Handle.mk path .write
  for (text, name) in names do
    let some info := env.find? name | continue
    let type ← try Statements.statement info catch e => pure s!"<error: {← e.toMessageData.toString}>"
    handle.putStrLn s!"{text}\t{Statements.kind env info}\t{type}"
  IO.println s!"{names.size} declarations written to {path}"
