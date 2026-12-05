/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Kernel

/-!
# Tests for `kernel_eval` and `kernel_rfl`

`kernel_eval` is run on an `Except`, an `Option` and a plain computation; the
generated equations are used at their stated types. A failing computation
stops the command with its error before any kernel work, and a computation the
kernel cannot unfold is rejected with its blockers listed.

The partwise equations (`kernel_eval.splitSize`) are run on the same three
shapes and on a nested structure: each has its parts `_eq._proof_<k>` at the
stated types, each against a new noncomputable definition `<name>._part_<k>`
of the literal's field with its link `<name>._part_<k>_eq` to the projection of
`<name>`, while `<name>` stays the literal, and no axiom; with the split off,
or for a value without two large fields, the proof stays `Eq.refl` and there
is no part definition. A wrong value is rejected at the part
of the field that differs, both through `addEquation` and through the whole
pipeline (`addValuePartwise` with a literal changed after evaluation), and
leaves no equation and no part definition behind; the right value passes the
same check.

A computation in `Except Type _`, above the universe of `okValue`, gets the
one equation with the split on, the same value as with the split off,
and its failure and a wrong literal are still rejected. A value whose term is
costly to reduce and cheap to compare (`slowPair`, the shape of `toneOfInput`:
each part reduces the term again) gets the one equation when its parts
do not fit in `maxHeartbeats`, both when the first part shows it (`.plain`) and
when a later part runs out (`.except`, whose first part is cheap), and its
parts when they fit; a wrong value of that shape is still rejected.

A large list field with more entries than `kernel_eval.blockSize` is stated in
blocks (the three shapes and a nested structure): each block
`((proj …).drop n).take b = <name>._part_<k>` (the last block holds the entries
left) against a noncomputable definition of its entries, the end part
`(proj …).drop N = []` with no definition, and one link
`<name>._blocks_<k>_eq` per field by `Eq.refl`, with no axiom
(`drop_eq_append_of_take` included). The values equal those of the split
without blocks and of the one equation. A list with no more entries than a
block, or of fewer than `splitSize` objects, keeps its one part, and a
computation above `Type` its one equation. A wrong entry, a missing one and an
extra one are rejected at their block or at the end part and leave nothing
behind, as does a literal changed after evaluation; when every part holds, the
join is still checked against the equation stated, so an equation about another
term is rejected. The shape of `slowPair` keeps its blocks when they fit, has the parts
without blocks when only those fit, and the one equation when neither does.
-/

set_option maxHeartbeats 400000

namespace LeanCodegen.Tactic.KernelTests

open LeanCodegen.EndToEnd

/-- The even numbers below `n`, in decreasing order, by structural recursion. -/
def evensBelow : Nat → Except String (List Nat)
  | 0 => .ok []
  | n + 1 => if n % 2 == 0 then (n :: ·) <$> evensBelow n else evensBelow n

kernel_eval evens : List Nat := evensBelow 7

example : evensBelow 7 = .ok evens := evens_eq
example : evens = [6, 4, 2, 0] := by kernel_rfl

kernel_eval found : Nat := [3, 5, 8].find? (· > 4)

example : [3, 5, 8].find? (· > 4) = some found := found_eq

/-- The sum of the first ten numbers, compiled. -/
kernel_eval +compile total : Nat := (List.range 10).foldl (· + ·) 0

example : (List.range 10).foldl (· + ·) 0 = total := total_eq

/-- info: 45 -/
#guard_msgs in
#eval total

/-- error: kernel_eval: the computation failed: "no value" -/
#guard_msgs in
kernel_eval missing : Nat := (Except.error "no value" : Except String Nat)

/-- error: kernel_eval: the computation failed: none -/
#guard_msgs in
kernel_eval absent : Nat := ([] : List Nat).head?

example : okValue (evensBelow 1) rfl = [0] := by kernel_rfl

example : evensBelow 1 = .ok (okValue (evensBelow 1) rfl) :=
  eq_okValue _ _


/-! ## Partwise equations -/

/-- Two lists and a tag. -/
structure Pair where
  /-- The first list. -/
  left : List Nat
  /-- The second list. -/
  right : List Nat
  /-- A tag. -/
  tag : String
deriving Lean.ToExpr

/-- A pair and one more list. -/
structure Nest where
  /-- The pair. -/
  pair : Pair
  /-- The extra list. -/
  extra : List Nat
deriving Lean.ToExpr

/-- The numbers below `n` and their doubles. -/
def mkPair (n : Nat) : Pair :=
  { left := List.range n, right := (List.range n).map (· * 2), tag := "p" }

/-- `mkPair n` and the numbers below `n + 1`. -/
def nest (n : Nat) : Nest := { pair := mkPair n, extra := List.range (n + 1) }

set_option kernel_eval.splitSize 1 in
kernel_eval okPair : Pair := (Except.ok (mkPair 3) : Except String Pair)

example : (Except.ok (mkPair 3) : Except String Pair) = .ok okPair := okPair_eq

/--
info: LeanCodegen.Tactic.KernelTests.okPair_eq._proof_1 : (Except.ok (mkPair 3)).isOk = true
-/
#guard_msgs in
#check okPair_eq._proof_1

/--
info: LeanCodegen.Tactic.KernelTests.okPair_eq._proof_3 :
  (okValue (Except.ok (mkPair 3)) okPair_eq._proof_1).right = okPair._part_3
-/
#guard_msgs in
#check okPair_eq._proof_3

/-- info: 'LeanCodegen.Tactic.KernelTests.okPair_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms okPair_eq

/-- info: LeanCodegen.Tactic.KernelTests.okPair._part_3_eq : okPair._part_3 = okPair.right -/
#guard_msgs in
#check okPair._part_3_eq

example : okPair._part_3 = [0, 2, 4] := rfl

example : okPair = { left := [0, 1, 2], right := [0, 2, 4], tag := "p" } := rfl

set_option kernel_eval.splitSize 1 in
kernel_eval somePair : Pair := some (mkPair 3)

example : some (mkPair 3) = some somePair := somePair_eq

/--
info: LeanCodegen.Tactic.KernelTests.somePair_eq._proof_2 :
  ((some (mkPair 3)).get somePair_eq._proof_1).left = somePair._part_2
-/
#guard_msgs in
#check somePair_eq._proof_2

/-- info: 'LeanCodegen.Tactic.KernelTests.somePair_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms somePair_eq

set_option kernel_eval.splitSize 1 in
kernel_eval plainPair : Pair := mkPair 3

example : mkPair 3 = plainPair := plainPair_eq

/--
info: LeanCodegen.Tactic.KernelTests.plainPair_eq._proof_3 : (mkPair 3).tag = plainPair._part_3
-/
#guard_msgs in
#check plainPair_eq._proof_3

set_option kernel_eval.splitSize 1 in
kernel_eval nested : Nest := nest 3

example : nest 3 = nested := nested_eq

/--
info: LeanCodegen.Tactic.KernelTests.nested_eq._proof_2 : (nest 3).pair.right = nested._part_2
-/
#guard_msgs in
#check nested_eq._proof_2

/-- info: LeanCodegen.Tactic.KernelTests.nested_eq._proof_4 : (nest 3).extra = nested._part_4 -/
#guard_msgs in
#check nested_eq._proof_4

/-- info: 'LeanCodegen.Tactic.KernelTests.nested_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms nested_eq

/-- info: LeanCodegen.Tactic.KernelTests.nested._part_4_eq : nested._part_4 = nested.extra -/
#guard_msgs in
#check nested._part_4_eq

example : nested._part_4 = [0, 1, 2, 3] := rfl

set_option kernel_eval.splitSize 0 in
kernel_eval whole : Pair := mkPair 3

/-- The default split size keeps one `Eq.refl` for small values. -/
kernel_eval small : Pair := mkPair 3

open Lean Meta Elab Term in
run_elab do
  for name in [``evens_eq, ``whole_eq, ``small_eq] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is missing"
    unless info.value.isAppOf ``Eq.refl do throwError "{name} is not proved by Eq.refl"
    if (← getEnv).contains (name ++ `_proof_1) then throwError "{name} has parts"
  for name in [``okPair_eq, ``somePair_eq, ``plainPair_eq, ``nested_eq] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is missing"
    if info.value.isAppOf ``Eq.refl then throwError "{name} is proved by Eq.refl"
  -- the part definitions, one per field part (none for the success part), each noncomputable
  -- and holding a literal; the values stay the literals
  let parts : List (Name × List Nat × Nat) := [(``okPair, [2, 3, 4], 1), (``somePair, [2, 3, 4], 1),
    (``plainPair, [1, 2, 3], 0), (``nested, [1, 2, 3, 4], 0)]
  for (value, ks, success) in parts do
    for k in ks do
      let partName := value ++ Name.mkSimple s!"_part_{k}"
      let some (.defnInfo info) := (← getEnv).find? partName | throwError "{partName} is missing"
      unless isNoncomputable (← getEnv) partName do throwError "{partName} is computable"
      unless info.value.isAppOf ``List.cons || info.value matches .lit (.strVal _) do
        throwError "{partName} is not a literal: {info.value}"
      unless (← getEnv).contains (value ++ Name.mkSimple s!"_part_{k}_eq") do
        throwError "{partName} has no link"
    for k in [success, ks.length + success + 1] do
      if (← getEnv).contains (value ++ Name.mkSimple s!"_part_{k}") then
        throwError "{value} has a part definition {k}"
    let some (.defnInfo info) := (← getEnv).find? value | throwError "{value} is missing"
    if info.value.getUsedConstants.any (fun c => c.getPrefix == value) then
      throwError "{value} is defined over its parts"
  for value in [``evens, ``whole, ``small] do
    if (← getEnv).contains (value ++ `_part_1) then throwError "{value} has a part definition"

/-- `mkPair 3` with one wrong element in its second field. -/
def wrongPair : Pair := { left := [0, 1, 2], right := [0, 2, 5], tag := "p" }

/-- `mkPair 3`, written out. -/
def rightPair : Pair := { left := [0, 1, 2], right := [0, 2, 4], tag := "p" }

open Lean Meta Elab Term in
run_elab do
  let term := mkApp (mkConst ``mkPair) (mkNatLit 3)
  let attempt (value equationName : Name) : TermElabM (Option String) := do
    let some (.defnInfo info) := (← getEnv).find? value | throwError "{value} is missing"
    try
      discard <| addEquation 1 .plain equationName term (← mkEq term (mkConst value)) value
        info.value
      return none
    catch error => return some (← error.toMessageData.toString)
  let wrong := `LeanCodegen.Tactic.KernelTests.wrongPair_eq
  let some message ← attempt ``wrongPair wrong | throwError "the wrong value was accepted"
  unless (message.splitOn "wrongPair_eq._proof_2").length > 1 do
    throwError "the wrong value was not rejected at its second field: {message}"
  for name in [wrong, wrong ++ `_proof_1, wrong ++ `_proof_2, ``wrongPair ++ `_part_1,
      ``wrongPair ++ `_part_1_eq, ``wrongPair ++ `_part_2] do
    if (← getEnv).contains name then throwError "{name} was added"
  if let some message ← attempt ``rightPair `LeanCodegen.Tactic.KernelTests.rightPair_eq then
    throwError "the right value was rejected: {message}"
  -- The whole pipeline, with the evaluated literal replaced by a wrong one.
  let corrupt := fun (_ : Expr) =>
    toExpr ({ left := [0, 1, 2], right := [0, 2, 5], tag := "p" } : Pair)
  let failed ← try
      discard <| addValuePartwise 1 none `LeanCodegen.Tactic.KernelTests.corrupted
        `LeanCodegen.Tactic.KernelTests.corrupted_eq (mkConst ``Pair) term none false corrupt
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some message := failed | throwError "the corrupted value was accepted"
  unless message.startsWith "kernel_eval: the kernel rejected" do
    throwError "unexpected failure: {message}"
  for name in [`LeanCodegen.Tactic.KernelTests.corrupted_eq,
      `LeanCodegen.Tactic.KernelTests.corrupted._part_1] do
    if (← getEnv).contains name then throwError "{name} was added"

/-! ## Computations above `Type` -/

set_option kernel_eval.splitSize 1 in
kernel_eval highError : Pair := (Except.ok (mkPair 3) : Except Type Pair)

set_option kernel_eval.splitSize 0 in
kernel_eval highErrorWhole : Pair := (Except.ok (mkPair 3) : Except Type Pair)

example : (Except.ok (mkPair 3) : Except Type Pair) = .ok highError := highError_eq

example : highError = highErrorWhole := rfl

/-- error: kernel_eval: the computation failed: error -/
#guard_msgs in
set_option kernel_eval.splitSize 1 in
kernel_eval highMissing : Pair := (Except.error Nat : Except Type Pair)

open Lean Meta Elab Term in
run_elab do
  for name in [``highError_eq, ``highErrorWhole_eq] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is missing"
    unless info.value.isAppOf ``Eq.refl do throwError "{name} is not proved by Eq.refl"
    if (← getEnv).contains (name ++ `_proof_1) then throwError "{name} has parts"
  let term ← mkAppOptM ``Except.ok #[mkSort Level.one, mkConst ``Pair,
    mkApp (mkConst ``mkPair) (mkNatLit 3)]
  let corrupt := fun (_ : Expr) =>
    toExpr ({ left := [0, 1, 2], right := [0, 2, 5], tag := "p" } : Pair)
  let failed ← try
      discard <| addValuePartwise 1 none `LeanCodegen.Tactic.KernelTests.highCorrupted
        `LeanCodegen.Tactic.KernelTests.highCorrupted_eq (mkConst ``Pair) term none false
        corrupt
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some message := failed | throwError "the corrupted value above Type was accepted"
  unless message.startsWith "kernel_eval: the kernel rejected" do
    throwError "unexpected failure: {message}"
  if (← getEnv).contains `LeanCodegen.Tactic.KernelTests.highCorrupted_eq then
    throwError "highCorrupted_eq was added"

/-! ## Parts that do not fit in `maxHeartbeats` -/

/--
`mkPair 3` behind a test that the kernel decides by reducing a sum of `n`
numbers: reducing `slowPair n` to a constructor costs much more than comparing
its fields, and each part of a partwise equation pays it again.
-/
def slowPair (n : Nat) : Pair :=
  if (List.range n).foldl (· + ·) 0 = 1 then mkPair 0 else mkPair 3

set_option maxHeartbeats 6500 in
set_option kernel_eval.splitSize 1 in
kernel_eval slowPlain : Pair := slowPair 10000

set_option maxHeartbeats 6500 in
set_option kernel_eval.splitSize 1 in
kernel_eval slowOk : Pair := (Except.ok (slowPair 10000) : Except String Pair)

set_option kernel_eval.splitSize 1 in
kernel_eval slowSplit : Pair := slowPair 10000

example : slowPair 10000 = slowPlain := slowPlain_eq

example : (Except.ok (slowPair 10000) : Except String Pair) = .ok slowOk := slowOk_eq

example : slowPair 10000 = slowSplit := slowSplit_eq

/-- `mkPair 3` with one wrong element in its last field. -/
def wrongTag : Pair := { left := [0, 1, 2], right := [0, 2, 4], tag := "q" }

open Lean Meta Elab Term in
run_elab do
  for name in [``slowPlain_eq, ``slowOk_eq] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is missing"
    unless info.value.isAppOf ``Eq.refl do throwError "{name} is not proved by Eq.refl"
    if (← getEnv).contains (name ++ `_proof_1) then throwError "{name} has parts"
  let some (.thmInfo info) := (← getEnv).find? ``slowSplit_eq | throwError "slowSplit_eq is missing"
  if info.value.isAppOf ``Eq.refl then throwError "slowSplit_eq is proved by Eq.refl"
  unless (← getEnv).contains ``slowSplit_eq._proof_3 do throwError "slowSplit_eq has no third part"
  unless (← getEnv).contains ``slowSplit._part_3_eq do throwError "slowSplit has no third link"
  for name in [``slowPlain ++ `_part_1, ``slowOk ++ `_part_2] do
    if (← getEnv).contains name then throwError "{name} was kept with the dropped parts"
  -- A wrong value of the same shape, in the same budget: rejected, and nothing is added.
  let term := mkApp (mkConst ``slowPair) (mkNatLit 10000)
  let some (.defnInfo wrong) := (← getEnv).find? ``wrongTag | throwError "wrongTag is missing"
  let equationName := `LeanCodegen.Tactic.KernelTests.wrongTag_eq
  let rejected ← withOptions (maxHeartbeats.set · 6500) <|
      withTheReader Core.Context ({ · with maxHeartbeats := 6500 * 1000 }) <|
      withCurrHeartbeats do
    try
      discard <| addEquation 1 .plain equationName term (← mkEq term (mkConst ``wrongTag))
        ``wrongTag wrong.value
      pure false
    catch _ => pure true
  unless rejected do throwError "the wrong value of slowPair 10000 was accepted"
  for name in [equationName, equationName ++ `_proof_1, ``wrongTag ++ `_part_1] do
    if (← getEnv).contains name then throwError "{name} was added"

/-! ## List fields in blocks (`kernel_eval.blockSize`) -/

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval okLong : Pair := (Except.ok (mkPair 5) : Except String Pair)

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 0 in
kernel_eval okLongFields : Pair := (Except.ok (mkPair 5) : Except String Pair)

set_option kernel_eval.splitSize 0 in
kernel_eval okLongWhole : Pair := (Except.ok (mkPair 5) : Except String Pair)

example : (Except.ok (mkPair 5) : Except String Pair) = .ok okLong := okLong_eq

example : okLong = okLongFields := rfl

example : okLong = okLongWhole := rfl

/--
info: LeanCodegen.Tactic.KernelTests.okLong_eq._proof_3 :
  List.take 2 (List.drop 2 (okValue (Except.ok (mkPair 5)) okLong_eq._proof_1).left) =
    okLong._part_3
-/
#guard_msgs (whitespace := lax) in
#check okLong_eq._proof_3

/--
info: LeanCodegen.Tactic.KernelTests.okLong_eq._proof_4 :
  List.take 1 (List.drop 4 (okValue (Except.ok (mkPair 5)) okLong_eq._proof_1).left) =
    okLong._part_4
-/
#guard_msgs (whitespace := lax) in
#check okLong_eq._proof_4

/--
info: LeanCodegen.Tactic.KernelTests.okLong_eq._proof_5 :
  List.drop 5 (okValue (Except.ok (mkPair 5)) okLong_eq._proof_1).left = []
-/
#guard_msgs in
#check okLong_eq._proof_5

/--
info: LeanCodegen.Tactic.KernelTests.okLong._blocks_2_eq :
  okLong._part_2 ++ (okLong._part_3 ++ (okLong._part_4 ++ [])) = okLong.left
-/
#guard_msgs in
#check okLong._blocks_2_eq

/--
info: LeanCodegen.Tactic.KernelTests.okLong_eq._proof_10 :
  (okValue (Except.ok (mkPair 5)) okLong_eq._proof_1).tag = okLong._part_10
-/
#guard_msgs in
#check okLong_eq._proof_10

/-- info: 'LeanCodegen.Tactic.KernelTests.okLong_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms okLong_eq

/-- info: 'LeanCodegen.EndToEnd.drop_eq_append_of_take' does not depend on any axioms -/
#guard_msgs in
#print axioms drop_eq_append_of_take

example : okLong._part_3 = [2, 3] := rfl

example : okLong._part_8 = [8] := rfl

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval someLong : Pair := some (mkPair 5)

example : some (mkPair 5) = some someLong := someLong_eq

/--
info: LeanCodegen.Tactic.KernelTests.someLong_eq._proof_2 :
  List.take 2 (List.drop 0 ((some (mkPair 5)).get someLong_eq._proof_1).left) = someLong._part_2
-/
#guard_msgs in
#check someLong_eq._proof_2

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval plainLong : Pair := mkPair 5

example : mkPair 5 = plainLong := plainLong_eq

example : plainLong = okLongWhole := rfl

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval nestLong : Nest := nest 5

example : nest 5 = nestLong := nestLong_eq

example : nestLong = { pair := okLongWhole, extra := [0, 1, 2, 3, 4, 5] } := rfl

/--
info: LeanCodegen.Tactic.KernelTests.nestLong._blocks_10_eq :
  nestLong._part_10 ++ (nestLong._part_11 ++ (nestLong._part_12 ++ [])) = nestLong.extra
-/
#guard_msgs in
#check nestLong._blocks_10_eq

/-- info: 'LeanCodegen.Tactic.KernelTests.nestLong_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms nestLong_eq

-- A field with as many entries as a block keeps its one part.
set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 3 in
kernel_eval okShort : Pair := (Except.ok (mkPair 3) : Except String Pair)

example : okShort = okPair := rfl

example : okShort = whole := rfl

/--
info: LeanCodegen.Tactic.KernelTests.okShort_eq._proof_3 :
  (okValue (Except.ok (mkPair 3)) okShort_eq._proof_1).right = okShort._part_3
-/
#guard_msgs in
#check okShort_eq._proof_3

/-- Two lists of twelve numbers and one of five equal numbers. -/
structure Triple where
  /-- The numbers below twelve. -/
  first : List Nat
  /-- The numbers from 100 to 111. -/
  second : List Nat
  /-- Five sevens. -/
  third : List Nat
deriving Lean.ToExpr

/-- A value whose third list has more entries than a block and few expression objects. -/
def triple : Triple :=
  { first := List.range 12, second := (List.range 12).map (· + 100), third := List.replicate 5 7 }

-- A list field of fewer than `splitSize` objects keeps its one part.
set_option kernel_eval.splitSize 50 in
set_option kernel_eval.blockSize 2 in
kernel_eval tripleSplit : Triple := triple

set_option kernel_eval.splitSize 0 in
kernel_eval tripleWhole : Triple := triple

example : triple = tripleSplit := tripleSplit_eq

example : tripleSplit = tripleWhole := rfl

/--
info: LeanCodegen.Tactic.KernelTests.tripleSplit_eq._proof_15 : triple.third = tripleSplit._part_15
-/
#guard_msgs in
#check tripleSplit_eq._proof_15

/-! ### Above `Type` and the shape of `slowPair` with blocks -/

set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval highLong : Pair := (Except.ok (mkPair 5) : Except Type Pair)

example : (Except.ok (mkPair 5) : Except Type Pair) = .ok highLong := highLong_eq

example : highLong = okLongWhole := rfl

/-- `mkPair 5` behind the sum of `slowPair`. -/
def slowLong (n : Nat) : Pair :=
  if (List.range n).foldl (· + ·) 0 = 1 then mkPair 0 else mkPair 5

-- The nine parts fit.
set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval slowBlocks : Pair := slowLong 10000

-- The nine parts do not fit and the three without blocks do.
set_option maxHeartbeats 20000 in
set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval slowFields : Pair := slowLong 10000

-- Neither fits: the one equation.
set_option maxHeartbeats 6500 in
set_option kernel_eval.splitSize 1 in
set_option kernel_eval.blockSize 2 in
kernel_eval slowOne : Pair := slowLong 10000

set_option kernel_eval.splitSize 0 in
kernel_eval slowWhole : Pair := slowLong 10000

example : slowLong 10000 = slowBlocks := slowBlocks_eq

example : slowLong 10000 = slowFields := slowFields_eq

example : slowLong 10000 = slowOne := slowOne_eq

example : slowBlocks = slowWhole := rfl

example : slowFields = slowWhole := rfl

example : slowOne = slowWhole := rfl

open Lean Meta Elab Term in
run_elab do
  let env ← getEnv
  let isRefl (name : Name) : TermElabM Bool := do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "{name} is missing"
    return info.value.isAppOf ``Eq.refl
  -- the block definitions (none for the end parts), each noncomputable and holding its
  -- entries; one link per field in blocks, none per block; the values stay the literals
  let blocks : List (Name × List (Nat × List Nat) × List Nat × List Nat) := [
    (``okLong, [(2, [0, 1]), (3, [2, 3]), (4, [4]), (6, [0, 2]), (7, [4, 6]), (8, [8])],
      [5, 9], [2, 6]),
    (``someLong, [(2, [0, 1]), (3, [2, 3]), (4, [4]), (6, [0, 2]), (7, [4, 6]), (8, [8])],
      [5, 9], [2, 6]),
    (``plainLong, [(1, [0, 1]), (2, [2, 3]), (3, [4]), (5, [0, 2]), (6, [4, 6]), (7, [8])],
      [4, 8], [1, 5]),
    (``nestLong, [(1, [0, 1]), (2, [2, 3]), (3, [4]), (5, [0, 2]), (6, [4, 6]), (7, [8]),
      (10, [0, 1]), (11, [2, 3]), (12, [4, 5])], [4, 8, 13], [1, 5, 10]),
    (``tripleSplit, [(1, [0, 1]), (6, [10, 11]), (8, [100, 101]), (13, [110, 111])],
      [7, 14], [1, 8]),
    (``slowBlocks, [(1, [0, 1]), (2, [2, 3]), (3, [4]), (5, [0, 2]), (6, [4, 6]), (7, [8])],
      [4, 8], [1, 5])]
  for (value, parts, ends, links) in blocks do
    for (k, entries) in parts do
      let partName := value ++ Name.mkSimple s!"_part_{k}"
      let some (.defnInfo info) := env.find? partName | throwError "{partName} is missing"
      unless isNoncomputable env partName do throwError "{partName} is computable"
      unless info.value.isAppOf ``List.cons && info.value == toExpr entries do
        throwError "{partName} is not the literal {entries}: {info.value}"
      if env.contains (value ++ Name.mkSimple s!"_part_{k}_eq") then
        throwError "{partName} has a link of its own"
    for k in ends do
      if env.contains (value ++ Name.mkSimple s!"_part_{k}") then
        throwError "{value} has a definition for its end part {k}"
    for k in links do
      unless ← isRefl (value ++ Name.mkSimple s!"_blocks_{k}_eq") do
        throwError "{value}._blocks_{k}_eq is not proved by Eq.refl"
    let some (.defnInfo info) := env.find? value | throwError "{value} is missing"
    if info.value.getUsedConstants.any (fun c => c.getPrefix == value) then
      throwError "{value} is defined over its parts"
    let some (.thmInfo info) := env.find? (value.appendAfter "_eq") | throwError "no equation"
    for used in [``drop_eq_append_of_take, ``List.drop_zero] do
      unless info.value.getUsedConstants.contains used do
        throwError "{value}_eq does not use {used}"
  -- the third list of `triple`: fewer than 50 objects, so one part with its link
  let sizes ← (_root_.ShareCommon.shareCommon' (toExpr triple)).getAppArgs.mapM (·.numObjs)
  unless sizes[0]! ≥ 50 && sizes[1]! ≥ 50 && sizes[2]! < 50 do
    throwError "the fields of triple have {sizes} objects"
  unless env.contains ``tripleSplit._part_15_eq do throwError "tripleSplit has no link 15"
  if env.contains (``tripleSplit ++ `_blocks_15_eq) then throwError "the third list is in blocks"
  -- without more entries than a block: the parts of the split without blocks
  for k in ([2, 3, 4] : List Nat) do
    unless env.contains (``okShort ++ Name.mkSimple s!"_part_{k}_eq") do
      throwError "okShort has no link {k}"
  for k in ([2, 3, 4] : List Nat) do
    if env.contains (``okShort ++ Name.mkSimple s!"_blocks_{k}_eq") then
      throwError "okShort has blocks"
  -- above `Type`, and when no parts fit: the one equation
  for name in [``highLong_eq, ``slowOne_eq] do
    unless ← isRefl name do throwError "{name} is not proved by Eq.refl"
    if env.contains (name ++ `_proof_1) then throwError "{name} has parts"
  for name in [``highLong ++ `_part_2, ``slowOne ++ `_part_1] do
    if env.contains name then throwError "{name} was added"
  -- when only the parts without blocks fit: those parts, each field one part
  if ← isRefl ``slowFields_eq then throwError "slowFields_eq is proved by Eq.refl"
  for k in ([1, 2, 3] : List Nat) do
    unless env.contains (``slowFields ++ Name.mkSimple s!"_part_{k}_eq") do
      throwError "slowFields has no link {k}"
  if env.contains (``slowFields ++ `_blocks_1_eq) then throwError "slowFields kept its blocks"
  unless ← isRefl ``slowBlocks._blocks_5_eq do throwError "slowBlocks has no blocks"

/-- `mkPair 5` with one wrong entry in the second block of its second field. -/
def wrongLong : Pair := { left := [0, 1, 2, 3, 4], right := [0, 2, 4, 7, 8], tag := "p" }

/-- `mkPair 5` without the last entry of its second field. -/
def shortLong : Pair := { left := [0, 1, 2, 3, 4], right := [0, 2, 4, 6], tag := "p" }

/-- `mkPair 5` with one more entry in its second field. -/
def longerLong : Pair := { left := [0, 1, 2, 3, 4], right := [0, 2, 4, 6, 8, 10], tag := "p" }

/-- `mkPair 5`, written out. -/
def rightLong : Pair := { left := [0, 1, 2, 3, 4], right := [0, 2, 4, 6, 8], tag := "p" }

/-- `mkPair 5`, written out again, for an equation about `mkPair 4`. -/
def otherLong : Pair := { left := [0, 1, 2, 3, 4], right := [0, 2, 4, 6, 8], tag := "p" }

set_option kernel_eval.blockSize 2 in
open Lean Meta Elab Term in
run_elab do
  let term := mkApp (mkConst ``mkPair) (mkNatLit 5)
  let attempt (value : Name) (equation : Expr) : TermElabM (Option String) := do
    let some (.defnInfo info) := (← getEnv).find? value | throwError "{value} is missing"
    try
      discard <| addEquation 1 .plain (value.appendAfter "_eq") term equation value info.value
      return none
    catch error => return some (← error.toMessageData.toString)
  let leftover (value : Name) : TermElabM Unit := do
    let equationName := value.appendAfter "_eq"
    for name in [equationName, equationName ++ `_proof_1, value ++ `_part_1,
        value ++ `_blocks_1_eq, value ++ `_part_5] do
      if (← getEnv).contains name then throwError "{name} was added"
  -- a wrong entry, a missing one and an extra one: rejected at the block that differs (the
  -- end part for the missing one), and nothing is left
  for (value, part) in [(``wrongLong, 6), (``shortLong, 7), (``longerLong, 7)] do
    let some message ← attempt value (← mkEq term (mkConst value))
      | throwError "{value} was accepted"
    unless (message.splitOn s!"{value.appendAfter "_eq"}._proof_{part}").length > 1 do
      throwError "{value} was not rejected at its part {part}: {message}"
    leftover value
  if let some message ← attempt ``rightLong (← mkEq term (mkConst ``rightLong)) then
    throwError "the right value was rejected: {message}"
  unless (← getEnv).contains (``rightLong ++ `_blocks_5_eq) do throwError "rightLong has no blocks"
  -- every part holds, and the join is still checked against the equation stated
  let other := mkApp (mkConst ``mkPair) (mkNatLit 4)
  let some message ← attempt ``otherLong (← mkEq other (mkConst ``otherLong))
    | throwError "an equation that the parts do not prove was accepted"
  unless (message.splitOn "otherLong_eq").length > 1 && (message.splitOn "_proof_").length == 1 do
    throwError "the equation was not rejected as a whole: {message}"
  leftover ``otherLong
  -- the whole pipeline, with the evaluated literal replaced by a wrong one
  let corrupt := fun (_ : Expr) => toExpr wrongLong
  let failed ← try
      discard <| addValuePartwise 1 none `LeanCodegen.Tactic.KernelTests.corruptedLong
        `LeanCodegen.Tactic.KernelTests.corruptedLong_eq (mkConst ``Pair) term none false corrupt
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some message := failed | throwError "the corrupted value was accepted"
  unless message.startsWith "kernel_eval: the kernel rejected" do
    throwError "unexpected failure: {message}"
  for name in [`LeanCodegen.Tactic.KernelTests.corruptedLong_eq,
      `LeanCodegen.Tactic.KernelTests.corruptedLong._part_1,
      `LeanCodegen.Tactic.KernelTests.corruptedLong._blocks_1_eq] do
    if (← getEnv).contains name then throwError "{name} was added"

end LeanCodegen.Tactic.KernelTests
