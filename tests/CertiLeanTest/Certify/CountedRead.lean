/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.EarlierDecision

/-!
# The counted read route

`lexOrd` and `Ord.lex` (Init.Data.Ord.Basic) are instances of the lexicographic order on pairs. The
compiler gives `lexOrd` the helper `lexOrd._redArg`, whose body reads the closures of the two
projections, closed terms, through their once cells and partially applies `compareOn._boxed` and
`compareLex._boxed`, functions of another module; the bodies of `lexOrd` and `Ord.lex` call it.
`certilean` takes only functions compiled in its own module, so the certify inputs here are
the same declarations made in this module, in the namespace `CountedRead`: `lexPair` with the text
of `lexOrd` and `lexOf` with the text of `Ord.lex`.

The warm module route (`Tactic.Certify.WarmModule`) does not take them: the helper partially applies
functions after its reads, so it is neither of the line route nor of the validator route. The
counted read route (`Tactic.Certify.CountedRead`) takes the module of each with its helper, of the
line route after partial applications (`Closing.Input.PapLineCalleeReady`): the bodies are certified
with counts at one table of the once cells of the members (`f.certified.tables_cells`), with the
partial applications at the arities of the members and of `compareOn._boxed` and
`compareLex._boxed`, and `f.certified.refines` states `Closing.WarmModuleCountedRefinesAt` under
`Closing.TablesWarm`: compiler IR → C refinement under the premises that the caller world places the statics and
warms the once cells of the tables and that its memory has the counts. The route holds for every
module of this shape; these two are examples.

The body of `opsOf` has the shape of `Std.Do.PredTrans.instMonad` (Std.Do.PredTrans) and of the
`selector` instances of Std.Sync and Std.Async: it reads the closure of `pick`, a closed term that
the C file stores as a static (a simple ground declaration, in `f.certified.tables_statics`),
partially applies the closures of `shift` and `keep` at `k` and builds the structure, and it applies
no closure. The selection takes it for the line route after partial applications, and the counted
read route takes its module alone, with `opsOf` itself of that route.

The counted read route does not take `callsReadMul`, whose callee `readMul` multiplies after the
read of a closed integer (`Int.mul`, a node the search has no case for), nor `intOpsOf`, of the
shape of `opsOf` with that product in its own body: the earlier routes reject `intOpsOf`, and the
counted route, one of the last passes, certifies it. The contract module route takes `callsReadMul`
with its callee, with the `Int` arithmetic of the members and the once cell of the closed integer
that `readMul` reads (`callsReadMul.certified.cells`): its claim is
`EndToEnd.IntArithOnceModuleCallRefines` at every value of that cell, from the caller worlds where
the cell is warm. The route holds for every module of this shape; this one is an example.

The contract module route takes the once reads with the Nat arithmetic too. `callsReadAdd` calls
`readAdd`, which adds a closed natural number read through its once cell: its claim is
`EndToEnd.NatArithOnceModuleCallRefines`. `readAddOf` makes the same call on the field of a
structure, at the inline-closure header: `EndToEnd.HeaderNatArithOnceModuleCallRefines`.
`callsReadMod` calls `readMod`, which takes the remainder of a closed natural number (`Nat.mod`),
so the module is certified with count steps: `EndToEnd.CountedNatArithOnceModuleCallRefines`, from
the caller worlds where every heap object has its count and the cell is warm. Each is one example
of the route, which holds for every module of these shapes.

A module without arithmetic takes the once reads at the contracts of the dispatcher alone.
`callsReadBig` calls `readBig`, which returns a closed natural number above `2 ^ 64`, read through
its once cell, after the contract call `Nat.decLe`: its claim is
`EndToEnd.ContractOnceModuleCallRefines`, one example of the route, and the report states its
premise `OnceStatics.Warm caller` (`CertiLeanCertify.claimForm?`). `callsReadWord` makes the same
choice between two formats, closed terms that the C file stores as statics (simple ground
declarations), the shape of `Repr.addAppParen` (Init.Data.Repr): the contract module route reads
them from their statics (the table `callsReadWord.certified.module_statics`, with no once cell). Each
format is a constructor static of `Std.Format.text` whose field is the address of the closed term
of its string, so the table, closed under the fields of its constructor statics
(`Statics.closeReads`), holds the two strings too, and its claim is
`EndToEnd.ContractTablesValueInitialRuns`, from the initial memory of the program and the initial
source state with the objects of the statics, with no premise about the caller world. It is one
example of the route, which holds for every module of this shape. `readWord` itself calls no function of the C file: a body that
reads ground statics and calls only `Nat` comparisons is the module of its definition alone
(`ContractModule.moduleAlone`), so the route takes `readWord` with the same claim at its own
statics, one example of every such body. A body that reads closed integers through their once cells
and calls only `Nat` and `Int` comparisons, an `Int` one at least, is the module of its definition
alone too: `negIndex`, the shape of `Int.ctorIdx` (Init.Data.Int.Basic), compares its argument with
the closed integer `0`, read through its once cell, by the contract call `Int.decLt`; it has no
count step, so the route keeps its once reads at the inline-closure header and its claim is
`EndToEnd.HeaderContractOnceModuleCallRefines` over the module of `negIndex` alone, at the values
of its cells of their generated types, one example of every such body. `clampInt8`, the shape of
`Int8.ofIntClamp` (Init.Data.SInt.Basic), compares its argument with the closed integers `-128`
and `127`, read through their once cells, and calls the
conversion `Int8.ofInt`; `wrapUInt8` compares its argument with the closed number `10 ^ 20`, read
through its once cell, and calls the conversion `UInt8.ofNat`. A body that compares a once read,
projects and unboxes no object, has no count step and calls only comparisons of the contract
registry and `ofNat` and `ofInt` conversions of the fixed-width integer types, one conversion at
least, is the module of its definition alone too, and the selection of the route takes the
conversion nodes. The claim for `clampInt8` uses the inline-closure header
(`EndToEnd.HeaderContractOnceModuleCallRefines`), and the claim for `wrapUInt8` uses
`EndToEnd.ContractOnceModuleCallRefines`. Both retain the typed once cells.

`schemePort`, with the text of `Std.Http.URI.Scheme.defaultPort`, compares its argument with two
closed strings, simple ground declarations that the C file stores as statics, by `String.decEq`, an
operation of the `Array` table. The array route searches its body with the table of the statics
(`schemePort.certified.statics`), at which the reads of the strings are ground reads: its claim is
`EndToEnd.ArrayGroundStringInitialRuns`, from the initial memory of the program, whose world
places the statics, and the initial source state, which holds at the address of each static the
ground string object of its string: the claim has no premise about the caller world
(`CertiLeanCertify.claimForm?`). `windowsSize` reads the `Bool`
constant `System.Platform.isWindows` of another module, a scalar ground static (IR type `UInt8`),
and calls `String.utf8ByteSize`: the table does not pass `Closing.Input.groundTableCheck`, so its
claim is `EndToEnd.ArrayStaticCallRefines`, at every source value of the static, from the caller
worlds that place it at the signatures of the context of the declaration
(`StaticValues.PlacedAt caller`). Each is one example of the route, which holds for every body
that calls an operation of the table and whose holes are such calls and reads of ground statics.
-/

namespace CountedRead

/-- The text of `lexOrd`: the lexicographic order on pairs. -/
@[instance_reducible] def lexPair [Ord α] [Ord β] : Ord (α × β) where
  compare := compareLex (compareOn (·.1)) (compareOn (·.2))

/-- The text of `Ord.lex`: the lexicographic order on pairs from the two orders. -/
abbrev lexOf (_ : Ord α) (_ : Ord β) : Ord (α × β) :=
  lexPair

/-- Three operations on natural numbers. -/
structure Ops where
  /-- An operation of two arguments. -/
  pick : Nat → Nat → Nat
  /-- A shift by a constant. -/
  shift : Nat → Nat
  /-- A constant function. -/
  keep : Nat → Nat

/-- The operations at `k`: `pick` captures nothing, so the compiler makes its closure a closed term;
`shift` and `keep` capture `k`. -/
def opsOf (k : Nat) : Ops where
  pick a b := a * b + 1
  shift n := n + k
  keep _ := k

/-- Two operations on integers and an integer. -/
structure IntOps where
  /-- A product by a constant. -/
  scale : Int → Int
  /-- A constant function. -/
  base : Int → Int
  /-- A constant. -/
  big : Int

/-- The operations at `k`, with the product of `k` and a closed integer: the body reads the closure
of `base` and the closed integer, then multiplies (`Int.mul`, a node the search has no case for). -/
def intOpsOf (k : Int) : IntOps where
  scale n := n * k
  base _ := 7
  big := k * 100000000000000000000

/-- A product with a closed integer: the body reads the closed term of the literal through
`lean_obj_once`, then multiplies. -/
@[noinline] def readMul (n : Int) : Int := n * 100000000000000000000

/-- A call of `readMul`. -/
def callsReadMul (n : Int) : Int := readMul n

/-- A sum with a closed natural number: the body reads the closed term of the literal through
`lean_obj_once`, then adds. -/
@[noinline] def readAdd (n : Nat) : Nat := n + 100000000000000000000

/-- A call of `readAdd`. -/
def callsReadAdd (n : Nat) : Nat := readAdd n

/-- Two naturals. -/
structure ReadPair where
  /-- The first natural. -/
  first : Nat
  /-- The second natural. -/
  second : Nat

/-- A call of `readAdd` on a field of a pair: the module `[readAddOf, readAdd]` at the
inline-closure header. -/
def readAddOf (p : ReadPair) : Nat := readAdd p.first

/-- The remainder of a closed natural number: the body reads the closed term of the literal through
`lean_obj_once` and takes its remainder by `n` (`Nat.mod`, which the contract module route takes
with count steps). -/
@[noinline] def readMod (n : Nat) : Nat := 100000000000000000000 % n

/-- A call of `readMod`. -/
def callsReadMod (n : Nat) : Nat := readMod n

/-- A closed natural number above `2 ^ 64` or `7`, chosen by the contract call `Nat.decLe`. -/
@[noinline] def readBig (n : Nat) : Nat := if n ≤ 1024 then 100000000000000000000 else 7

/-- A call of `readBig`. -/
def callsReadBig (n : Nat) : Nat := readBig n

/-- One of two formats, each a closed term, chosen by the contract call `Nat.decLe`. -/
@[noinline] def readWord (n : Nat) : Std.Format := if n ≤ 1024 then "word small" else "word large"

/-- A call of `readWord`. -/
def callsReadWord (n : Nat) : Std.Format := readWord n

/-- The constructor index of an `Int` as the compiler lowers the match of `Int.ctorIdx`: the
contract call `Int.decLt` of the argument and the closed integer `0`. -/
def negIndex (x : Int) : Nat := if x < 0 then 1 else 0

/-- The clamp of an `Int` to `Int8` with the text of `Int8.ofIntClamp`: two `Int` comparisons and
the conversion `Int8.ofInt`. -/
def clampInt8 (i : Int) : Int8 :=
  if i ≤ -128 then -128 else if 127 ≤ i then 127 else Int8.ofInt i

/-- The low byte of a natural number below the closed number `10 ^ 20`, else zero: the contract
call `Nat.decLt` of the argument and the closed term, and the conversion `UInt8.ofNat`. -/
def wrapUInt8 (n : Nat) : UInt8 := if n < 100000000000000000000 then n.toUInt8 else 0

/-- Whether a natural number is the closed number `10 ^ 20`, above `2 ^ 64`: the contract call
`Nat.decEq` of the argument and the closed term. -/
def isBig (n : Nat) : Bool := n == 100000000000000000000

/-- The port of a scheme with the text of `Std.Http.URI.Scheme.defaultPort`: `String.decEq` of the
argument and closed strings, which are simple ground declarations. -/
def schemePort (s : String) : Nat := if s == "http" then 80 else if s == "https" then 443 else 0

/-- The UTF-8 size of a string on Windows, else zero: a read of the `Bool` constant
`System.Platform.isWindows` of another module (IR type `UInt8`, a scalar ground static) and a call
of `String.utf8ByteSize`. -/
def windowsSize (s : String) : Nat := if System.Platform.isWindows then s.utf8ByteSize else 0

end CountedRead

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.lexPair

/-- The static code pointers and the caller's placements supply the two closure reads. -/
example := (CountedRead.lexPair.certified.refines_initial_closures_reached :
  CertiLean.EndToEnd.Closing.ReadStatics CountedRead.lexPair.certified.input _ _ _ _ _ _
    CountedRead.lexPair.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CountedRead.lexPair.certified.refines_initial_closures_reached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.lexOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.opsOf

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CountedRead.intOpsOf (witness rc (pap (read (read (hole)))), without node checks): let _x.21 := Int.mul k.17 _uniq.20; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes CountedRead.intOpsOf

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.intOpsOf
example := (CountedRead.intOpsOf.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteBuiltModuleCallRefines _ _ _ _ _ _ value _ _ _ _ _
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++ CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.callsReadMul

example := (CountedRead.lexPair.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ CountedRead.lexPair.certified.tables_statics
      CountedRead.lexPair.certified.tables_cells value) _ _ _ _ _ _ _ _ _)

example := (CountedRead.lexOf.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ CountedRead.lexOf.certified.tables_statics
      CountedRead.lexOf.certified.tables_cells value) _ _ _ _ _ _ _ _ _)

example := (CountedRead.opsOf.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCountedRefinesAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ CountedRead.opsOf.certified.tables_statics
      CountedRead.opsOf.certified.tables_cells value) _ _ _ _ _ _ _ _ _)

-- The module of `lexOf` has no once cell, so its claim states no `OnceStatics.Warm caller`: the
-- table of once cells of `Closing.TablesWarm` is then warm in every memory
-- (`OnceStatics.warm_nil`).
example : CountedRead.lexOf.certified.tables_cells = [] := rfl

open Lean in
/--
info: (some #["StaticValues.PlacedAt caller"],
  "EndToEnd.dispatcher, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.lexOf.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.lexOf.certified.refines)

-- The claim of `callsReadMul` over the module of `callsReadMul` and `readMul`, at every value of
-- the once cell of the closed integer.
example := (CountedRead.callsReadMul.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.IntArithOnceModuleCallRefines CountedRead.callsReadMul.certified.program
    ⟨_, value⟩ _ CountedRead.callsReadMul.certified.function _ _)

-- The claims of `lexPair` and `opsOf` from every memory reached from an initial world with statics
-- by emitted closure placements, constructor objects and stores into the reserved blocks, at
-- reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world,
-- with no premise on the counts or the relation of the caller's memory (`refines_reached`).
example := (CountedRead.lexPair.certified.refines_reached : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCountedStaticReachedAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ CountedRead.lexPair.certified.tables_statics
      CountedRead.lexPair.certified.tables_cells value) _ _ _ _ _ _ _ _ _)

example := (CountedRead.opsOf.certified.refines_reached : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCountedStaticReachedAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ CountedRead.opsOf.certified.tables_statics
      CountedRead.opsOf.certified.tables_cells value) _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.callsReadAdd

-- The claim of `callsReadAdd` over the module of `callsReadAdd` and `readAdd`.
example := (CountedRead.callsReadAdd.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.NatArithOnceModuleCallRefines CountedRead.callsReadAdd.certified.program
    ⟨_, value⟩ _ CountedRead.callsReadAdd.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.readAddOf

-- The claim of `readAddOf` over the module of `readAddOf` and `readAdd` at the inline-closure
-- header.
example := (CountedRead.readAddOf.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderNatArithOnceModuleCallRefines CountedRead.readAddOf.certified.program
    ⟨_, value⟩ _ CountedRead.readAddOf.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.callsReadMod

-- The claim of `callsReadMod` over the module of `callsReadMod` and `readMod`, with count steps.
example := (CountedRead.callsReadMod.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.CountedNatArithOnceModuleCallRefines CountedRead.callsReadMod.certified.program
    ⟨_, value⟩ _ CountedRead.callsReadMod.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.callsReadBig

-- The claim of `callsReadBig` over the module of `callsReadBig` and `readBig`, at the contracts of
-- the dispatcher.
example := (CountedRead.callsReadBig.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.ContractOnceModuleCallRefines CountedRead.callsReadBig.certified.program
    ⟨_, value⟩ _ CountedRead.callsReadBig.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `callsReadBig`.
open Lean in
/--
info: (some #["OnceStatics.Warm caller"],
  "EndToEnd.dispatcher with the assumed big-number contracts; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.callsReadBig.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.callsReadBig.certified.refines)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.callsReadWord

-- The claim of `callsReadWord` over the module of `callsReadWord` and `readWord`, at the ground
-- statics of the two formats and of their strings and no once cell, from the initial memory and
-- the initial source state.
example := (CountedRead.callsReadWord.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns CountedRead.callsReadWord.certified.program _
    CountedRead.callsReadWord.certified.module_statics _ _
    CountedRead.callsReadWord.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `callsReadWord`.
open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.callsReadWord.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.callsReadWord.certified.refines)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.readWord

-- The claim of `readWord` over the module of `readWord` alone, at the ground statics of the two
-- formats and of their strings and no once cell, from the initial memory and the initial source
-- state.
example := (CountedRead.readWord.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns CountedRead.readWord.certified.program _
    CountedRead.readWord.certified.module_statics _ _
    CountedRead.readWord.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.negIndex

-- The claim of `negIndex` over the module of `negIndex` alone, at its once cells, at the
-- inline-closure header.
example := (CountedRead.negIndex.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines CountedRead.negIndex.certified.program
    ⟨_, value⟩ ([CountedRead.negIndex.certified.input].map
      CertiLean.EndToEnd.Closing.Input.declaration)
    CountedRead.negIndex.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `negIndex`.
open Lean in
/--
info: (some #["OnceStatics.Warm caller"],
  "generated-main data runtime with the assumed big-number contracts; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.negIndex.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.negIndex.certified.refines)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.clampInt8

-- The claim of `clampInt8` over the module of `clampInt8` alone, at its once cells.
example := (CountedRead.clampInt8.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines CountedRead.clampInt8.certified.program
    ⟨_, value⟩ ([CountedRead.clampInt8.certified.input].map
      CertiLean.EndToEnd.Closing.Input.declaration)
    CountedRead.clampInt8.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.wrapUInt8

-- The claim of `wrapUInt8` over the module of `wrapUInt8` alone, at its once cells.
example := (CountedRead.wrapUInt8.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.ContractOnceModuleCallRefines CountedRead.wrapUInt8.certified.program
    ⟨_, value⟩ ([CountedRead.wrapUInt8.certified.input].map
      CertiLean.EndToEnd.Closing.Input.declaration)
    CountedRead.wrapUInt8.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.isBig

-- The claim of `isBig` over the module of `isBig` alone, at its once cells.
example := (CountedRead.isBig.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.ContractOnceModuleCallRefines CountedRead.isBig.certified.program
    ⟨_, value⟩ ([CountedRead.isBig.certified.input].map
      CertiLean.EndToEnd.Closing.Input.declaration)
    CountedRead.isBig.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.schemePort

-- The claim of `schemePort`: the array route at its ground statics, the two closed strings, from
-- the initial memory of the program and the initial source state with the strings of the statics.
example := (CountedRead.schemePort.certified.refines :
  CertiLean.EndToEnd.ArrayGroundStringInitialRuns CountedRead.schemePort.certified.program _
    CountedRead.schemePort.certified.statics _ CountedRead.schemePort.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `schemePort`.
open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.schemePort.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.schemePort.certified.refines)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CountedRead.windowsSize

-- The claim of `windowsSize`: the array route at its scalar ground static, at every source value
-- of the static, placed at the signatures of the context of the declaration.
example := (CountedRead.windowsSize.certified.refines : ∀ value,
  CertiLean.EndToEnd.ArrayStaticCallRefines CountedRead.windowsSize.certified.program
    CountedRead.windowsSize.certified.input.directContext
    ⟨CountedRead.windowsSize.certified.statics, value⟩ CountedRead.windowsSize.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `windowsSize`.
open Lean in
/--
info: (some
    #["ArrayCall.ArrayTie caller", "StringCall.StringTie caller if ArrayCall.StringsDefined program",
      "ThunkCall.ThunkTie caller if ArrayCall.StringsDefined program", "StaticValues.PlacedAt caller"],
  "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``CountedRead.windowsSize.certified.refines,
    CertiLeanCertify.claimScope env ``CountedRead.windowsSize.certified.refines)
