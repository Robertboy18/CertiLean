/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Recording

/-!
# The size limit of certify

certify rejects a function in the phase `R (record)` with a "too large" reason when a declaration
of its recording, the function or a local declaration that it uses, has an impure LCNF body with a
chain of more than `maxChain` `let` declarations on one path (`letChain`, `tooLarge?`), or a string
literal or a name of more than `maxSymbol` bytes (`longSymbol?`).
`recordDeclaration` measures the recording right after it is computed, so a rejected function
reaches no `addDecl`: neither the compilation of `f.certified.record` (`addRecorded`) nor the kernel
evaluation of the pipeline on it (`f.certified.evaluation_eq`, phase K), which on such bodies runs
for minutes and takes more than 35 GiB of memory.

The cost of certify follows the chain of `let`s of a body, the values that its C function declares
one after another, and not its number of nodes (`Decl.size`). A limit of 600 nodes rejects the
bodies of 689 and 1627 nodes of `Std.DTreeMap.instUnion`, `instSDiff`, `instInter` and
`Std.DTreeMap.Raw.instInter`, which certify certifies, and accepts `deepSum` with 450 additions
(451 nodes), on which certify goes past 41.6 GiB. Measured by `/usr/bin/time` (peak resident
memory in GiB, the last two rows in GB; Lean 4.35.0; certify, or its phases from
`recordDeclaration` to `certifyRecorded` for the `DTreeMap` shape):

| body | nodes | chain | certify |
|---|---|---|---|
| shape of `Std.DTreeMap.instUnion` (its largest local body) | 689 | 37 | certified, 97 s, 6.9 GiB |
| shape of `Std.DTreeMap.instSDiff` (its largest local body) | 1627 | 44 | certified |
| `deepIf`, 80 nested `if x = k` at `UInt32` | 400 | 160 | certified, 321 s, 10.9 GiB |
| `deepIf`, 110 nested tests | 550 | 220 | certified, 724 s, 17.8 GiB |
| `deepIf`, 120 nested tests | 600 | 240 | no verdict after 600 s, 20.7 GiB |
| `deepSum`, 400 `+ 1` at `UInt32` in a row | 401 | 401 | no verdict after 600 s, 37.2 GiB |
| `deepSum`, 450 `+ 1` | 451 | 451 | stopped at 41.6 GiB after 751 s |
| `deep` of `DeepRecord`, 300 locals | 595 | 595 | K: deterministic timeout, 262 s, 35.7 GiB |
| `deepIf`, 300 nested tests | 1500 | 600 | no verdict after 1801 s, 34.32 GB |
| `deepSum`, 700 `+ 1` | 701 | 701 | K: deterministic timeout, 337 s, 39.24 GB |

`maxChain` is 300, between 240, the longest chain measured under 21 GiB, and 401, the shortest
chain measured past 37 GiB: the bodies of the four `DTreeMap` functions (chains 37 and 44) are
recorded, and `deepSum` with 300 additions or more, `deepIf` with 300 nested tests and `deep` are
rejected (`DeepRecord` is `CertiLeanTest.Certify.DeepRecord`).

The name of the global of a string literal contains the literal (`ToClight.stringSymbol`), and an
identifier of the lowered program is a binary number with one constructor for each bit of its name. So
every step after the recording recurs once for each bit of a literal, and one of 328,000 bytes ends Lean
with a stack overflow, which no command can catch. `maxSymbol` is 65,536 bytes.
-/

namespace CertiLean.Tactic.Certify.Size

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The largest value of a path of an impure LCNF body, from its start to a `return`, a jump or an
`unreachable`, where `step` gives the value at a `let` from the value of the code after it. Each arm
of a `cases` starts a path of its own; the body of a join point or of a local function continues the
path on which it is declared, and so does the code after it. -/
partial def largestPath (step : LetDecl .impure → Nat → Nat) : Code .impure → Nat
  | .let declaration next => step declaration (largestPath step next)
  | .oset (k := next) .. | .sset (k := next) .. | .uset (k := next) .. | .inc (k := next) ..
  | .dec (k := next) .. | .setTag (k := next) .. | .del (k := next) .. => largestPath step next
  | .jp declaration next | .fun declaration next _ =>
      max (largestPath step declaration.value) (largestPath step next)
  | .cases cases =>
      cases.alts.foldl (init := 0) fun value alternative =>
        max value (largestPath step alternative.getCode)
  | .jmp .. | .return .. | .unreach .. => 0

/-- The largest number of `let` declarations on one path of an impure LCNF body: the longest chain of
values that its C function declares one after another. -/
def letChain : Code .impure → Nat := largestPath fun _ rest => rest + 1

/-- The number of bytes of the longest string literal of an impure LCNF body, and 0 when it has none. -/
def longestLiteral : Code .impure → Nat :=
  largestPath fun declaration rest =>
    match declaration.value with
    | .lit (.str text) => max text.utf8ByteSize rest
    | _ => rest

/-- The longest chain of `let`s of the impure body of `decl` (`letChain`); 0 for an extern. -/
def declLetChain (decl : Decl .impure) : Nat :=
  match decl.value with
  | .code code => letChain code
  | .extern .. => 0

/-- The longest chain of `let`s that certify goes on with (the module docstring gives the
measurements behind 300). -/
def maxChain : Nat := 300

/-- The declaration of `recording` with the longest chain of `let`s in its impure LCNF body
(`declLetChain`), and that number; the first one of them in the order of
`Recording.localDeclarations`. -/
def longestChain? (recording : Recording) : Option (Name × Nat) :=
  recording.localDeclarations.foldl (init := none) fun best decl =>
    match best with
    | some (_, chain) =>
        if declLetChain decl ≤ chain then best else some (decl.name, declLetChain decl)
    | none => some (decl.name, declLetChain decl)

/-- The most bytes of a string literal or a name of a recording that certify goes on with (the module
docstring says what happens to a longer one). -/
def maxSymbol : Nat := 65536

/-- The "too large" reason of a recording with a string literal or a declaration name of more than
`maxSymbol` bytes, or `none`. -/
def longSymbol? (recording : Recording) : Option String :=
  let reason (what : String) (bytes : Nat) :=
    s!"too large: {what} of {bytes} bytes, more than certify's limit of {maxSymbol} \
      (`Tactic.Certify.Size.maxSymbol`)"
  let names := recording.localDeclarations.map (·.name) ++
    recording.otherModuleDeclarations.map (·.name)
  if let some name := names.find? fun name => name.toString.utf8ByteSize > maxSymbol then
    some (reason "the recording has a declaration with a name" name.toString.utf8ByteSize)
  else
    recording.localDeclarations.findSome? fun declaration =>
      match declaration.value with
      | .code code =>
        let bytes := longestLiteral code
        if bytes > maxSymbol then
          some (reason s!"{declaration.name} has a string literal" bytes) else none
      | .extern .. => none

/-- The "too large" reason of a recording with a string literal or a name of more than `maxSymbol`
bytes (`longSymbol?`) or a body whose chain of `let`s is longer than `maxChain`, or `none`. -/
def tooLarge? (recording : Recording) : Option String := longSymbol? recording <|> do
  let (name, chain) ← longestChain? recording
  if chain ≤ maxChain then none
  some s!"too large: the impure LCNF body of {name} has a chain of {chain} `let`s, more than \
    certify's limit of {maxChain} (`Tactic.Certify.Size.maxChain`), so certify starts no kernel \
    check on it"

end CertiLean.Tactic.Certify.Size
