/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Recording

/-!
# The size limit of certify

By default, certify rejects a function in the phase `R (record)` with a "too large" reason when a declaration
of its recording, the function or a local declaration that it uses, has an impure LCNF body with a
chain of more than `maxChain` `let` declarations on one path (`letChain`, `tooLarge?`), or a string
literal or a name of more than `maxSymbol` bytes (`longSymbol?`).
`recordDeclaration` measures the recording right after it is computed, so a rejected function
reaches no `addDecl`: neither the compilation of `f.certified.record` (`addRecorded`) nor the kernel
evaluation of the pipeline on it (`f.certified.evaluation_eq`, phase K).

The cost of certify follows the chain of `let`s of a body, the values that its C function declares
one after another, more than its number of nodes (`Decl.size`): the largest body of
`Std.DTreeMap.instSDiff` has 1,616 nodes and a chain of 44. Measured with certify on one function at a
time (Lean 4.37.0, one run each on a shared machine; wall time and peak memory of the process):

| body | chain | certify |
|---|---|---|
| `Std.DTreeMap.instSDiff` | 44 | certified, 66 s, 5.1 GB |
| `Lean.Meta.instReprConfig_1` | 346 | certified, 88 s, 5.5 GB |
| macro of `declare_int_theorems` in `Init.Data.SInt.Lemmas` | 637 | certified, 1,601 s, 15.6 GB |
| `deep` of `DeepRecord` with 352 locals | 699 | certified with `total`, 206 s, 5.8 GB |
| `deepIf`, 349 nested `if x = k` at `UInt32` | 699 | certified with `total`, 760 s, 10.4 GB |
| `deepSum`, 699 `+ 1` at `UInt32` in a row | 700 | certified with `total`, 255 s, 5.8 GB |

`deepSum`, `deepIf` and `deep` have the three shapes of a long chain: operations on one value, nested
tests and locals (`DeepRecord` is `CertiLeanTest.Certify.DeepRecord`). `maxChain` is 700, about the longest
chain measured for each of them. The limit bounds no cost: a body under it can need more time than these.
The first decision of certify has no limit on all of its work, only one on each check of the kernel
(`certify --help`).

The name of the global of a string literal contains the literal (`ToClight.stringSymbol`), and an
identifier of the lowered program is a binary number with one constructor for each bit of its name. So
every step after the recording recurs once for each bit of a literal, and one of 328,000 bytes ends Lean
with a stack overflow, which no command can catch. `maxSymbol` is 65,536 bytes.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify

/-- Admit deeper scalar and constructor chains only when the caller has
chosen a larger working set. Literal and symbol bounds remain unchanged. -/
register_option certified.largeRecordings : Bool := {
  defValue := false
  descr := "allow recordings up to 2048 nested let bindings"
}

namespace Size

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
measurements behind it). -/
def maxChain : Nat := 700

/-- Opt-in depth for generated bodies. A 1,869-binding macro needed
50 GiB peak RSS including its 926-declaration linked recording. -/
def largeChain : Nat := 2048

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

/-- Check symbol sizes even in a deep recording. -/
def tooLargeAt? (extended : Bool) (recording : Recording) : Option String :=
  longSymbol? recording <|> do
    let (name, chain) ← longestChain? recording
    let limit := if extended then largeChain else maxChain
    if chain ≤ limit then none
    let bound := if extended then "largeChain" else "maxChain"
    some s!"too large: the impure LCNF body of {name} has a chain of {chain} `let`s, more than \
      certify's limit of {limit} (`Tactic.Certify.Size.{bound}`), so certify starts no kernel \
      check on it"

/-- Check the default chain, literal and symbol limits of a recording. -/
def tooLarge? (recording : Recording) : Option String := tooLargeAt? false recording

end Size
end CertiLean.Tactic.Certify
