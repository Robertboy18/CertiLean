import P
import Q
import Lean.Data.Json

/-! # Comparing parser results on JSON inputs -/
open Lean
def checkOne (s : String) : IO Unit := do
  match Json.parse s, CheckedJson.parse s with
  | .error e, .error f => unless e == f do throw <| IO.userError s!"error mismatch {repr s}: {e} / {f}"
  | .ok a, .ok b =>
    unless a.compress == b.compress && (a == a) == (b == b) do throw <| IO.userError s!"value mismatch {repr s}"
    for w in [0, 1, 10, 80] do
      unless a.pretty w == b.pretty w do throw <| IO.userError s!"print mismatch {repr s}"
  | _, _ => throw <| IO.userError s!"parse mismatch {repr s}"

def main : IO Unit := do
  let mut count := 0
  for s in [""," ","null","42","true","false","{}","[]","[1,2]","{\"a\":1,\"b\":[\"漢字\",3]}","[", "\"","\"\n\"", "\"\\uD800\\uDE01\"", "\"\\uFFFF\"", "\"\\uD800\"", "\"\\uDE00\"", "\"\\u12z0\"", "\"hi\"x", "\"\\q\""] do
    checkOne s
    count := count + 1
  for n in [:65536] do
    let digits := String.ofList <| [4096,256,16,1].map fun d => Nat.digitChar ((n / d) % 16)
    for d in [digits, digits.toUpper] do
      checkOne <| " \t\"\\u" ++ d ++ "\"\n"
      count := count + 1
  IO.println s!"matched {count}"
