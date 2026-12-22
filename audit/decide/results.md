# `certified_decide` on the goals of corpus.json

Written by `run.py` from results.json, at commit 41802623e87773181f70f3e22334fa32d4f9252c, at the default maxHeartbeats 200000.

| Upstream file | Goals | Proved | Run route | Kernel route | Not proved |
| --- | ---: | ---: | ---: | ---: | ---: |
| `rangePolymorphic` | 75 | 75 | 0 | 75 | 0 |
| `sint_conversions` | 20 | 20 | 12 | 8 | 0 |
| `array_isEqvAux` | 11 | 11 | 0 | 11 | 0 |
| `1985` | 8 | 0 | 0 | 0 | 8 |
| `trivial_uint` | 5 | 5 | 4 | 1 | 0 |
| `string_slice` | 3 | 3 | 0 | 3 | 0 |
| `11773` | 2 | 2 | 0 | 2 | 0 |
| **Total** | **124** | **116** | **16** | **100** | **8** |

| Goal | Statement | Result |
| --- | --- | --- |
| `1985:9` | `Json.parse "\"\\u7406\\u79d1\"" == .ok "理科"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
| `1985:10` | `Json.parse "\"\\u7406\\u79D1\"" == .ok "理科"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
| `1985:12` | `Json.pretty "\x0b" == "\"\\u000b\""` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Std.Format.be`. |
| `1985:13` | `Json.pretty "\x1b" == "\"\\u001b\""` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Std.Format.be`. |
| `1985:14` | `Json.parse "\"\\u000b\"" == .ok "\x0b"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
| `1985:15` | `Json.parse "\"\\u001b\"" == .ok "\x1b"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
| `1985:16` | `Json.parse "\"\\u000B\"" == .ok "\x0b"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
| `1985:17` | `Json.parse "\"\\u001B\"" == .ok "\x1b"` | IMPOSSIBLE to verify in stock Lean: `Json.parse` runs the partial definition `Lean.Json.Parser.anyCore` and `Json.pretty` the partial definition `Std.Format.be`. A partial definition is an opaque constant without an unfolding equation, so no proof in stock Lean 4.37 determines its result. Lean reports: certified_decide: Lean cannot unfold the partial definition `Lean.Json.Parser.anyCore`. |
