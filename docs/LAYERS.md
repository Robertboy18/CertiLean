# Layers of the library

The first word after `CertiLean` in the name of a module is its layer. A module imports modules of its own layer and of the layers above it in this
list, with the exceptions below. `CertiLeanExamples`, the tests and `CertiLeanCertify` come after all of them, and no module of the library imports them.
`python3 -I scripts/layers.py` checks this page against the imports. It also checks that `import CertiLean` reaches every library module without importing the examples.

1. `Base`: what everything may use and what knows nothing of the model: attributes, heartbeats, names, the UTF-8 form of names, general tactics.
2. `CompCert`: the transcription of CompCert 3.18: Clight, memory, semantics, linking.
3. `Assumption`: the attribute for stated assumptions.
4. `Impure`: the impure LCNF of Lean's compiler and its semantics.
5. `EmitC`: the surface C that Lean's emitter prints.
6. `Quote`: code as terms: LCNF and surface C.
7. `Runtime`: objects, reference counts and releases, and the functions of `lean.h`.
8. `Passes`: the compiler passes that have a theorem.
9. `ToClight`: from surface C to Clight.
10. `Source`: source values, claims and ownership.
11. `Program`: the assembled C program and its certificate.
12. `Simulation`: the runs of the C code follow the runs of the source.
13. `Contract`: the contracts of runtime functions, their registry and the rows of `lean.h`.
14. `EndToEnd`: closed theorems from the source to the C program.
15. `Tactic`: `certilean`, `certify` and the theorems that only their proofs use.

The module path determines the layer. A namespace can span several layers.

## Exceptions

These imports go against the order. Each has its reason, and an import that is not here fails the check, as does a row that no import needs.

| Module | imports | Reason |
|---|---|---|
| `CertiLean.Base.Kernel` | `CertiLean.Tactic.Certify.Bridge` | re-export of `check_bridge` |
| `CertiLean.EmitC.Upstream` | `CertiLean.Program.Pipeline` | the proof connecting the pipeline to Lean’s private emitter lives with the pinned emitter definitions |
| `CertiLean.EndToEnd.Closing.ChosenDecimal` | `CertiLean.Tactic.Certify.Route.Decimal` | the closing theorem uses the decimal initializer contract selected by the tactic |
| `CertiLean.Contract.Closing` | `CertiLean.EndToEnd.Closing.Once` | the module form of a contract claim is stated over the closing input of the end-to-end theorems, which itself applies contracts |
| `CertiLean.Contract.Header` | `CertiLean.EndToEnd.Closing.Shaped` | the module form of a contract claim is stated over the closing input of the end-to-end theorems, which itself applies contracts |
| `CertiLean.Contract.Module` | `CertiLean.EndToEnd.Closing.Module` | the module form of a contract claim is stated over the closing input of the end-to-end theorems, which itself applies contracts |
| `CertiLean.Contract.OnceModule` | `CertiLean.EndToEnd.Closing.Warm.Module` | the module form of a contract claim is stated over the closing input of the end-to-end theorems, which itself applies contracts |
| `CertiLean.Contract.Rows.Nat.AbsClosing` | `CertiLean.EndToEnd.Config` | `NatAbs.Targets.ofInput` evaluates the LP64 header lookup for the increment function |
| `CertiLean.Contract.Rows.Nat.ArithClosing` | `CertiLean.EndToEnd.Config` | `NatArithRun.lookup_sliceHeaderDefinitions` evaluates the LP64 header lookups for arithmetic helpers |
| `CertiLean.Contract.TablesModule` | `CertiLean.EndToEnd.Closing.Warm.Tables` | the module form of a contract claim is stated over the closing input of the end-to-end theorems, which itself applies contracts |
| `CertiLean.Runtime.Header.Box` | `CertiLean.Program.Main.Statements` | the header function is proved in the assembled header of the program text |
| `CertiLean.Runtime.Header.Inline.Concrete` | `CertiLean.Simulation.Concrete.Inline` | the concrete run of the inline body uses the inline step of the simulation |
| `CertiLean.Runtime.Header.IsShared` | `CertiLean.Program.Assemble` | the header function is proved in the assembled header of the program text |
| `CertiLean.Runtime.Header.Projection` | `CertiLean.Program.Assemble` | the header function is proved in the assembled header of the program text |
| `CertiLean.Runtime.Header.Value` | `CertiLean.ToClight.Literal` | the value of a header constant is read from the lowered literal |
| `CertiLean.Simulation.Concrete.Closure.BorrowPrefix` | `CertiLean.Contract.Owned.BigCheck` | one lemma about a contract is used inside the simulation proof |
| `CertiLean.Simulation.Concrete.Heap.RetainedDec` | `CertiLean.Contract.NumericReturn` | one lemma about a contract is used inside the simulation proof |
| `CertiLean.Simulation.Concrete.Heap.RetainedSuffix` | `CertiLean.Contract.Counted.Drops` | one lemma about a contract is used inside the simulation proof |
| `CertiLean.Source.Claim` | `CertiLean.EndToEnd.Refinement` | the source claim is the end-to-end statement without the premises on the C side |
| `CertiLean.Source.Claim` | `CertiLean.Simulation.Concrete.Deterministic` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Claim.ClosedCall` | `CertiLean.Simulation.Concrete.Call.Module` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Ownership.Final` | `CertiLean.Simulation.Concrete.Heap.Covered.Locals` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Ownership.Initial` | `CertiLean.Simulation.Concrete.Heap.Boundary` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Ownership.Initial` | `CertiLean.Simulation.Concrete.SelfTail.Bind` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Ownership.Invariant` | `CertiLean.Simulation.Concrete.Call.Module` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.Source.Ownership.Jump` | `CertiLean.Simulation.Concrete.SelfTail.Bind` | the claim on the source side names a call or a memory of the simulation |
| `CertiLean.ToClight.Call.RefCount` | `CertiLean.Simulation.Locals.Captured` | the lowering of the reference counts reads captured locals |
| `CertiLean.Contract.Certify.ArrayCall` | `CertiLean.Tactic.Certify.Array.NewCall` | The call proof uses the allocation rule for a fresh array. |
| `CertiLean.Contract.Certify.ArrayCall` | `CertiLean.Tactic.Certify.Array.TieKeeps` | The call proof preserves the array tie across a write. |
| `CertiLean.Contract.Certify.ArrayCall` | `CertiLean.Tactic.Certify.String.NewCall` | The call proof uses the allocation rule for a fresh string. |
| `CertiLean.Contract.Route.All` | `CertiLean.EndToEnd.Closing.FilledCells` | The combined contract uses the runs of filled cells. |
| `CertiLean.Contract.Route.Keeps` | `CertiLean.EndToEnd.Contract.ReleasedTie` | Preservation needs the tie after releasing an object. |
| `CertiLean.Contract.Rows.Inline.Claim` | `CertiLean.Tactic.Certify.Table.Closing` | The claim uses the closing rule for a table. |
| `CertiLean.Contract.Rows.Inline.Objects` | `CertiLean.EndToEnd.Certify.ArrayCounted` | The object rows use the counted array simulation. |
| `CertiLean.Contract.Rows.Inline.ScalarArrays` | `CertiLean.Tactic.Certify.Scalar.ArrayCall` | The scalar array rows use the call proof for scalar arrays. |
| `CertiLean.Contract.Rows.Inline.TieText` | `CertiLean.Tactic.Certify.Scalar.ArrayCall` | The layout description follows the scalar array call proof. |
| `CertiLean.Contract.Rows.Within` | `CertiLean.EndToEnd.Contains` | The header functions of a C file are found in every program that contains it. |
| `CertiLean.EndToEnd.Certify.ArraySelfTail` | `CertiLean.Tactic.Certify.Array.TieKeeps` | The tail call preserves the array tie. |
| `CertiLean.EndToEnd.Closing.ApplicationDepth` | `CertiLean.Tactic.Certify.Route.Ready` | The application depth bound uses the readiness condition for calls. |
| `CertiLean.EndToEnd.Closing.Closure.Everywhere` | `CertiLean.Tactic.Certify.Route.Raise` | The claim in every program holds at every larger tie. |
| `CertiLean.EndToEnd.Closing.Closure.OneResult` | `CertiLean.Tactic.Certify.Route.OneResult` | The witness for the premise of the claims has the contracts of the tables. |
| `CertiLean.EndToEnd.Closing.Closure.SameCalls` | `CertiLean.Tactic.Certify.Route.Closures` | The transfer of closure calls between programs uses the counted closure relation. |
| `CertiLean.EndToEnd.Closing.FilledCells` | `CertiLean.Tactic.Certify.Route.Claim` | The filled cell theorem specializes the counted claim. |
| `CertiLean.EndToEnd.Closing.FilledClosures` | `CertiLean.Tactic.Certify.Route.Closures` | Filled cells containing closures use the counted closure relation. |
| `CertiLean.EndToEnd.Closing.Route.Cells` | `CertiLean.Tactic.Certify.Route.Mark` | Cell initialization tracks array marks. |
| `CertiLean.EndToEnd.Closing.Static.Held` | `CertiLean.Tactic.Certify.Route.Tie` | The static object layout uses the counted tie. |
| `CertiLean.EndToEnd.Closing.Static.Runs` | `CertiLean.Tactic.Certify.Route.Closures` | Static runs use the closure call relation. |
| `CertiLean.EndToEnd.Closing.Static.Tie` | `CertiLean.Tactic.Certify.Route.Reached` | Static initialization starts from a reached state. |
| `CertiLean.Runtime.Header.Inline.MixHash` | `CertiLean.Program.Ground.NameHash` | The inline hash uses the program’s name hash computation. |
| `CertiLean.Runtime.Header.Inline.Run` | `CertiLean.Simulation.Header.Inline.CallSiteOwned` | The inline run uses the simulation of an owned call site. |
| `CertiLean.Runtime.Header.Inline.UIntDefinitions` | `CertiLean.Contract.Rows.Generate.FloatRows` | The integer definitions use the generated floating point rows. |
| `CertiLean.Runtime.RefCount.HeapLaw` | `CertiLean.Simulation.Concrete.Body.Once.Read` | The heap law covers reads of once cells. |
| `CertiLean.Runtime.RefCount.HeapLaw` | `CertiLean.Simulation.Concrete.Call.Callee` | The heap law uses the simulation of a callee. |
| `CertiLean.Runtime.RefCount.HeapLaw` | `CertiLean.Source.Ownership.CasesLayoutSteps` | The heap law uses ownership steps for case alternatives. |
| `CertiLean.Simulation.Concrete.Call.Rows` | `CertiLean.Contract.Rows.FloatCast` | The call simulation uses the floating point cast rows. |
| `CertiLean.Simulation.Concrete.Ctor.PendingScalar` | `CertiLean.Contract.Route.Filled` | Pending scalar stores use the contract for filled objects. |
| `CertiLean.Simulation.Concrete.Data.ScalarSet` | `CertiLean.Contract.Route.Filled` | Scalar updates use the contract for filled objects. |
| `CertiLean.Simulation.Concrete.Data.UnboxObject` | `CertiLean.Contract.Exact.Scalar` | The runtime is asked for a call of the scalar unboxing contract, which has one outcome. |
| `CertiLean.Simulation.Concrete.Data.UnboxObject` | `CertiLean.Contract.Scalar.Unbox` | The object case uses the scalar unboxing contract. |
| `CertiLean.Simulation.Concrete.Data.UnboxScalar` | `CertiLean.Contract.Scalar.Unbox` | The scalar case uses the scalar unboxing contract. |
| `CertiLean.Simulation.Contract.Counted` | `CertiLean.Contract.Counted.Run` | The simulation applies the counted contract run. |
| `CertiLean.Source.Claim.ArrayCopy` | `CertiLean.Contract.Array.PushCopy` | The array copy claim uses the copy branch of push. |
| `CertiLean.Source.Claim.NameCall` | `CertiLean.Program.Ground.NameHash` | The name call uses the program’s name hash computation. |
| `CertiLean.Source.Claim.NumberCall` | `CertiLean.Program.Ground.NameHash` | The number call uses the program’s name hash computation. |
| `CertiLean.Source.Claim.StringWrite` | `CertiLean.Contract.String.Copy` | The source write uses the string copy operation. |
| `CertiLean.Source.Header` | `CertiLean.Contract.Rows.Generate.FloatRows` | The source header uses generated floating point rows. |
