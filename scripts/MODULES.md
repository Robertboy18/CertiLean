# Lean 4.37 modules

The library and all modules in `CertiLeanCertify/` use Lean's module system.
The [entry point](../Certify.lean) is a plain file so the executable initializes
its metaprograms. Run `lake exe certify --json --blockers Init.Data.Nat.Sqrt.Basic`
to check the executable, including its startup path.

Run `python3 -IB scripts/modules.py --status` to recount each target.
For a new plain file, preview a conversion with `--paths FILE`, where FILE contains
one relative path per line. Add `--write` to insert public imports and a public
section. The script skips existing module headers and checks dependency order.

For a client with a `module` header, use `public import CertiLean` to re-export
the library. Add `import all CertiLean` when using `certilean`. The kernel needs
to reduce the lowering and checker definitions. An ordinary plain client uses just
`import CertiLean`. See [the HTTP example](../CertiLeanExamples/Retry.lean).

When adding a module, group public and private imports separately. Put the module
docstring above the section. Use `import all` on the defining module when a proof
needs a hidden reduction. Keep helpers private unless a public statement needs
their names. A public definition may use `@[no_expose]` to hide its body.
Check the statements, generated claims and axiom audit after rebuilding.

## Pilot measurements

The pilot in [modules.txt](modules.txt) covers 107 files, including 47 runtime
files and 20 in `Runtime/RefCount`.

In a warm build of these 107 modules, changing the proof of `Positive.toNat_pos` rebuilt
only `CertiLean.CompCert.V318.Clight`. Its public artifact was byte-identical and its
private artifact changed. Writing the literal 1 as `Nat.succ 0` in `Positive.toNat`
rebuilt 14 modules. Restoring the original source restored both artifact hashes.

| Measurement | Plain | Modular |
| --- | ---: | ---: |
| Import time (s) | 2.510 | 2.186 |
| Peak RSS (KiB) | 1,482,900 | 848,996 |
| Kernel comparisons (ms) | 456.460 | 458.298 |
| `.olean` bytes | 90,423,704 | 30,467,648 |
| `.olean.private` bytes | 0 | 59,879,736 |
| `.olean.server` bytes | 0 | 1,435,216 |

Import time and peak RSS are medians of five imports of all 107 files in each mode.
Kernel time is the median of 20 trials after warm-up. Each checks 1,600 equalities
for `Positive.sameBits` at depths 1 through 80. The artifact sizes count each part
separately. Plain importers still depend on private artifacts and may rebuild on proof edits.

## Boundaries

- [Pinned](../CertiLean/EmitC/Upstream/Pinned.lean) packages the private Lean 4.37
  emitter state and actions behind a public interface. The bridge still checks
  the actions against the installed compiler.
- [Reduction](../CertiLean/Tactic/Certify/Reduction.lean) brings together the
  private definitions the kernel uses to check a recording. The axiom audit
  reads imported proof bodies without adding them to the client's environment.
- `IdentityFile`, `ExitSeven`, `ToneOf`, `PairWith`, `KeepOpt` and `MkPair32`
  check literal imports, environment flags or the initialization code of plain
  files. They and their clients stay plain to preserve the exact C being checked.
  Tests also exercise plain clients and Lean's handling of private declarations.
- The optional assembly packages use external compiler libraries. Modules
  that import a plain file from these libraries must themselves stay plain.
