# Kernel evaluation of JSON strings in Lean 4.37.0

This is a proposed change to the Lean sources, separate from stock CertiLean coverage.
The stock partial definitions do not provide kernel equations for the eight decisions.

Run `./check.sh` with Lean 4.37.0 on PATH. The script patches temporary copies,
compiles four isolated modules, runs the eight original propositions with
`decide +kernel`, and checks the axiom output. Only module import names change
for isolation. The declarations in this check are `Lean.Json.parse` and
`Lean.Json.pretty` from the patched source. The installed toolchain stays intact.

To run the additional checks after building CertiLean, set `CERTILEAN` to the
absolute checkout path and run the same script. The additional checks use a
renamed copy of the patched JSON declarations so that CertiLean can import
stock Lean in the same process. They compare behavior against stock Lean on
131,092 inputs and try the eight goals with `certified_decide +fast`.
Set `CHECK_CLIGHT=1` to require the compiler-backed proof with `certified_decide (share := 0)`.

## Scope

The patch uses the input byte length to bound string parsing and whitespace
scanning. It keeps nested containers on the existing recursive path. Equality
for scalars no longer depends on recursion over containers. String printing
can apply the existing escape rules directly because an escaped string has
no layout decisions. The direct printer currently materializes a character list.

The behavioral comparison is finite. No theorem equates the patched functions
to the opaque stock declarations. The source proofs do not certify generated
Clight or machine code. Neither a full Lean bootstrap nor upstream acceptance
is claimed. The patch modifies Lean source files under their existing Apache
2.0 terms. See the Lean 4.37.0 distribution for the original license and credits.

The optional Clight path is unresolved. A separate check on a renamed
prototype hit the 517-let escape table in the printer and the default
checking limit on a parser goal. Inlining the printer entry and splitting
off its string helper still hit the checking limit.
