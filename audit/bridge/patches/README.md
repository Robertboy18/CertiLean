# Patches to rocq-lean-import

Applied with `git am`, in order, on top of rocq-lean-import commit
2d28bbe80e7361bf3ac54f5ef099207fc61ce837 (https://github.com/rocq-community/rocq-lean-import). That
commit targets Rocq master: it uses two Rocq 9.3 APIs (`0001`, `0002`) and two changes of milestone
9.4+rc1 that 9.3.0 also lacks (`0003`, `0004`). With the patches the plugin builds against Rocq 9.2.0
(the Rocq of CompCert 3.18) and imports Lean 4.35 exports. lean4export is used unpatched at tag v4.35.0
(5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe).

- `0001`: reverts upstream 50802fbc "Adapt to rocq-prover/rocq#21531 (stricter type-in-type)", a Rocq
  9.3 API that Rocq 9.2 lacks.
- `0002`: reverts upstream b22841b6 "Adapt to rocq-prover/rocq#21767 (qglobal is not qvar)", likewise.
- `0003`: defines `Summary.Ref` over 9.2's `Summary.ref`. `Summary.Ref` came with rocq#22372, of
  milestone 9.4+rc1, so Rocq 9.2 and 9.3.0 lack it.
- `0004`: reverts upstream fdc36d6c "Adapt to rocq-prover/rocq#22516.", also of milestone 9.4+rc1.
- `0005`: nested inductives (e.g. `inductive Rose | node : List Rose → Rose`, and the
  `Lean.Syntax`/`Lean.Name` family): the recursors are built from the types of the exported recursors
  as fixpoints with inner fixpoints for the nested occurrences; upstream raised an anomaly.
- `0006`: the Lean 4.35 prelude: `UInt32` (a structure over `BitVec 32`) and `Char` are imported as
  exported instead of predeclared, and string literals are expanded through `String.ofList`.
- `0007`: Error Mode "Skip" restores the opaque proof table (`Opaques.Summary`) together with the other
  summaries after a failed entry; upstream kept the stale table, and the next opaque declaration hit
  the anomaly of `opaques.ml`.
- `0008`: mutual inductive groups (one Rocq mutual inductive; a squashed Prop group gets Indrec's mutual
  SProp schemes); recursors sorted by the motive they eliminate into (lean4export lists them in
  `NameSet` order, which compares hashes first); nested recursors through a primitive record such as
  `Array` (a plain function instead of a fixpoint, which Rocq allows only over `Finite` types);
  `Lean Line Timeout` also bounds the kernel check of an entry and is reported as an error, not an
  anomaly; a precise field-count error.
- `0009`: checked replacements. A Rocq constant registered as `lean.<name>.checked` replaces the
  exported definition `<name>` only if the exported type and body are convertible to the constant's
  type and value (`Conversion.conv`); otherwise the entry fails. Conversion ignores SProp arguments,
  so a replacement may prove a propositional argument differently (`../rocq/CharOfNatAux.v`,
  `DenoteToNormPoly.v`, `MulAddDiv.v`, `RuntimeLimitsLean64.v`; tests in `../rocq/Checked.v`). Only a
  declaration without universe parameters can be replaced. Upstream's predeclared constants
  (`lean.<name>` without `.checked`) are used without a check.
- `0010`: mutual inductives in `Type` (fixes `0005` and `0008`): the recursors of the members of a
  mutual block are declared as one mutual fixpoint, so that the iota rule of one member's recursor at a
  field of another member's type gives that member's global recursor. Without it, each was a separate
  fixpoint with inner copies of the others, which Rocq's kernel does not identify with the global ones;
  at `Lean.Compiler.LCNF.Code` the `sizeOf` equations and `Code.brecOn.go` failed (reproducer
  `../lcnf/run.sh control`). The auxiliary recursors of nested occurrences (e.g. `Array Alt`) keep their
  own fixpoints and call the block's recursors.
- `0011`: checked replacements of universe-polymorphic declarations (lifts the restriction of `0009`).
  The registered constant must be universe-polymorphic with exactly the universe variables of the
  instance the import declares (the Lean universes not mapped to SProp, in order, then one per
  algebraic universe), and no sort variables; its type and value are instantiated at those levels and
  compared as in `0009`. Each instance is a separate registration (`lean.<name>.checked` for instance 0,
  `lean.<name>_inst<i>.checked` for instance `i`). Used for the `_sparseCasesOn` definitions that
  `../roots/gen_sparse.py poly` writes from the export, whose exported `else` proofs evaluate
  `Nat.hasNotBit` at large literals; the replacements prove the same statements from Lean's `Nat`
  lemmas (`../roots/RootBits.v`).
- `0012`: mutual inductives in `Type` with indices. Without it, such a group stopped with "Mutual group
  not supported". For a group without universe parameters of its own, the recursors of the members are
  Rocq's mutual induction schemes with the induction hypotheses after the fields, as for a group in
  Prop, with the motive at the recursor's universe at instance `2i` and in SProp at instance `2i+1`.
  Each recursor is declared with the translated exported recursor type, so Rocq's kernel checks the
  scheme against Lean's recursor. A group with universe parameters stops with "Mutual group in Type
  with indices and universe parameters not supported".
- `0013`: Required libraries. Every `Lean Import` saves the plugin's maps (`declared`, `entries`,
  `squash_info`, `height_cache`, `sets`) in its library. When the library is Required, the saved maps
  are merged into the current ones (upstream overwrote them, so of two libraries imported on top of a
  common one only the one loaded last counted). A name that both bind keeps its binding; a Lean name at
  an instance that the two bind to different Rocq constants is an error that names both constants. An
  import that raises restores the state it started from. Limit: an instance that the import declares
  lazily is a new constant in each library that declares it, so anything two libraries share must be
  declared in their common base library.
- `0014`: eliminators of non-recursive inductives. When no constructor argument mentions the inductive
  (every structure and enumeration), `lean_scheme` calls `Indrec.build_case_analysis_scheme` instead
  of `Indrec.build_induction_scheme`. For such a type the two give the same term (no induction
  hypothesis, no fixpoint, the same elimination check); the case-analysis path skips the eta-expansion
  of nested instantiations at every constructor argument, which was slow on large nested types.
- `0015`: the type of a one-packet eliminator is compared with the exported recursor type. Before the
  eliminator is registered as the Lean recursor, the exported recursor type is translated at the
  recursor's instance and the kernel's conversion must accept it against the declared eliminator's
  type; anything else is an error that names the eliminator, the recursor and the instance. In Error
  Mode "Skip" the eliminator stays declared and is not registered, and the skip line gives the reason.
  An NDJSON inductive record with an empty `recs` array, which lean4export does not write, is a parse
  error. The text format exports no recursor, so its eliminators are registered unchecked.
- `0016`: the "Failed with" message of a failing entry prints its body and its type only when each has
  at most 10000 nodes; a larger one is printed as "(a body of more than 10000 nodes, not printed)" or
  "(a type of more than 10000 nodes, not printed)". The print runs after a Line Timeout has fired and
  could take much longer than the timeout. The error and its handling in each Error Mode are unchanged.

Patches `0014` to `0016` add no axiom and no entry to `../compose/trusted-assumptions.txt`.

Universes: `0001` sets `check_universes = false` where upstream set `check_eliminations = false`, in
`with_unsafe_univs`, around declaring each Prop inductive that Rocq would squash and Lean does not. On
Rocq 9.2 that flag turns off universe checking while the inductive is declared, so `Print Assumptions`
reports an unsafe universe hierarchy for it and its constructors; `../compose/trusted-assumptions.txt`
lists the ones the checks accept. Every other entry, eliminators and definitions included, is checked
with universes.
