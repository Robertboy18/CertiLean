**[Lean 4.37.0 toolchain coverage](https://robertboy18.github.io/CertiLean/progress.html)**

| Proof | What Lean checks | Where to look |
| --- | --- | --- |
| Level 1 · Optimized Lean → C | The C model can match each terminating optimized run. | The `refines` result or a theorem about a static value. |
| Level 2 · Lean source → C | Every execution on a represented input terminates and returns the Lean result. | [Source proofs](https://robertboy18.github.io/CertiLean/source.html) |
| Level 3 · Lean source → assembly | The assembly model returns the Lean result for the compiled entry. | [Selected calls](https://robertboy18.github.io/CertiLean/assembly.html) |

Level 1 covers **every optimized Lean body** in the toolchain report. Some proofs require agreement with separately compiled functions. External declarations have no Lean body to compile. [See which calls still need proofs](https://robertboy18.github.io/CertiLean/externals.html).

Across all installed modules, **99.00%** of compilation targets have a proof. **57.84%** are green. Green allows explicit conditions on memory, inputs, callbacks and runtime behavior. The proof levels overlap. [See the counts and conditions](https://robertboy18.github.io/CertiLean/progress.html).

| Library | Modules | Entries | With a proof | Level 1 | Level 2 | Green | Blocked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | 678 | 7,927 | 7,730 | 7,453 | 1,701 | 7,729 | 197 |
| Std | 504 | 7,411 | 7,309 | 7,309 | 1,701 | 7,300 | 102 |
| Lean | 1,302 | 34,050 | 33,814 | 33,813 | 6,387 | 13,791 | 236 |
| Lake | 166 | 4,121 | 4,120 | 4,120 | 527 | 2,139 | 1 |
| Tools | 7 | 86 | 86 | 86 | 5 | 43 | 0 |
| All | 2,657 | 53,595 | 53,059 | 52,781 | 10,321 | 31,002 | 536 |

Each module comes from the installed toolchain. Tools includes the standalone drivers and exporters. Each entry has a compilation target. The two proof columns overlap. 278 source proofs have no separate Level 1 theorem. Of the 10,321 source proofs, 2,604 apply at every runtime interface. The others name a runtime in their statements.

### Lean bodies and external calls

Level 1 covers 52,560 of 52,560 Lean bodies. 8,659 require agreement with separately compiled operations. Those proofs check the caller and list which imports must supply an implementation. External calls stay in the overall totals. [Inspect the 536 external declarations without proofs](https://robertboy18.github.io/CertiLean/externals.html).

| Library | Lean bodies | Level 1 proofs | Require imports | External symbols | With proofs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Init | 7,251 | 7,251 | 0 | 676 | 479 |
| Std | 7,309 | 7,309 | 0 | 102 | 0 |
| Lean | 33,794 | 33,794 | 8,386 | 256 | 20 |
| Lake | 4,120 | 4,120 | 249 | 1 | 0 |
| Tools | 86 | 86 | 24 | 0 | 0 |
| All | 52,560 | 52,560 | 8,659 | 1,035 | 499 |

The reports also list 16,622 names with no separate code to check. They are searchable and excluded from the entry counts.

| Verdict | Entries | What it requires |
| --- | ---: | --- |
| Green | 31,002 | The conditions of the reported theorem |
| Initializers | 79 | Initialization must finish |
| Assumed | 9 | One or more registered assumptions |
| Conditional | 21,969 | Additional premises or an unclassified claim |
| Blocked | 536 | A proof is missing |

Among green results, 19,888 have extra memory conditions and 8,387 require caller-supplied callbacks to run correctly. Both apply to 8,289. Neither flag appears on 11,016. Check input domains and runtime requirements separately.

[Measured source](https://github.com/Robertboy18/CertiLean/tree/20654aeb26f245364ce8ea33295f92ad7b4aed5f) · [Download the table](https://robertboy18.github.io/CertiLean/census.tsv)
