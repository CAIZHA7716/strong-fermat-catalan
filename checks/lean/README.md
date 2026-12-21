# Lean proofs for spectral heights and descent

These files accompany the conditional manuscript dated 21 December 2026. The Lean sources and build records are unchanged from 20 December 2026. The three source groups build locally, without the external Beal proof. The other directories contain reports or a separate optional adapter.

## What to read

| File | Result | Remaining input |
|---|---|---|
| `assembly/Classification.lean` | Definition of the ten triples, normalization by interchange of summands and the proposition `FC.Strong` | Its classification direction is a theorem goal. |
| `assembly/SieveDone.lean` | `SFC5.Sieve.finite` and `SFC5.Sieve.strong` | The former verifies the finite containment in the two quintic rectangles. The latter takes eight arguments, listed in Appendix C.2. |
| `cubic/Candidates.lean`, `cubic/Kernel/KernelCover.lean` | Finiteness and coverage of representatives | No certification of a program's stored catalogue follows automatically. |
| `cubic/Complete/Dispatch.lean`, `cubic/Complete/Results.lean` | Lattice certificate type and verified recovery | A packet must contain a valid basis, bounds, interval coverage and rational witnesses. |
| `applications/DirectionalRows.lean` | Covers directions by one residue or the extra projective point, fixes inverses and propagates the local rows | Uses the supplied factorization and hypotheses on the vector. |
| `applications/TwelveAssembly.lean` | `SFC12.tail_of_checks` | `Height12` and `Packets12`. Unit right sides are handled separately. |
| `applications/DyadicTwelve.lean`, `applications/TwelveCosts.lean` | `SFC12.height_of_costs`, `SFC12.tail_of_costs`, `SFC12.strong_of_costs` | The first takes `Costs12`. The second also takes `Packets12`. The third supplies this proof of the tail to the original classification implication. |
| `applications/MordellTail.lean`, `applications/MinimalTail.lean` | `SFC12.tail_iff_mordell`, `SFC12.tail_iff_reduced` and an explicit counterexample when support is dropped | The equivalences do not assume either classification. Their application in the forward direction requires the signed conclusion. |
| `applications/OrbitTwelve.lean` | `SFC12.Orbit.progression`, `SFC12.Orbit.unbounded` | The signed theorem and a sequence with given local depth and order properties. No construction of the local elliptic groups is included. |
| `applications/MordellComparisons.lean`, `applications/MordellDenominator.lean` | From two directional logarithmic estimates to integer upper bounds, then to the denominator and perfect-power exponent bounds | `SFC12.Denom.Comparisons` is an explicit input from Appendix A.6. This route has no dependence on the signed conclusion. |
| `applications/MinusTwo.lean` | The 20 exact rational recursions and the final implication for the coefficient −2 | `SixLoss`, the integer form of the canonical-height inequality, and an assumption identifying the small denominators. The group generator and the connection to the elliptic group law are on paper. |

For the original eight arguments see `verified/assembly/SieveDone.log`. Their names are `CubicRows`, `Tail`, `Mixed`, `NoSquare`, `Spectral 1`, `Spectral 2`, `Joint.Both` and `QuinticLift`. The new application replaces `Tail` by two explicit obligations. It takes nine arguments. These statements are implications in the kernel. No theorem here derives the full classification from the geometric hypothesis alone.

### The two remaining twelve-full obligations

1. `Costs12` gives the L36 comparison at a finite set of threshold values and the A18 comparison at the final threshold. The integer schedules are checked in Lean using `decide +kernel` and the real log bounds on 2. In the full checks package the program indexed as `audit/dyadic.py` calculates the rounded inputs and `audit_links.py` compares them to the 28 entries in the source. The local and archimedean inequalities that supply the inputs are on paper.
2. `Packets12` asks for an empty certified output for each allowed signed nonunit, decomposition, form passing the two congruence tests and active choice of directions. This quantifier is independent of any proposed solution. The stored large-search logs do not contain all those packets. Producing them and checking their coverage remains a distinct formalization problem.

See `verified/applications/TwelveAssembly.log` and `verified/applications/TwelveCosts.log` for the statements. The Lean proof that the dyadic schedules pass the integer checks has no axiom dependencies. The usual reports for the implications use only `propext`, `Classical.choice` and `Quot.sound`. These reports concern proof terms with the displayed hypotheses.

## Recompile

Use Lean 4.36.0 with an existing build of mathlib and its dependencies for this toolchain. The tested mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The argument to `--packages` is the parent directory of `mathlib`, `batteries`, `aesop`, `Qq` and the other dependency directories. It should contain `mathlib/.lake/build/lib/lean/Mathlib`. Install or build those dependencies separately. Neither the compiler nor those libraries are bundled. The launcher uses Python's standard library only.

Run in this directory with a new output directory. An absolute executable path can be supplied instead of `lean`.

```text
python -B -X utf8 compile.py --lean lean --packages /path/to/.lake/packages --output /path/to/new-result
```

The default compiles the three groups in order. To split the work, use `--part assembly`, then `--part cubic`, then `--part applications` with the same output path. Each group creates its own fresh subdirectory. The applications group checks the earlier build indexes and needs the earlier object files. Some diagnostic files have the same basename and are run as scripts, separately. Each group writes `build.txt` with source hashes and completion status and a separate log for each input. A full build reads 54, 105 and 10 files respectively. No network access or package installation is performed by this script.

## Provenance and boundaries

* `verified/` records builds of the sources included here. Each group contains its source index and selected logs. There are 651 printed lines of the form `depends on axioms`. This is a count of diagnostic lines, including repeated references. Some other declarations use no axioms.
* `archived/` contains earlier project diagnostics for comparison. Use `verified/` when checking this edition.
* The three source files listed in `excerpts.json` use contiguous declaration excerpts, with adjusted imports for the included development. The record gives the source hash, line interval and LF-normalized excerpt digest. The files checked here are identified by the hashes in the build indexes.
* `external/OpenAIBeal.lean` refers to the external OpenAI mathematics repository at the commit stated in the file. It is excluded from this build. Its integration requires a compatible environment with the solution module and all its imports. The companion includes the relevant upstream license text. The main implication keeps the no-square assertion as an input.
