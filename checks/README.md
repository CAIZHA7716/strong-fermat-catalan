# Spectral heights and descent for the strong Fermat–Catalan conjecture

Companion to the manuscript dated 20 December 2026. The source in `paper.tex` belongs to the same edition. Filenames under `work/` use UTF-8. Use a short extraction path and keep each directory intact. Commands below are run from the directory containing this file.

## Decide what to verify

* **The conditional proof.** Read the statements on page 1, the hypotheses in Sections 1 and 2 and the limitations in Appendix C. The geometry, many local estimates, the applications of external results and the interpretation of the exhaustive searches need mathematical review.
* **The signed twelve-full theorem.** Read Sections 4–6, including the shorter argument in Section 5.5. Use the height checks and both inputs to the search, then a full recovery. The group `sample` is useful to check the environment. It has no exhaustiveness implication. The files in `lean/applications` state precisely which parts remain as parameters to the formal proof.
* **Consequences and extensions.** Sections 6.7 and 6.8 use the signed theorem. Appendix A.6–A.8 uses different comparisons and has no dependence on the large cubic searches. The three small programs for these sections are listed below.
* **The complete classification.** In addition to the signed theorem this needs the other branches of Section 1.2. Appendix B is needed for the general eight-full bound. The special exponents in the classification have an argument that avoids that extra comparison.
* **Formal proofs.** See [the Lean guide](lean/README.md). Recompilation is a separate operation. The ordinary consistency check only reads the archived reports.

## First checks

Use CPython with assertions enabled. Unset `PYTHONOPTIMIZE` and do not use `-O`. No network operation is required by the checkers. The default commands take no large-search arguments.

```text
python -B -X utf8 examples.py
python -B -X utf8 replay.py
```

The first runs short examples including a local gain, the two height starts, a count before the second comparison at eleven, and two explicit cubic witnesses. The second checks the file list in `SHA256SUMS`, runs `audit_links.py`, and runs the examples. Among its tests are the 65 unmerged height cases, the 28 schedules matched to the two Lean cutoff columns, the 416 files and 10,326 block indices in the eleven ledger, the two saved twelve-full runs, the ten distinct positive equalities and their match with the formal statement. It also checks build indexes and the selected axiom reports. For the signed results it uses the symbolic exclusions and recovery rules in the paper, including the zero projections at nine and the exceptional fifth powers.

The hashes establish consistency with this copy of the data. In particular a manifest or a digest of retained forms cannot certify the earlier discards. The default operation reads the stored records of the large searches.

## Repeating calculations

The test environment used 64-bit CPython 3.12.14, NumPy 2.3.5, PowerShell 7.7.0 with its C# compiler, and PARI/GP 2.19.1 on little-endian Windows. The first two commands above need only the standard library. Use the tested environment for the full set of groups. The supplied launcher accepts `--gp` and `--pwsh` with an executable path when the command is outside PATH. An already built Lean environment is required only for formal proofs. No packages, compiled Lean libraries, private tool settings or external theorem sources are installed by the launcher.

The optional argument `--results PATH` saves program output to a new directory. Each call to `replay.py` first checks the manifest and works on a new temporary copy of the programs and data. The copy is discarded after the call. The results directory contains console output. Keep it outside the extracted source tree. Sample invocations follow.

```text
python -B -X utf8 replay.py heights small --results ../numerical
python -B -X utf8 replay.py seven gp --results ../curves
python -B -X utf8 replay.py pre11 catalogue pre12 --results ../catalogues
python -B -X utf8 replay.py sample --results ../short-runs
python -B -X utf8 replay.py even --results ../projections
python -B -X utf8 replay.py blocks11 --data11 ../../ATG-Fermat-20261220-blocks11.zip --results ../retained
```

Adjust the relative path to the separate block archive to match its location. The other groups do not require this archive. Each script name below with an alias in front is relative to the path recorded for that alias in `paths.json`. For example `twelve/height.py` refers to the file `height.py` in the directory indexed by `twelve`. The term “audit” designates another calculation in the same project.

| Group | What runs | Limits of the comparison |
|---|---|---|
| `heights` | Affine minima, identities and expansions, six-full exclusions, height tables, dyadic costs, eleven rational-root calculation, remaining square signatures and the applications | Local order and chart estimates are mathematical inputs. Two implementations check the main numerical comparisons. Some use common data. |
| `small` | Extra test for general eight-full values, nine, rational and quintic descents, terminal even recovery and the remaining square signatures | The even part here consumes a stored projection list. |
| `seven` | Reference data, Hecke polynomial, twists, syzygies, local estimates, arc subdivision and all supplied arc certificates | Verifies certificates in place of repeating basis selection. The moduli and level-lowering arguments are on paper. |
| `gp` | Conductors, isogeny calculations and polynomial identities for the four general maps | Three PARI/GP runs. |
| `project` | Builds the 29 cases at eight and ten, regenerates the modular tests, scans and recovers the signed list | Uses the coordinate bounds of Section 7. |
| `even` | All of `project`, then the second scan | The two runs share the coordinate bounds. The second run uses different projections where possible. |
| `pre11` | Initial progressions and aggregate counts at eleven | Does not reconstruct every discarded form. |
| `blocks11` | Checks all 416 retained files from the optional archive, the ledger, the saved output intervals and the count of local rows at three | Rehashes the forms. It does not repeat recovery on every lattice or justify the earlier discards. |
| `catalogue` | Checks the required twelve-full prefix and the larger stored catalogue by distinct methods | The zero leading coefficient is supplied by separate formulas. |
| `pre12` | Sizes, polynomial and fraction tests, two enumerations of absolute values, and an aggregate comparison through the number of lattices | Stops before searching the individual lattices. |
| `sample` | Eleven up to 2,000 and the first 100 inputs of each twelve-full method | Exercises five short runs. The two twelve-full orderings differ. |
| `full11` | Rebuilds the initial progressions, runs all the early discards, reconstructs retained files and repeats lattice recovery | New label and two workers. No retained binary archive needed. |
| `full12` | Runs both lattice searches on the twelve-full input | Compare (4,043,640) absolute values, (37,794,395) lattices and the recovered triples. The two programs share the reduced-form catalogue and parts of polynomial arithmetic. |

The optional complete lattice runs are explicit, separate commands. They can take much longer than the consistency audit. Run `heights`, `pre11`, `catalogue` and `pre12` as appropriate to check the earlier inputs as well.

```text
python -B -X utf8 replay.py full11 --results ../fresh-eleven
python -B -X utf8 replay.py full12 --results ../fresh-twelve
```

In the archived runs the outer loop for eleven used five workers and reported 1,223.77 seconds. The four partial recovery logs do not establish disjoint intervals of wall time. The output contains 630,879,669 bytes in 416 separate files, stored in a 220,487,531-byte archive. Allow additional temporary space for the programs, logs and working files. The path and continued-fraction searches at twelve reported 347.86 and 871.5 seconds respectively. The second scan at eight and ten reported 206.33 seconds. These are observations, with no guarantee of the same run time elsewhere. Peak memory was not recorded.

The launcher compares output with the stored text after the normalizations in `normalize`. Depending on the program, it removes time and progress fields or retains summary rows. It checks the actual projection list and binary modular table in `project`. For the four-map GP diagnostic it compares the displayed rational data and the first 32 fractional digits. Decisions on the numerical bounds use verified rational enclosures in Python. The final 11 and 12 results include duplicate witnesses, which represent the same signed triple. The ledger at eleven gives a partition of the saved work. It is possible for a change that affects the mathematics to leave an aggregate count unchanged.

## Following one argument

* **Height.** Compare `eleven/limits.py` and `twelve/height.py` with `audit/rows.py`. The first-entry example is in `examples.py`. The shorter argument uses `audit/dyadic.py` and `lean/applications/DyadicTwelve.lean` with `TwelveCosts.lean`. The former program calculates the costs from the same local inputs. The Lean files verify the implications from the cost inequalities.
* **Cubic descent.** Compare `prefix/check.py`, `catalogue/audit.py`, `twelve/shells.py`, `twelve/cross.py`, `twelve/alternative.py` and `twelve/search.py`. At eleven see `eleven/FiberCount.cs`, `eleven/Shorter.cs`, `steps/Steps.cs` and `eleven/verify_rows.py`. Both the order of the filters and the integer ranges matter.
* **Arcs.** `arcs/example.py` follows an actual interval of the sixth model. See `arcs/certify.py` for coverage and point tests.
* **Denominators.** `general/mordell.py` treats the two logarithmic estimates, `general/minus_two.py` checks the twenty multiples, and `general/primitive.py` tests the degree-eighteen identity, gains and strict limiting margins. Its short lcm example is illustrative. Siegel's theorem and the formal group argument are separate mathematical inputs.

## Typesetting

From a writable copy of the source use pdfLaTeX three times. The tested distribution was TeX Live 2024. No auxiliary source files or shell escape are required.

```text
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

Metadata and the job name may change the PDF bytes between builds. Compare the text, mathematical content, pagination and links. The dated manifest identifies the particular delivered PDF.
