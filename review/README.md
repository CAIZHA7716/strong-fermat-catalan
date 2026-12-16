# A conditional proof of the strong Fermat–Catalan conjecture

This is a review copy. It contains the full dependency closure for the three entry modules described in Section 13, the paper source and the auxiliary computations. It makes no priority claim. A successful replay verifies the stated implications, with parameters retained.

## Where to start

1. See the manuscript for the exact ten triples, the statement of the uniform bound, and the two routes to the classification. The input called G includes a common realization of all local column data and a single-mark global comparison. Its existence is external. See formal/SignedApplication.lean, ATGLocalPresentation.lean, ATGLocalPeriod.lean, ATGLocalKernel.lean, ATGLocalMoves.lean and ATGGlobalSupport.lean. The letters in the paper represent mathematical premises, not Lean axioms.
2. Read evidence/OpenAIFifth.log and evidence/OpenAIDenseFinal.log. The bounded descent FCBridge.Dense.short is independent of the geometric input. The fifth-power criterion, trichotomy and family take G. The five modified Edwards files in bridge retain their source and change notices. This part does not import the Beal theorem.
3. Read evidence/OpenAIUniform.log with formal/SmallSignatures.lean, SmallLiterature.lean and LiteratureFNS.lean. FC.strong_common uses G, seven restricted rows and one trace implication starting at 13. FC.strong_literature uses the stronger signed rows. These two statements use 27 native decisions and therefore trust compiled evaluation in addition to the Lean kernel. FC.strong_restricted is a separate two-branch variant at 13. No final classification from a competing manuscript is used.
4. Read evidence/OpenAIReview.log. FC.strong_via_descent uses G, the common trace implication, five signed signature results and four additional arguments defined in formal/CampanaRows.lean. Its 28 native decisions consist of the 27 common ones plus FC.Tenth.runs. Sections 10–12 supply paper arguments and exact calculations for the four additional arguments. They remain parameters in Lean. FC.Campana.Inputs.uniform and Inputs.signed similarly take two comparisons. Read their types before interpreting the axiom reports.
5. The sample outputs in evidence are for inspection. File hashes check consistency with the included inventory. Compare the whole archive with a digest obtained separately for authenticity.

## Reproduce the computations

Use an empty directory with a short path. Run from the extracted root with Python 3.10 or later, standard library only, with assertions enabled.

~~~text
python -B -X utf8 replay_paper.py
python -B -X utf8 replay_paper.py --calculations
~~~

The first command checks the file inventory, import graph, all source transformations and stored dependency reports. The second also runs review_checks.py, including the complete searches. For a faster trial, python -B -X utf8 review_checks.py --quick skips the full 768-bit run. Neither command builds Lean. The source inventory comprises 632 local modules, 924 upstream modules and 10 bridge modules.

- The tables of 27 forms are those of Freitas and Stoll, arXiv 2506.10667, Theorem 2.1 and Table 3. Check edwards12.dat against the publication when reviewing the coverage input. The scripts construct the forms and verify their identities, not the parametrization theorem.
- check_powerful_fifth.py at 288 bits gives 33,264 tests and no nonunit powerful last base. The Lean proof uses a different search. sixty-edwards.py at 768 bits uses interval bounds on two projective charts and bit sets. The full run recomputes all 926 interval leaves, the 413 survivors, 23 exact squares and sole primitive triple (3,-2,1) in signed coordinates. The test at radius 18 checks the bit mechanism against uncompressed enumeration.
- equal-fifths.py performs height descent in reverse with exact fractions. review_checks.py also compares every stage with addition of (1,4) on the cubic, including all 124 final coordinates. The predecessor lemma in the paper supplies completeness.
- sixty-check.py and campana-check.py check polynomial identities, resultants and inequalities using rational logarithm bounds. review_checks.py includes further calculations for Sections 7–8 and the exceptional-prime allowances in Section 10. These tests rely on the local derivations in the text. Floating-point conversions in display output are cosmetic.

## Rebuild the Lean proofs

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. If preparing a new environment, install the pinned Lean toolchain and run lake update and lake exe cache get from the extracted root. These setup commands may use the network. Alternatively use an existing compiled package directory at the pinned revision. The replay program itself works offline.

~~~text
python -B -X utf8 replay_paper.py --rebuild --packages .lake/packages --out replay --jobs 1
~~~

Set --lean to the absolute path to a matching compiler if necessary. Choose an empty output directory and allow substantial time and memory. Use --resume only with a trusted previous build of your own, after a failed or interrupted run. The build uses formal/verify.py for the local sources, bridge/replay_bundle.py for the port and bridge/replay_uniform.py for the final implications. It compares all reported axiom lists with evidence/module_reports.json. Fresh type and dependency reports will appear under replay/result/logs. A module with no printed axiom list contributes an empty dictionary. The final theorems are always checked separately. Native computation is used only as recorded for the target theorems.

The unchanged upstream sources come from https://github.com/openai/math at d8a83e95f2784780115951f4e26343f0de305676 under the included Apache 2.0 license. The upstream Lean version was 4.34.1. The compatibility changes for 4.36.0 are listed with the original and adapted file hashes in bridge/number-theory-4.36.json. No compiled proof objects, Lean binaries or Mathlib distribution are included.

Run pdflatex on the manuscript three times to resolve all references. The typeset document uses standard TeX Live packages and has a self-contained bibliography.
