# How to check the 21 December manuscript

[Overview](README.md) · [Paper](paper/ATG-Fermat-Hexagon-20261221.pdf) · [Reading guide in Chinese](paper/ATG-Fermat-Hexagon-20261221-guide.zh-CN.md) · [Release](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/2026-12-21)

For this manuscript use `paper/` and `checks/`. The older `review/` tree is retained for readers following links to [the first public manuscript](https://github.com/CAIZHA7716/strong-fermat-catalan/tree/draft-5).

## Choose a starting point

| Question | Paper | Evidence and remaining work |
| --- | --- | --- |
| Does the spectral input supply the local data used together? | Sections 2–3 | Read Hypothesis 2.1 and Proposition 2.2, including the order of choices of field, local data, marks and frequencies. Checking the arithmetic does not settle this step. |
| What gives the twelve-full list? | Sections 4–6 | Check the L36 and A18 estimates, the cubic representatives including the case of zero leading coefficient, and the coverage of the lattices. Sections 6.2 and 6.5 are specific to eleven. |
| What else does the classification require? | Sections 1, 7–14 and Appendix C | The Beal input, the modular argument at seven, the descents and the other finite checks. The hypotheses of each statement are given separately. |
| Which applications follow from the signed classification? | Sections 6.7–6.8 and Appendix A.6–A.8 | The support-restricted assertion for powerful denominators and the progression argument use Theorem B. The general bounds, the calculation for $D=-2$ and the primitive-divisor estimate use separate comparisons. |
| What has been formalized? | Appendix C.2 | Read the hypotheses in the [Lean guide](checks/lean/README.md) and the printed types in [TwelveCosts.log](checks/lean/verified/applications/TwelveCosts.log). |

## Reproduce the short checks

From the repository root with CPython 3.10 or later and assertions enabled, run

~~~sh
python -B -X utf8 checks/replay.py
~~~

This command uses the standard library. It checks [the companion manifest](checks/SHA256SUMS), compares the tables and saved records, and runs [short examples](checks/examples.py). The examples include the first pair of costs, two cubic witnesses and the three index-243 lattices for one form at $N=-3^{13}$.

For [Table 3](checks/cells12.py) run `python -B -X utf8 checks/cells12.py`. It checks rational enclosures from the stated local inputs for the 35 cases and their 28 schedules. The six zero-weight contributions at two in Section 4.4 give $6G_2(0,0)=69/269$. For the [comparison count](CHANGELOG.md) in Section 6.3 run `python -B -X utf8 checks/replay.py pre12`. This group takes longer and has additional requirements. A matching checksum establishes file identity. It cannot justify a mathematical exclusion.

To repeat numerical estimates, use `python -B -X utf8 checks/replay.py heights`. The [group reference](checks/README.md) gives the dependencies and exact scope of the other commands, including the Windows, PARI/GP and NumPy requirements. In the standalone review ZIP use the same commands from the directory containing `checks/`.

## Check the computational scope

The [rebuild report](paper/ATG-Fermat-Hexagon-20261221-rebuild.json) records the checked files, the PDF comparison, the groups run and the scope of the archived Lean reports. The [review ZIP](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/download/2026-12-21/ATG-Fermat-Hexagon-20261221-review.zip) includes 67 saved outputs under `replayed/`. These come from an earlier build on the same date with the same grouped programs and arithmetic data. The groups were `sample heights small seven gp pre11 catalogue pre12 blocks11 even`. The final revision repeated the manifest check, examples and Table 3 calculation. The Table 3 output matched byte for byte.

- **Eleven.** The release run checked initial counts, the 416 retained binary files and the ledger of 10,326 blocks. The short run caps the first coefficient at 2,000. Rebuilding the discarded forms and all lattice searches requires `full11`. Download [the separate block archive](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/download/2026-12-21/ATG-Fermat-Hexagon-20261221-blocks11.zip) only for `blocks11`.
- **Twelve-full values.** Two programs counted 94,863,023 positive twelve-full integers below $2^{222}$, including 1. With separate cutoffs the release run checked the total of 4,043,640 magnitudes, the aggregate count of 37,794,395 lattices and two prefixes of 100 inputs. The two searches use different orderings and share some arithmetic. Use `full12` to rerun both searches.
- **Large searches.** The complete runs at eleven and twelve are represented by archived records in this edition. Neither `full11` nor `full12` was part of the release rebuild.
- **Lean.** This release compared sources and reports to the earlier builds byte for byte without recompiling Lean. The three groups comprise 54, 105 and 10 sources and diagnostic files. The [optional adapter](checks/lean/external/OpenAIBeal.lean) was excluded. The kernel checks conditional implications. For the signed twelve-full result it still needs the estimates `Costs12` and the certificate family `Packets12`.

## Rebuild the document

The [standalone source](paper/ATG-Fermat-Hexagon-20261221.tex) and [checks/paper.tex](checks/paper.tex) are identical. Run pdfLaTeX three times in a writable copy of the source directory, using the following command on each pass.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode ATG-Fermat-Hexagon-20261221.tex
~~~

The PDF has 95 pages. The rebuild compares layout text, internal destinations, external targets and page renderings at 120 dpi. Metadata can change the binary digest across builds. The [release checksums](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/download/2026-12-21/ATG-Fermat-Hexagon-20261221-SHA256.txt) identify the distributed files. The [repository manifest](SHA256SUMS) covers the tracked files other than itself.

For corrections, please identify the manuscript date, page and statement or command. For a computational discrepancy, include the program version and the first differing output.
