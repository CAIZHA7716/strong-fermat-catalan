# Revision history

[Overview](README.md) · [Review guide](REVIEW.md)

These are manuscript revision dates. The draft numbers describe the research notes and do not establish a date of public priority.

## [21 December 2026](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/2026-12-21)

The manuscript now carries the byline Hao Lu. Its abstract distinguishes the signed twelve-full theorem and its assumptions from the additional inputs for the ten triples. The statements of Theorems A, B and C are unchanged.

### Correction to the comparison count

The [20 December manuscript](https://github.com/CAIZHA7716/strong-fermat-catalan/blob/2026-12-20/paper/ATG-Fermat-20261220.pdf) reported 94,852,618 positive twelve-full integers below $2^{222}$ in the abstract and Sections 1 and 6.3. The correct count is **94,863,023**, including 1. The earlier loop omitted 10,405 values. The next prime may occur to order twelve even when the current prime occurs to higher order. The corrected least-prime calculation and a separate sum over residual exponents agree. The [verification instructions](REVIEW.md) give the command and the scope of the check.

The actual search uses separate cutoffs for orders at two and three. Its two generators both included $5^{81}7^{12}$, the only omitted value satisfying those cutoffs. Replaying that branch found no additional solution. The search still covers **4,043,640** positive magnitudes before choosing signs.

### Proof and reproducibility

- Proposition 2.2 addresses auxiliary choices in the local estimates. Section 4.4 now displays the contribution from six marks of weight zero at two, already included in Table 3.
- Section 6.4 gives a lattice basis test. The [short examples](checks/examples.py) include comparisons against explicit congruences on one form with zero leading coefficient.
- The [Table 3 check](checks/cells12.py) works from the stated local estimates. The [release report](paper/ATG-Fermat-Hexagon-20261221-rebuild.json) describes the numerical checks, archived searches and Lean inputs.

## [20 December 2026](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/2026-12-20)

*Spectral heights and descent for the strong Fermat–Catalan conjecture* is the second public manuscript. Its date identifies the text. The repository uses a date tag for this release.

- Treats all seven small signatures without using the corresponding final classifications. The treatment of seven still uses modular inputs.
- Uses a signed classification for twelve-full values of $a^2+b^3$ to cover every exponent from 12 onward. The orders may vary independently.
- Gives the uniform bound $2^{7713}R^{397}$ in Theorem C and separates the more specialized bounds used in the searches.
- Compares the direct denominator and non-Wieferich consequences with earlier work. Appendix A.6–A.8 uses additional spectral estimates.
- Provides new checks, selected Lean proofs and a description of which arguments and full searches remain outside the kernel. The [20 December verification guide](https://github.com/CAIZHA7716/strong-fermat-catalan/blob/2026-12-20/REVIEW.md) distinguishes archived calculations from release reruns.

The [20 December source tree](https://github.com/CAIZHA7716/strong-fermat-catalan/tree/2026-12-20) preserves the paper and verification programs for that edition. The [first public snapshot](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/draft-5) retains its tag, files and old terminology. Its `review/` directory is preserved for existing links. The earlier draft numbers below refer to local revisions leading to that publication.

## Draft 5 · 17 December 2026

- Added a link on the title page to the README for this version so that a copy of the PDF can be traced to its source, verification files and project credits.
- Identified the project initiator in both READMEs. The paper has no personal byline.
- The mathematical text, Lean sources and calculation programs are unchanged from draft 4.

## Draft 4 · 16 December 2026

- Restated the hyperbolic restriction in the abstract's multiplicity bound, so the statement can be cited on its own.
- Identified the exact premises of the Lean implication for the seven-case proof. The alternative argument retains four additional Lean parameters.
- Pointed the two numerical scripts to the relevant paper sections. The Lean sources and arithmetic algorithms are unchanged from draft 3.

## Draft 3 · 16 December 2026

- Integrated the classification, the uniform multiplicity bound and the two finite descents in one 34-page manuscript.
- Corrected the treatment of exceptional primes of order three in the proof of the uniform bound. The allowance below 1018 covers these primes as well. See page 23.
- Made the integral flag condition and the common local realization explicit. Expanded the reduction of the small signatures, the trace cutoffs and the comparison with earlier announcements.
- Added the transitive source dependencies, adaptation manifest, replay scripts and theorem reports for independent checks.

## Earlier drafts · 15–16 December 2026

The initial calculations concerned height bounds for signatures with a square. The second draft developed the common trace input and the bounded fifth-power descent. This repository packages the current draft and its matching verification files.
