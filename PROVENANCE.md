# Sources, authorship and limits of verification

[Overview](README.md) · [Manuscript](paper/ATG-Fermat-Hexagon-20261221.pdf) · [Verification guide](REVIEW.md) · [Revision history](CHANGELOG.md)

## Project and authorship

Hao Lu initiated the project and directed the investigation of arithmetic tensor geometry and uniform descent. The earlier releases credit the project initiator as Caizha. The 21 December manuscript carries the byline Hao Lu.

OpenAI Codex contributed extensively to the mathematics, literature search, software, numerical checks and Lean proofs, and drafted most of the manuscript text. Other AI-assisted readings informed the research direction and presentation. The author followed the research strategy and reported results without independently verifying the proofs or rerunning the computations. See page 94 for the contribution statement.

The manuscript is a conditional argument offered for independent review. The project has not obtained an independent referee report. Repeated computations within the project are internal checks. Publication implies no endorsement by the authors of the cited work or by any organization. We make no priority claim for the ten triples.

## External mathematical inputs

- The starting comparison is Hypothesis 2.1. The derivation in Proposition 2.2 uses [Absolute spectral height inequalities on the projective line, Theorem 3.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1580-L1595), its local setup and the period-ring facts specified in the text. We take the cited results as hypotheses.
- For the branch in which all three given exponents are at least three, Theorem A uses the stated conclusion of [Beal's conjecture and primes of order three, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L115-L121). Theorem B does not need it.
- The argument at seven uses modularity, level lowering, modular symbols and the theory of twists of the Klein quartic. See Sections 1.1 and 11–12 and the original references there, including [Poonen, Schaefer and Stoll](https://math.mit.edu/~poonen/papers/pss.pdf). The seven small-signature arguments use no theorem giving the complete list of solutions for that signature.
- [Hotta](https://hexagonmath.org/2612.02415v1) announces the strong Fermat–Catalan classification. [Pineda Montoya](https://hexagonmath.org/2612.02710v1) treats height bounds for $n$-full values starting at 13 and gives a perfect-power classification starting at exponent 14. The paper explains the overlap with these and other arguments in Section 1.3.

## Applications in context

The denominator equivalence in Section 6.7 has a support restriction. [Kühn and Müller](https://www.math.uni-hamburg.de/home/js.mueller/abc-elliptic.pdf) prove finiteness on a fixed curve under uniform $abc$. Their height inequalities also imply that each sufficiently large multiple has a denominator prime of order one outside any fixed finite set. For squarefree $|D|>1$, Section 6.8 specifies progressions on which the respective conclusions hold starting at $|D|$ and $D^2$.

The infinitude argument there is qualitative. For quantitative results see [Silverman](https://doi.org/10.1016/0022-314X%2888%2990019-4), Kühn and Müller, and [Pineda Montoya, Theorem 1.1](https://hexagonmath.org/pdf/2612.02755v1#page=2). For primitive primes of multiplicity one compare [Bhakta, Section 5](https://arxiv.org/pdf/2002.11941#page=13) and [Pineda Montoya, proof of Theorem 6.2](https://hexagonmath.org/pdf/2612.02755v1#page=11). The various $abc$ statements enter the comparisons with the literature. The manuscript lists its own assumptions separately.

## Code and prior releases

The [Lean guide](checks/lean/README.md) describes this edition's build, selected reports, project excerpts and [optional external Beal adapter](checks/lean/external/OpenAIBeal.lean). The latter refers to [OpenAI's mathematics repository](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) at the stated commit. Its [upstream license](checks/lean/external/LICENSE.openai-math) is included. The builds used separately installed Lean and Mathlib. The 21 December release includes the archived builds and their reports. The scope of the new checks is recorded in the [verification guide](REVIEW.md).

The `review/` directory retains the first public release unchanged, including its [upstream license](review/LICENSE.openai-math). The [earlier provenance statement](https://github.com/CAIZHA7716/strong-fermat-catalan/blob/draft-5/PROVENANCE.md) covers that release's vendored sources, port manifest, adaptations and additional references. No general license has been selected for the original manuscript and project files.
