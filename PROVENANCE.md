# Sources, authorship and verification limits

[Home](README.md) · [Paper](review/ATG-Fermat.pdf) · [Review guide](REVIEW.md)

## How this draft was produced

The project began with a human proposal to investigate applications of arithmetic tensor geometry. The research direction, the search for uniform treatments of individual exponents and the comparison with overlapping preprints were guided by human questions. OpenAI Codex contributed extensively to the literature search, mathematical arguments, text, Lean implementation and numerical checks. Additional AI systems assisted with internal review and revision.

The manuscript has no personal byline at this stage. No independent human verification, journal acceptance or priority for the classification is claimed. Distribution through a repository should not be read as an endorsement by any organization or by the authors of the cited work.

## Research context

- [Hotta, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2) announces the same ten triples. Both treatments use height comparisons and a trace sieve. Compare [the proof of Lemma 11.1](https://hexagonmath.org/pdf/2612.02415v1#page=20) for the different choices of input at 13, 23 and 29.
- Pineda Montoya treats [the family with a square and a cube](https://hexagonmath.org/2612.02710v1) and [fourth-full integers away from two and three](https://hexagonmath.org/2612.02697v1). Pages 2–3 of the paper compare the hypotheses and the ranges of the resulting bounds.
- [FN1717's computational draft](https://github.com/FN1717/fermat-catalan-height-bounds/blob/5121372cae12b9a506caa906cb571f1e233bc63a/MANUSCRIPT.zh.md) also uses a related quartic. The change of variable and exchange of target values are explained on page 2 of the paper.
- The modular implication uses [Freitas, Naskręcki and Stoll](https://arxiv.org/pdf/1703.05058), Lemma 2.3, Proposition 2.4 and Lemma 8.1. The paper's statement for exponent 11 is taken separately from the preprint of Jaswal, Theorem A. The small-exponent assumptions are specified on page 16.
- The table of binary forms in [edwards12.dat](review/edwards12.dat) is based on the parametrization of Edwards as given in [Freitas and Stoll, Theorem 2.1 and Table 3](https://arxiv.org/pdf/2506.10667). The independent finite calculation checks the supplied forms. The coverage statement in the second route remains an external input to the paper.

## The geometric premise

The [simultaneous adelic comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L235) enters the derivation of the [spectral height estimates](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1991-L2072). Our starting point is a specialization of [Theorem 3.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1580-L1595), with the additional requirement that its local data realize the two-layer measurements described in Section 3 of this paper. This precise compatibility remains a hypothesis.

## Third-party code

The 924 source modules in [review/upstream](review/upstream) come from [OpenAI's mathematics repository](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) at commit d8a83e95f2784780115951f4e26343f0de305676. They retain the [Apache License 2.0](review/LICENSE.openai-math). The [port manifest](review/bridge/number-theory-4.36.json) records the compatibility changes applied during the build for Lean 4.36.0. The five modified Edwards modules in [review/bridge](review/bridge) retain their own adaptation notices. The upstream Beal theorem is imported via [OpenAIBeal](review/bridge/OpenAIBeal.lean).

Lean and Mathlib are separate prerequisites. No compiled copy of either is distributed. The archive records the pinned [Lean toolchain](review/lean-toolchain) and [Mathlib revision](review/lakefile.toml).

The upstream license is specific to the corresponding third-party material. No general reuse license for the new manuscript and original project files has been selected in this review draft.
