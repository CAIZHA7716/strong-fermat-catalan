# How to check the claims

[Overview](README.md) · [Paper](review/ATG-Fermat.pdf) · [Rebuild instructions](review/README.md)

Two parts most need independent mathematical scrutiny. First, check the geometric input of Section 3 against the cited manuscripts and the formal types. Second, check the derivation of the height cutoffs and the completeness of the descents in Sections 10–12. Neither task can be settled by rerunning a numerical search.

## What is formalized?

| Claim | Lean entry point | What remains as input |
|---|---|---|
| Theorem 1.1(i), the ten triples | [FC.strong_common](review/bridge/OpenAIUniform.lean#L139-L142) | Geometry, the modular implication and seven restricted small-exponent results |
| Proposition 8.2, a prime divisor at least 13 | [FC.UniformReduction.prime_exact](review/bridge/OpenAIUniform.lean#L65-L90) and the following lemmas | Geometry and the modular implication |
| Theorem 1.4, fifth-power bases whose positive prime orders are at least three | [FCBridge.Dense.mixed](review/bridge/OpenAIFifth.lean#L27-L37) | Geometry only |
| Theorem 1.7, bounded descent for powerful bases | [FCBridge.Dense.short](review/bridge/OpenAIDenseFinal.lean#L18-L38) | No geometric or modular premise |
| Theorem 1.2, uniform multiplicities | [FC.Campana.Inputs.uniform](review/formal/CampanaUniform.lean#L47-L60) | Two comparisons. Section 10 derives them from geometry on paper |
| Theorem 1.1(ii), alternative descent | [FC.strong_via_descent](review/bridge/OpenAIReview.lean#L14-L17) | Geometry, the modular implication, stronger signed forms of the five remaining cases and [four further propositions](review/formal/CampanaRows.lean#L23-L34) |

An implication can have a short axiom list while retaining substantial mathematical hypotheses. Compare the theorem **type** with its printed axiom list. The [common proof](review/evidence/OpenAIUniform.log) requires 27 decisions by compiled evaluation. The [alternative](review/evidence/OpenAIReview.log) adds one. The [bounded descent](review/evidence/OpenAIDenseFinal.log) and [mixed theorem](review/evidence/OpenAIFifth.log) depend only on the three usual Lean foundational axioms. The latter still takes a geometric argument.

## Four checks on the mathematics

1. **Compatible local data, pages 5–8.** The existential quantifier in [the geometric input](review/formal/SignedApplication.lean#L17-L19) precedes the choice of weights. Check that the [local presentation](review/formal/ATGLocalPresentation.lean) and the [global comparison](review/formal/ATGGlobalSupport.lean) can use the same local columns. Section 3 restricts the flag to a unimodular basis over the rational integers.
2. **The exceptional square class, pages 4 and 17.** In the case $N=|z|^{13}=3u^2$, every positive prime order outside 3 is even and divisible by 13, hence at least 26. Theorem 1.6 then gives $N<2^{260}$ and $|y|^3<2^{288}$. For each candidate the [reference curve and twist](review/formal/LiteratureFNS.lean) must remain fixed across auxiliary primes. The [computation at 13](review/formal/Dual24TraceRun.lean) uses primes up to 401.
3. **The exceptional primes in the uniform bound, page 23.** For $p\mid R$ with $p\nmid6\nu$ the argument splits at order four. Check $342+1=343$ at $p=7$ and $R=7\cdot19$ before applying the good-prime calculation. At order three the depth can be $3/4$, and the zero-weight allowance is needed.
4. **Finite reconstruction, pages 26–32.** At height below $2^{13112}$ the [fifth-power descent](review/equal-fifths.py) leaves 124 coordinates. Reconstruction gives only $(1,0,1)$ and $(0,-1,1)$, both with a zero base. For [exponent ten](review/sixty-edwards.py), 27 families over 926 interval leaves represent 3,623,657,472 candidate positions. The modular filters leave 413 positions, the square tests 23, and the final signed triple is $(3,-2,1)$. Check the coverage arguments separately from the counts.

## Reproduce the results

Run from the repository root with Python 3.10 or newer. Do not disable assertions.

~~~sh
python -B -X utf8 review/replay_paper.py
python -B -X utf8 review/replay_paper.py --calculations
~~~

The first command checks the inventory, source transformations, import closure and saved dependency reports. The second also runs the exact arithmetic tests. The output should include “Full Edwards replay matched the recorded per-row data.” Neither command invokes Lean.

To rebuild the 632 local, 924 upstream and 10 bridge modules, use the [pinned setup](review/README.md). With Lean 4.36.0 and compiled dependencies in the indicated directory, run

~~~sh
cd review
python -B -X utf8 replay_paper.py --rebuild --packages .lake/packages --out replay --jobs 1
~~~

The output directory must be empty for a fresh build. Expect a long run. The program compares the newly reported dependencies with the archived reports. Precompiled proof objects and Mathlib are excluded from this repository.

## Reporting a problem

Please identify the draft, theorem or equation, and the precise premise or calculation in question. A small counterexample, a specific mismatch with a cited theorem, or the first failing command and its output is especially useful. Avoid posting credentials, local account names or personal file paths.
