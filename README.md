# A conditional proof of the strong Fermat–Catalan conjecture

[Paper (PDF)](review/ATG-Fermat.pdf) · [TeX](review/ATG-Fermat.tex) · [Lean theorem](review/bridge/OpenAIUniform.lean#L139-L142) · [Review guide](REVIEW.md) · [中文](README.zh-CN.md)

**Research draft 5 · 17 December 2026 · Open for independent review**

Project initiated by **Caizha**.

Do the ten known sums of powers exhaust the primitive solutions of

$$
x^i+y^j=z^k,\qquad \gcd(x,y,z)=1,\qquad
i,j,k\ge2,\qquad \frac1i+\frac1j+\frac1k<1
$$

in positive integers? We count the values $(x^i,y^j,z^k)$ up to exchange of the summands. For example, every choice of $m\ge7$ in $1^m+2^3=3^2$ gives the same triple $(1,8,9)$. Finiteness alone leaves open the possibility of an eleventh triple.

The paper gives a **conditional** proof that the [ten triples](review/formal/Classification.lean#L65-L79) exhaust the list. [Hotta, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2) has announced the same classification. We make no priority claim.

## What the argument adds

- **One sieve down to 13.** For $x^2+y^3=z^p$ with $|z|>1$, the height estimates give $|z|<2^{20}$ and $|y|<2^{96}$ at $p=13$. This brings 13 within reach of the Frobenius trace sieve used for larger primes. The argument avoids separate classification inputs at 13, 23 and 29.
- **A bound beyond perfect powers.** Under the geometric hypothesis alone, let $A+B=C$ be a coprime sum of positive integers. Fix integers $R\ge1$ and $i,j,k\ge2$ with $1/i+1/j+1/k<1$. Outside the primes dividing $6R$, require each prime occurring in $A$ to have multiplicity at least $i$, and similarly for $B,C$ with $j,k$. Then $C<2^{32768}R^{3072}$.
- **Descent.** A second proof replaces two small-exponent classifications, $(2,5,5)$ and $(2,3,10)$, by descent, using Edwards's parametrization for the latter. This route has a different verification status.

## What Lean proves

[Theorem 1.1(i)](review/bridge/OpenAIUniform.lean#L139-L142) has the following type.

~~~lean
FC.strong_common (g : FC.Fibre.ATG.Geometric)
    (s : FC.Multiplicity.Restricted)
    (fr : FC.Papers.AllTraces) : FC.Strong
~~~

The [conclusion](review/formal/Assemble.lean#L13-L18) includes both directions of the classification. The [geometric comparison with compatible local data](review/formal/SignedApplication.lean#L17-L19), [seven restricted classifications](review/formal/SmallSignatures.lean#L63-L70) and [modular trace condition](review/formal/Dual24Conclusion.lean#L19-L20) are explicit premises. The [dependency report](review/evidence/OpenAIUniform.log) records 27 decisions using compiled evaluation. The [second route](review/bridge/OpenAIReview.lean#L14-L17) still takes four additional propositions as parameters in Lean.

## Reproduce the checks

With Python 3.10 or later, run the following from the repository root.

~~~sh
python -B -X utf8 review/replay_paper.py --calculations
~~~

This checks the source inventory and repeats the arithmetic calculations. Rebuilding the Lean proofs requires the [pinned Lean and Mathlib setup](review/README.md). For a short example of what survives without any geometric input, see the [bounded fifth-power descent](review/bridge/OpenAIDenseFinal.lean#L18-L23).

OpenAI Codex contributed extensively to the mathematical arguments, literature review, writing, code and formalization. The arguments and their external inputs are offered for human scrutiny. See [provenance and limitations](PROVENANCE.md) and [revision history](CHANGELOG.md).
