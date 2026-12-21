# Spectral heights and descent for the strong Fermat–Catalan conjecture

[Read the paper](paper/ATG-Fermat-Hexagon-20261221.pdf) · [LaTeX](paper/ATG-Fermat-Hexagon-20261221.tex) · [Release and data](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/2026-12-21) · [Verification guide](REVIEW.md) · [中文](README.zh-CN.md)

**Hao Lu · 21 December 2026 · Conditional preprint · Open for independent review**

[Changes since 20 December](CHANGELOG.md) include a correction to the uniform comparison count, an explicit local contribution at two and a basis test for the lattices in Section 6.4. The theorem statements and the search with separate cutoffs are unchanged.

Do the ten known sums of powers exhaust the primitive integer solutions of

$$
x^i+y^j=z^k,\qquad x,y,z>0,\qquad \gcd(x,y,z)=1,\qquad
i,j,k\ge2,\qquad \frac1i+\frac1j+\frac1k<1?
$$

We count triples of power values up to exchange of the summands. For example, every exponent $m\ge7$ in $1^m+2^3=3^2$ gives the same triple $(1,8,9)$. Theorem A gives a conditional, computer-assisted proof of the ten triples listed on page 1. [Hotta, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2) announces the same list. We make no priority claim.

## The signed twelve-full theorem

The [first public manuscript](https://github.com/CAIZHA7716/strong-fermat-catalan/releases/tag/draft-5) used seven small-exponent classification inputs and a trace sieve for large primes. Here we use descent, height estimates and finite searches for the seven signatures. A single argument covers the entire range $(2,3,n)$ for $n\ge12$, and also treats integers whose positive prime valuations have greatest common divisor one.

**Theorem B** can be read on its own. Suppose

$$
a^2+b^3=N,\qquad a>0,\quad bN\ne0,\quad \gcd(b,N)=1,
\qquad v_p(|N|)\ge12\quad\text{for every prime }p\mid N .
$$

Under Hypothesis 2.1 and the finite checks in Sections 4–6, the only solution is $(3,-2,1)$. The hypothesis on $N$ allows either sign and includes both units. For example, $-2^{12}3^{17}$ meets the multiplicity condition even though its prime orders have no common divisor greater than one.

Two covers give separate bounds for $|N|$ and the largest term. The first limits the discriminants of the binary cubics in the descent. The second limits the lattice vectors to test for each form. Of the 94,863,023 positive twelve-full integers below $2^{222}$, the bounds at two and three leave 4,043,640 possible magnitudes before signs and forms are chosen.

| Result | Where to read | Inputs to check |
| --- | --- | --- |
| A · Ten triples of power values | Sections 1, 6–14 | Theorem B, the other square cases, the stated Beal input for exponents at least three, modular methods at seven, and the finite computations |
| B · Signed twelve-full values | Sections 2–6, especially 5.4–5.5, 6.1, 6.3–6.4 and 6.6 | Hypothesis 2.1, local and global estimates, and the twelve-full search. This proof is independent of Beal and level lowering. |
| C · Varying local orders | Appendix A.1–A.5 | Hypothesis 2.1 and four cover computations. For the hyperbolic thresholds in the theorem the maximum term is below $2^{7713}R^{397}$. |

## Denominators on Mordell curves

Let $D$ be a nonzero integer. For an affine rational point on $y^2=x^3+D$ write $x=X/Z^2$ and $y=Y/Z^3$ in lowest terms. A powerful $Z$ has no prime factor of multiplicity one.

- **Pages 40–41** give an equivalent form of Theorem B. If $XY\ne0$, every prime of $D$ divides $Z$, and $Z$ is powerful, the only possibility is $D=Z=1$, $X=2$ and $Y=\pm3$. The support condition is essential. For a point of infinite order, Corollary 6.8 gives progressions of multiples with a denominator prime of multiplicity one and proves infinitude of elliptic non-Wieferich primes under the signed classification.
- **Pages 84–89** use separate spectral estimates. They give a bound allowing missing primes, an exact result on $y^2=x^3-2$ and a lower bound for the product of primitive prime factors of multiplicity one. The paper compares these statements with results under various $abc$ hypotheses.

## Check the claims

From the repository root, using Python 3.10 or later with assertions enabled, run

~~~sh
python -B -X utf8 checks/replay.py
~~~

This checks the manifest, internal consistency and short examples. To check the numerical inequalities of Table 3 separately, run `python -B -X utf8 checks/cells12.py`. It reads archived results for the large searches. See [verification groups](checks/README.md), [the record of the release checks](paper/ATG-Fermat-Hexagon-20261221-rebuild.json) and [Lean sources and remaining hypotheses](checks/lean/README.md). In particular, `SFC12.tail_of_costs` takes `Costs12` and `Packets12` as arguments. A full formal proof of the classification remains open in this project.

Hao Lu initiated and directed the project. OpenAI Codex contributed extensively to the mathematics, software, formalization and writing. The manuscript has not been independently refereed. See [provenance](PROVENANCE.md) and [revision history](CHANGELOG.md). The `review/` directory preserves the first public manuscript and its original tools.
