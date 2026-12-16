# Smooth convergents and the size of the next denominator

[Hexagon 2611.01033v1](https://hexagonmath.org/2611.01033v1) · [Manuscript](../paper/smooth-neighboring-convergents.tex) · [Independent statements](SmoothConvergentsChallenge.lean) · [Metadata](formalization.yaml)

Let $q=p^v$ be a prime power. If $P/q$ is a convergent of an irrational number, the next denominator $Q$ must satisfy $PQ\equiv\pm1\pmod q$. This library constructs consecutive convergents from the congruence, proves the two growth regimes for $\log Q$, and compares $Q$ to the least admissible product.

## Proof guide

| Source | Proof | Checked statement |
| --- | --- | --- |
| Lemma 2.1 | [Transition](SmoothConvergents/Transition.lean) | A signed solution with $Q>q>0$ gives an open neighborhood with the prescribed consecutive convergents. [Euclid](SmoothConvergents/Euclid.lean) constructs the indices in Mathlib’s real continued fraction. Both denominators are checked in lowest terms. |
| Lemma 2.2 | [Units](SmoothConvergents/Units.lean) | An explicit lower bound for the exponent of a rational unit with residue $1$ or $-1$, including the prime 2. |
| Section 2 | [Numerator](SmoothConvergents/Numerator.lean) | Two distinct prime bases locate a product in any prescribed scaled interval, with bounded second exponent. |
| Lemma 3.1 | [Cover](SmoothConvergents/Cover.lean) and [Balanced](SmoothConvergents/Balanced.lean) | A change of direction at adjacent levels gives two independent short vectors at the earlier level. Integer division in Cramer’s rule gives a covering. The proof works with residue $+1$ and doubles signed solutions. |
| Theorem 1.1(i) | [Linear](SmoothConvergents/Linear.lean) and [Single](SmoothConvergents/Single.lean) | For one numerator prime, the lower bound is linear in $q$. A dense $G_\delta$ set of irrationals attains the linear scale infinitely often. |
| Theorem 1.1(ii) | [Scales](SmoothConvergents/Scales.lean) and [Two](SmoothConvergents/Two.lean) | For two numerator primes, the logarithmic minimum has square-root size on an infinite set of levels. [Category](SmoothConvergents/Category.lean) gives simultaneous realization along each of a dense set of continued fractions. |
| Theorem 4.1 | [Transfer](SmoothConvergents/Transfer.lean) | A minimum $N_q$ exists. Every allowed pair satisfies $N_q\le Q^3$ and some pair in the requested interval has $Q\le N_q^K$ at every sufficiently large level. Taking logs gives constant-factor bounds. |
| Corollary 4.2 | [Half](SmoothConvergents/Half.lean) | The lower-limit exponent is at most $1/2$ when at least two numerator primes are available. |
| Theorem 5.1 | [Exact](SmoothConvergents/Exact.lean) | Along one increasing sequence of levels, exact divisors occur in every fixed interval, and a dense $G_\delta$ set attains the minimum infinitely often. The endpoint estimate is given by lower and upper witnesses for each positive error tolerance. |
| Lemma 2.1 | [Determinant](SmoothConvergents/Determinant.lean) | The determinant of consecutive convergents gives the converse. For $0<q<Q$, the signed congruence is necessary and sufficient. |
| Corollary 3.2 | [Frequency](SmoothConvergents/Frequency.lean) | A shortest vector exists at every level. Every choice of shortest vectors changes direction between $w$ and $w+1$ with $v < w+1 \le (4K+5)v$ once $v$ exceeds the explicit threshold. |
| Corollary 4.2 | [Lower limit](SmoothConvergents/LowerLimit.lean), [bounds](SmoothConvergents/Frequency.lean) and [generic equality](SmoothConvergents/Generic.lean) | The exponent exists and lies in $[1/(2K),1/2]$. It bounds the successor exponent from below for every irrational, with equality on a dense $G_\delta$ subset of the irrationals in $(1,2)$. |
| Corollary 4.3 | [Sharp](SmoothConvergents/Sharp.lean) and [Three](SmoothConvergents/Three.lean) | For two primes the maximum is one. For three primes the supremum is the minimum over the three choices of denominator prime. |
| Theorem 5.1 | [Realization](SmoothConvergents/Realization.lean) | The sequence of minima, its exponent and a common sequence of levels all follow from the prime hypotheses. |
| Section 5 | [Examples](SmoothConvergents/Example.lean) | Lean checks both least successors at $65536/59049$ and the two transitions of a single continued fraction. |

## Effective bounds

For fixed primes, let $K$ be [`Fixed.gapCost`](SmoothConvergents/PrimeGap.lean). If $0<y<x\le p^{p^j}$ and both integers are supported on the prescribed primes other than $p$, then $p^{K(j+1)}$ cannot divide $x-y$. The proof gives an explicit integer $K$. Its size makes it unsuitable for numerical work.

1. [Prime products](SmoothConvergents/PrimeProducts.lean) reduce a putative congruence to a nonzero relation among truncated logarithms. [LogDirection](SmoothConvergents/LogDirection.lean) eliminates one coordinate.
2. [Newton](SmoothConvergents/Newton.lean) bounds scaled Hasse derivatives of products of binomial polynomials. [Grid](SmoothConvergents/Grid.lean) finds a nonzero array of small integer coefficients satisfying the initial equations.
3. [Extrapolate](SmoothConvergents/Extrapolate.lean) retains enough precision through Hermite interpolation for the size estimate to force exact vanishing. [Stretch](SmoothConvergents/Stretch.lean) doubles the interval repeatedly. [JetZero](SmoothConvergents/JetZero.lean) shows that this many consecutive zeros would force all coefficients to vanish.
4. [Estimate](SmoothConvergents/Estimate.lean) and [PrimeGap](SmoothConvergents/PrimeGap.lean) check the parameters. [Measure](SmoothConvergents/Measure.lean) derives positivity and the bound for a fixed direction. [Frequency](SmoothConvergents/Frequency.lean) applies it to shortest vectors in the signed lattice, including ties.

The covering argument uses the kernel for $+1$ with bases coprime to the modulus. Doubling a signed solution gives a vector in this kernel. The shortest-vector statement uses the original signed lattice. [Exponent](SmoothConvergents/Near.lean) describes the lower limit by eventual and frequent inequalities. [Exact](SmoothConvergents/Exact.lean) uses only nonnegativity and the upper bound. Strict positivity follows separately from the fixed-prime estimate.

## Reuse and verification

[Truncated](SmoothConvergents/Truncated.lean) adapts rational truncation, Hermite interpolation and the integer form of Siegel’s lemma from [ABC-RESEARCH](https://github.com/Miyamoto-Renya/ABC-RESEARCH/tree/03dcf73fd5936451454d073fc4ab91b88cb5f590), specifically `AbcResearch/Baker/PadicNLogBaker.lean` and `AbcResearch/Core/BesicovitchAndHermite.lean`. The [Apache 2.0 license](LICENSE) covers that code. The port selects lemmas, changes imports and namespaces, exposes the exponential-product estimate and adjusts proofs for Lean 4.36.0.

From this directory with Lean 4.36.0 run

```sh
lake exe cache get
lake --wfail build SmoothConvergentsSolution
sh compare.sh
```

The [solution](SmoothConvergentsSolution.lean) imports the proofs. Only the independent Challenge contains proof placeholders. [Comparator](comparator.json) checks 33 statements with propositional extensionality, classical choice and quotient soundness as the permitted axioms.
