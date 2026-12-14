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

## Scope and hypotheses

For Lemma 3.1, [covering](SmoothConvergents/Cover.lean) requires both $r$ and $s$ to be coprime to $q$. Let $R$ and $S$ be their residues in the unit group modulo $q$. The [relation](SmoothConvergents/Relation.lean) `Rel q r s a b` means that $(a,b)$ belongs to the kernel of the map $(a,b)\mapsto R^a S^b$. The lemma `rel_iff_unit_pow` proves this equivalence. The inverses of $R$ and $S$ give meaning to negative exponents. Doubling the exponents sends either sign in the paper’s congruence to $+1$.

The pointwise inequalities use the signed congruence. The dense-set statements use actual consecutive convergents of irrationals in $(1,2)$. The open-neighborhood result proves the construction direction of the cylinder lemma. The converse, effective bounds on the frequency of changes, the general support reductions and the numerical examples are outside the verified targets.

For exact realization, [Exponent](SmoothConvergents/Near.lean) specifies the lower limit by eventual and frequent inequalities. Its positivity is an explicit hypothesis supplied in the paper by an estimate of Marques. The upper bound $1/2$ supplies the remaining inequality $\alpha<1$. [Count](SmoothConvergents/Count.lean) fixes an exponent threshold, counts possible lines and passes to later levels. [Levels](SmoothConvergents/Levels.lean) then increases the threshold along a subsequence.

## Verification

From this directory with Lean 4.36.0 run

```sh
lake exe cache get
lake build SmoothConvergentsSolution
sh compare.sh
```

The [solution](SmoothConvergentsSolution.lean) imports the proofs. Only the separate Challenge contains proof placeholders. The [Comparator configuration](comparator.json) checks fourteen statements with the standard axioms of propositional extensionality, classical choice and quotient soundness.
