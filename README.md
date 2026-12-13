# Bounds for locally Ramsey graphs

**József Balogh, Matija Bucić, Haoran Luo and Abhishek Methuku**

This branch contains the Lean 4 formalization in progress of the December
working note. The [registered version](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000030&version=1)
covers the earlier theorem, whose lower bound has exponent $7/2-o(1)$.

## Abstract of the December note

Let $m(n)$ be the least $m$ for which there is a graph on $n$ vertices
in which every set of $m$ vertices contains both a clique and an independent
set of order $\lceil\log_2 n\rceil$. We prove that, for all sufficiently
large $n$,

$$
\frac18(\ln\ln n)^{3/2} \le \ln m(n) \le C(\ln\ln n)^2
$$

for an absolute constant $C$. In particular, $m(n)$ grows faster than
every fixed power of $\log n$. This answers negatively a question of
Erdős (1991) about the third power and a question of Alon and Sudakov
(2007) about the hundredth power.

## What Lean has checked

The [upper bound and the cubic case](LocallyRamsey/Power/Questions.lean)
are unconditional. The stronger lower bound and the hundredth-power case
still depend on two probabilistic steps. The precise hypotheses are
[`SamplingTrees` and `SamplingBranches`](LocallyRamsey/Power/Parameters.lean).
They are propositions passed as arguments to theorems, with no added axioms.

* [PairGame](LocallyRamsey/Power/PairGame.lean) proves Lemma 2 for
  $0 < \varepsilon \le 1/10$ and $T\varepsilon \ge 1$. It uses
  [finite minimax and compactness](LocallyRamsey/Power/Game.lean)
  and the [completion of a partial change of measure](LocallyRamsey/Power/Densities.lean).
* [Trees](LocallyRamsey/Power/Trees.lean) extracts one of the two regular
  trees after a successful sample and bounds the size of independent sets
  in the first tree.
* [Regular](LocallyRamsey/Power/Regular.lean), [Counting](LocallyRamsey/Power/Counting.lean)
  and [Restrictions](LocallyRamsey/Power/Restrictions.lean) prove the counting
  argument in Lemma 5 for the uniform restriction of the second tree.
* [Information](LocallyRamsey/Power/Information.lean) and
  [Hybrid](LocallyRamsey/Power/Hybrid.lean) prove the entropy inequality
  in Lemma 6 on finite uniform spaces. [Budget](LocallyRamsey/Power/Budget.lean)
  sums it over the levels and derives the width bound from Lemma 7.
* [Transversals](LocallyRamsey/Power/Transversals.lean) passes from
  transversal edge counts to probabilities for independent draws.
  [Projection](LocallyRamsey/Power/Projection.lean) and
  [Light](LocallyRamsey/Power/Light.lean) prove the information gain
  per draw in Lemma 7 under the label entropy and symmetry hypotheses.
  [Survival](LocallyRamsey/Power/Survival.lean) counts the restrictions
  retaining any specified set of labels. [Labels](LocallyRamsey/Power/Labels.lean)
  and [Sampling](LocallyRamsey/Power/Sampling.lean) derive the local
  alternative from the stated properties of the conditional experiment.
* [PathEstimate](LocallyRamsey/Power/PathEstimate.lean) and
  [Parameters](LocallyRamsey/Power/Parameters.lean) combine the two cases
  and check all rounding in the final size estimates. The reduction to
  [Alon and Sudakov's formulation](https://arxiv.org/pdf/0706.4099#page=7)
  uses natural logarithms for both the target and the test size.

Two steps remain to prove the December lower bound in Lean.

1. Starting with the pair lemma, prove the estimates for many vertices
   under conditioning (Lemma 3) and obtain a simultaneous successful
   sample for the initial tree (the probabilistic part of Lemma 4).
2. Starting with a frequent shape, construct the random path in the
   surviving clique. Verify the support, symmetry and information
   conditions in [`RepresentsStep`](LocallyRamsey/Power/PathEstimate.lean)
   and [`SampleInput`](LocallyRamsey/Power/Sampling.lean) for that path.

### Checking the December development

Run `lake build LocallyRamsey` and then `lake env leanchecker --verbose LocallyRamsey.Power`.
The [axiom report](verification/power-axioms.log) covers the main new results.
For a conditional statement, `#print axioms` checks the proof of the implication.
Use `#check` to inspect the hypotheses that remain.

The existing Challenge, Solution, Comparator configuration and registration
metadata concern the November result only.

## Registered November theorem

### The mathematical statement

In this section $\log$ denotes the logarithm to base two.

**Theorem 1.** For every $\varepsilon>0$ and all sufficiently large $n$,

$$
\frac{(\log n)^{7/2}}{(\log\log n)^{24}}
<m(n)\le 2^{(9/2+\varepsilon)(\log\log n)^2}.
$$

### Exact Lean statements

In the `LocallyRamsey` namespace, [`threshold n (target n)`](Challenge.lean#L28)
is $m(n)$, with [`target n`](Challenge.lean#L33) equal to $\lceil\log n\rceil$.
The statement of [`lower_bound`](Challenge.lean#L37) is

```lean
theorem lower_bound :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (Real.logb 2 (n : ℝ)) ^ (7 / 2 : ℝ) / (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 24
        < (threshold n (target n) : ℝ)
```

The statement of [`upper_bound`](Challenge.lean#L45) is

```lean
theorem upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (threshold n (target n) : ℝ) ≤
        (2 : ℝ) ^ ((9 / 2 + ε) * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2)
```

### Proof entry point

[`Challenge.lean`](Challenge.lean) independently states the two bounds and
uses the intentional placeholders required for the comparison.
[`Solution.lean`](Solution.lean) supplies both proofs from the
[lower-bound](LocallyRamsey/Lower/MainBound.lean) and
[upper-bound](LocallyRamsey/Upper/LocalBound.lean) developments. Comparator
checks the statements and proofs in separate environments.

## Building

The project uses Lean `v4.35.0`, pinned in [`lean-toolchain`](lean-toolchain),
with dependencies pinned in [`lake-manifest.json`](lake-manifest.json).
With Git and [Elan](https://github.com/leanprover/elan) installed, run

```bash
git clone https://github.com/methuku-git-hub/locally-ramsey-lean.git
cd locally-ramsey-lean
lake exe cache get
lake build LocallyRamsey +Challenge:olean +Solution:olean
lake comparator --config comparator.json
```

## Verification of the November theorem

Palomar registered both November bounds as
[PALOMAR-2026-11-26-000030, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000030&version=1).
The registered source is commit `c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9`.

The [local Comparator run](verification/comparator-theorem1.log) checked both
bounds with Lean's kernel and NanoDa. The [axiom audit](verification/axioms.log)
records `propext`, `Classical.choice` and `Quot.sound` as the only axioms
used by the two proofs. The local macOS run used Comparator's sandbox-disabled
option.

## Sources and attribution

The December development follows *Bounds for locally Ramsey graphs*,
working note of 12 December 2026. The SHA-256 of the four-author source is
`3af593a5722b56c75401b734565e0501f33c27acc7f22c0263eaeae78ce82e1b`.

The mathematical source of the registered result is Theorem 1 of the revised 23 November 2026
manuscript. [`formalization.yaml`](formalization.yaml) records the source
hash and the scope of the formalization.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex developed and checked the Lean proofs under his direction.

## License and further reading

The repository is licensed under [Apache 2.0](LICENSE). See the
[project metadata](formalization.yaml) and the
[Comparator configuration](comparator.json) for further details.
