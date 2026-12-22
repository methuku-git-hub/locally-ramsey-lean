# Upper and lower bounds for locally Ramsey graphs

**József Balogh, Matija Bucić, Haoran Luo and Abhishek Methuku**

[Paper page and abstract](https://methuku-git-hub.github.io/papers/locally-ramsey-graphs/) · [PALOMAR-2026-11-26-000030 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000030&version=2)

## Abstract

Let $m(n)$ be the least $m$ for which there is a graph on $n$ vertices
in which every set of $m$ vertices contains both a clique and an independent
set of order $\lceil\log_2 n\rceil$. We prove that there are absolute
constants $c,C>0$ such that, for all sufficiently large $n$,

$$
c \frac{(\ln\ln n)^2}{\ln\ln\ln n} \le \ln m(n) \le C(\ln\ln n)^2.
$$

Thus the upper and lower bounds on $\ln m(n)$ differ by a factor of
order $\ln\ln\ln n$. In particular, $m(n)$ grows faster than every fixed
power of $\log n$. This gives negative answers to a question of Erdős
(1991) and a question of Alon and Sudakov (2007).

## The main theorem

Let $m_n(r)$ be the least $m$ for which there is a graph on $n$ vertices
in which every set of $m$ vertices contains both a clique and an independent
set of order $r$. Thus $m(n)=m_n(\lceil\log_2 n\rceil)$. All logarithms
are natural unless the base is indicated.

**Theorem 1.** There are absolute constants $c,C>0$ such that for all sufficiently large $n$,

$$
c \frac{(\log\log n)^2}{\log\log\log n}
\le \log m_n\big(\lceil\log_2 n\rceil\big)
\le C(\log\log n)^2.
$$

### Exact Lean statement

In the namespace `LocallyRamsey`, [Theorem 1](Solution.lean#L12-L17) reads

```lean
theorem locally_ramsey_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (Real.log (Real.log (n : ℝ)))^2 / Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (threshold n (target n) : ℝ) ∧
      Real.log (threshold n (target n) : ℝ) ≤ C * (Real.log (Real.log (n : ℝ)))^2 :=
  Short.bounds_of_distribution Short.distribution_lemma
```

Here [`target n`](Challenge.lean#L31-L32) is $\lceil\log_2 n\rceil$ and
[`threshold n r`](Challenge.lean#L24-L27) is $m_n(r)$. The definition of
[`IsLocallyRamsey`](Challenge.lean#L17-L22) expresses an independent set
as a clique in the complement.

## Proof guide

[Consequences.lean](Consequences.lean) proves that
$m(n)/(\ln n)^p\to\infty$ for every fixed real $p$ and states the two
negative answers with the logarithm conventions of the original questions.
These corollaries are checked separately.

### The lower bound

Put $r=\lceil\log_2 n\rceil$ and $u=\ln r$. Suppose every set of
$\lceil e^{u^3}\rceil$ vertices contains an independent set of order $r$.
To find a large set containing no clique of order $r$,
we sample vertices at the leaves of a binary tree. At a node we choose
a random probability distribution of mean equal to the current distribution
and give it to both children. We then sample independently below the
children. The difficulty is that the leaves of a clique can be chosen
after all the random choices have been made.

The [distribution lemma](LocallyRamsey/Short/LemmaTwo.lean) controls
the chance of an edge even when the vertices have specified weights.
The same rule works for all choices of weights made before the draw.
If no such rule exists, we use [shared random choices](LocallyRamsey/Short/Design.lean)
to construct a set with no large independent set. The [estimate for a
fixed group of positions](LocallyRamsey/Short/Rows.lean) and the
[sampling argument](LocallyRamsey/Short/Contradiction.lean) give the
contradiction.

A [branching pattern](LocallyRamsey/Short/Pattern.lean) specifies the
levels at which we must take both children. At every other level we
may choose one child separately at each node. A clique of order $r$
gives at least $r$ patterns. For each pattern we define a score between
zero and one that is one whenever the clique witnesses that pattern.
At a branching we test the left subtree inside the neighbourhood of
each candidate vertex on the right. [The resulting estimate](LocallyRamsey/Short/Contraction.lean)
makes patterns with many branchings unlikely. There are too few patterns
with few branchings to account for a large clique. The [final counting
argument](LocallyRamsey/Short/Threshold.lean) gives the lower bound.

### The upper bound

In the [binary construction](LocallyRamsey/Upper/LocalBound.lean) we
duplicate the vertices, copy the adjacencies and reverse pairs independently
with a small probability. Cliques found inside different branches can be
joined by exposing the reversals between the branches. The same argument
works in the complement. [Bounds.lean](LocallyRamsey/Short/Bounds.lean)
converts the sharper estimate already proved for this construction to
the natural logarithms of Theorem 1.

### Verification

The [axiom audit](verification/december/axioms.log) lists only
`propext`, `Classical.choice` and `Quot.sound` for Theorem 1 and its
corollaries. The sole proof placeholder is in the independent statement
in `Challenge.lean`. The [solution](Solution.lean) combines the proof of
the distribution lemma with the bounds derived from it.

The [local comparison](verification/december/comparator.log) checked
the full theorem against the independent statement with Lean and NanoDa.
A [second run](verification/december/independent.log) also passed con-ron
and con-leche.
Local tests on macOS used Comparator's option to disable its Linux sandbox.
See the [verification record](verification/december/README.md) for the
commands, times and additional checks.

## Building

The [toolchain](lean-toolchain) pins Lean 4.35.0 and the
[manifest](lake-manifest.json) pins the dependencies. With Git and
[Elan](https://github.com/leanprover/elan) installed, run

```bash
git clone --branch superpolylog https://github.com/methuku-git-hub/locally-ramsey-lean.git
cd locally-ramsey-lean
lake exe cache get
lake build +Challenge:olean +Solution:olean
lake comparator --config comparator.json
lake build +Consequences:olean
```

The default build selects the solution and its dependencies. The
comparison command above uses the Linux sandbox.

## Sources and attribution

The mathematical source is Theorem 1 of *Upper and lower bounds for locally
Ramsey graphs*, working draft of 13 December 2026. The [project metadata](formalization.yaml)
records the source PDF hash and explains where the formal proof differs
from the manuscript. Abhishek Methuku directed the formalisation and
maintains the repository. OpenAI Codex developed and checked the Lean proofs
under his direction.

The [November formalisation](https://github.com/methuku-git-hub/locally-ramsey-lean/tree/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9)
was registered as [PALOMAR-2026-11-26-000030, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000030&version=1).
That registration covers the earlier theorem of 23 November 2026.

[Apache 2.0 licence](LICENSE)
