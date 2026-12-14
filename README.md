# Upper and lower bounds for locally Ramsey graphs

**József Balogh, Matija Bucić, Haoran Luo and Abhishek Methuku**

## Abstract

Let $m(n)$ be the least $m$ for which there is a graph on $n$ vertices
in which every set of $m$ vertices contains both a clique and an independent
set of order $\lceil\log_2 n\rceil$. We prove that there are absolute
constants $c,C>0$ such that, for all sufficiently large $n$,

$$
c\,\frac{(\ln\ln n)^2}{\ln\ln\ln n} \le \ln m(n) \le C(\ln\ln n)^2.
$$

Thus the upper and lower bounds on $\ln m(n)$ differ by a factor of
order $\ln\ln\ln n$. In particular, $m(n)$ grows faster than every fixed
power of $\log n$. This gives negative answers to a question of Erdős
(1991) and a question of Alon and Sudakov (2007).

## Registered November theorem

The [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000030&version=1),
Challenge and Solution below concern the earlier theorem of 23 November 2026.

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
git checkout c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9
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

The abstract states Theorem 1 of *Upper and lower bounds for locally Ramsey graphs*,
working draft of 13 December 2026. The SHA-256 of the PDF is
`a2566ee41977d2112ac0375c46e8580112bc7cca90ee20e40336fb42e1ab7ea1`.

The mathematical source of the registered result is Theorem 1 of the revised 23 November 2026
manuscript. [`formalization.yaml`](formalization.yaml) records the source
hash and the scope of the formalization.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex developed and checked the Lean proofs under his direction.

## License and further reading

The repository is licensed under [Apache 2.0](LICENSE). See the
[project metadata](formalization.yaml) and the
[Comparator configuration](comparator.json) for further details.
