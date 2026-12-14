module

public import LocallyRamsey.Short.Bounds
public import LocallyRamsey.Short.LemmaTwo

public section

namespace LocallyRamsey

/-- Theorem 1. The graph order is n and the target size is ⌈log₂ n⌉.
The logarithms in the bounds on the threshold are natural. -/
theorem locally_ramsey_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (Real.log (Real.log (n : ℝ)))^2 / Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (threshold n (target n) : ℝ) ∧
      Real.log (threshold n (target n) : ℝ) ≤ C * (Real.log (Real.log (n : ℝ)))^2 :=
  Short.bounds_of_distribution Short.distribution_lemma

end LocallyRamsey
