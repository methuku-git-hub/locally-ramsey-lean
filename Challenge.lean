module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Upper and lower bounds for locally Ramsey graphs

Theorem 1 of the 13 December 2026 draft by József Balogh, Matija Bucić,
Haoran Luo and Abhishek Methuku.
-/

namespace LocallyRamsey

/-- Every set of exactly `m` vertices contains both an `r`-clique and
an independent set of order `r`. Above the graph order the condition is vacuous. -/
def IsLocallyRamsey {V : Type*} (G : SimpleGraph V) (m r : ℕ) : Prop :=
  ∀ A : Finset V, A.card = m →
    (∃ K : Finset V, K ⊆ A ∧ G.IsNClique r K) ∧
    (∃ I : Finset V, I ⊆ A ∧ Gᶜ.IsNClique r I)

/-- The least local threshold achievable on `n` vertices.
The set being minimized over contains `n + 1`, by vacuity. -/
noncomputable def threshold (n r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G m r}

/-- The integer target order in the manuscript, namely the ceiling of the
base-two logarithm of the graph order. -/
noncomputable def target (n : ℕ) : ℕ :=
  ⌈Real.logb 2 (n : ℝ)⌉₊

/-- Theorem 1. The graph order is n and the target size is ⌈log₂ n⌉.
The logarithms in the bounds on the threshold are natural. -/
theorem locally_ramsey_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (Real.log (Real.log (n : ℝ)))^2 / Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (threshold n (target n) : ℝ) ∧
      Real.log (threshold n (target n) : ℝ) ≤ C * (Real.log (Real.log (n : ℝ)))^2 := by
  sorry

end LocallyRamsey
