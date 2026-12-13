module

public import LocallyRamsey.Power.Counting
public import LocallyRamsey.Power.Hybrid

@[expose] public section

/-! # The total information along a path

We index the levels by `Fin d` from zero. The two quantities on entering
level `i` are the divergence `K i` of the remaining choices and the entropy
`H i` of the endpoint. The information gained is `H i - H (i+1)`.
-/

namespace LocallyRamsey.Power
open Real Finset
noncomputable section

variable {q d : ℕ}

def arity (t : Path q d) (i : Fin d) := (t i).val + 1

private theorem telescope (f : ℕ → ℝ) (d : ℕ) :
    (∑ i : Fin d, (f i.val - f (i.val+1))) = f 0 - f d := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), sum_range_sub']

/-- The information stored in the choices is charged only at levels with
at least two children. One-child levels need not decrease it. -/
theorem branching_budget (t : Path q d) (K H : ℕ → ℝ) {Q : ℝ}
    (hK : ∀ i, 0 ≤ K i) (hH : ∀ i, 0 ≤ H i)
    (hK₀ : K 0 ≤ d*Q) (hH₀ : H 0 ≤ d*Q)
    (step : ∀ i : Fin d, K (i.val+1) ≤ K i.val / arity t i + Q + (H i.val - H (i.val+1))) :
    (∑ i : Fin d, if 2 ≤ arity t i then K i.val else 0) ≤ 6*d*Q := by
  have h (i : Fin d) : (if 2 ≤ arity t i then K i.val else 0) ≤
      2 * ((K i.val - K (i.val+1)) + Q + (H i.val - H (i.val+1))) := by
    split_ifs with hi
    · have h₂ : (2 : ℝ) ≤ arity t i := by exact_mod_cast hi
      have hdiv := div_le_div_of_nonneg_left (hK i.val) (by norm_num : (0 : ℝ) < 2) h₂
      linarith [step i]
    · have ha : arity t i = 1 := by unfold arity at *; omega
      have hs := step i
      rw [ha, Nat.cast_one, div_one] at hs
      linarith
  apply (sum_le_sum (s := univ) fun i _ => h i).trans
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, telescope, telescope, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [hK d, hH d]

/-- At one level either very few children are met, or one of the two
information bounds of Lemma 7 pays for the square root of their number. -/
theorem level_width {t : ℕ} {Q K C : ℝ} (hQ : 0 < Q) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (sample : 1000000 ≤ t / 2 →
      ((t / 2 : ℕ) : ℝ) * Q / 16 < K ∨ √(t : ℝ) * Q / 1000 ≤ C) :
    √(t : ℝ) * Q ≤ 1500 * Q + (if 2 ≤ t then K else 0) + 1000*C := by
  by_cases ht : 1000000 ≤ t/2
  · have h₂ : 2 ≤ t := by omega
    simp only [h₂, ↓reduceIte]
    rcases sample ht with h | h
    · have h₁ : (1000000 : ℝ) ≤ ((t/2 : ℕ) : ℝ) := by exact_mod_cast ht
      have h₂' : (t : ℝ) ≤ 2 * ((t/2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t ≤ 2*(t/2)+1)
      have hs : √(t : ℝ) ≤ ((t / 2 : ℕ) : ℝ) / 16 := by
        rw [sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      linarith [mul_le_mul_of_nonneg_right hs hQ.le]
    · linarith
  · have h : (t : ℝ) ≤ 2000000 := by exact_mod_cast (by omega : t ≤ 2000000)
    have hs : √(t : ℝ) ≤ 1500 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have he := mul_le_mul_of_nonneg_right hs hQ.le
    split_ifs <;> linarith

/-- The two budgets force the width below the cutoff in Lemma 5. -/
theorem width_le (t : Path q d) (K H : ℕ → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (hK : ∀ i, 0 ≤ K i) (hH : ∀ i, 0 ≤ H i)
    (hK₀ : K 0 ≤ d*Q) (hH₀ : H 0 ≤ d*Q)
    (decr : ∀ i : Fin d, H (i.val+1) ≤ H i.val)
    (step : ∀ i : Fin d, K (i.val+1) ≤ K i.val / arity t i + Q + (H i.val - H (i.val+1)))
    (sample : ∀ i : Fin d, 1000000 ≤ arity t i / 2 →
      ((arity t i / 2 : ℕ) : ℝ) * Q / 16 < K i.val ∨
      √(arity t i : ℝ) * Q / 1000 ≤ H i.val - H (i.val+1)) :
    width t ≤ 2506*d := by
  have hb := branching_budget t K H hK hH hK₀ hH₀ step
  have hs := sum_le_sum (s := univ) fun i _ =>
    level_width hQ (hK i.val) (sub_nonneg.mpr (decr i)) (sample i)
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, telescope] at hs
  have hw : width t = ∑ i, √(arity t i : ℝ) := by simp [arity, width]
  apply (mul_le_mul_iff_left₀ hQ).mp
  rw [hw]
  linarith [hH d]

end
end LocallyRamsey.Power
