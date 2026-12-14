module

public import LocallyRamsey.Short.Costs

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Window
open Signal
variable {t : ℝ} {k N : ℕ} (w : Window t k)

private theorem exp_small {y : ℝ} (hy : y ≤ -3) : exp y ≤ 1/4 := by
  apply (exp_le_exp.mpr hy).trans
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])

include w

theorem union_cost (hN : (N:ℝ) ≤ exp t) :
    (N:ℝ)^k * (N^2 * exp (-((k:ℝ)^2)/2) + exp (81*k - k*10*t)) < 1 := by
  have ht := w.pos
  have hk := w.kbig
  have hk' : (0:ℝ) ≤ k := by positivity
  have h1 : (N:ℝ)^k * ((N:ℝ)^2 * exp (-((k:ℝ)^2)/2)) ≤ 1/4 := by
    rw [← mul_assoc, ← pow_add]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN _)
      (exp_pos _).le).trans
    rw [← exp_nat_mul, ← exp_add]
    apply exp_small
    push_cast
    have h : 1000 * t ≤ k := by
      linarith only [w.high,le_self_pow₀ w.unit (show (3:ℕ) ≠ 0 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h hk',mul_le_mul_of_nonneg_right hk ht.le,w.big]
  have h2 : (N:ℝ)^k * exp (81*k - k*10*t) ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN _)
      (exp_pos _).le).trans
    rw [← exp_nat_mul, ← exp_add]
    apply exp_small
    linarith only [mul_le_mul_of_nonneg_left w.big hk',hk]
  rw [mul_add]
  linarith only [h1,h2]

theorem slots (hN : (N:ℝ) ≤ exp t) :
    ∃ S : Fin N → Finset (Fin (k^10)), ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < k*10*t := by
  let x := (k:ℝ)
  have hx : 1000 ≤ x := w.kbig
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have h3 : 3 ≤ x^3 := by linarith [le_self_pow₀ h1 (show (3:ℕ) ≠ 0 by norm_num)]
  apply design (p := 1/x^4) (c := x^3) (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ h1)) _ h3
  · change x * (1/x^4 * x^3) ≤ 1
    exact le_of_eq (by field_simp)
  · push_cast
    have hδ : x^10 * -((1/x^4)^2/2) = -(x^2)/2 := by field_simp
    have hβ : x^10 * (81 / (x^3)^3) = 81*x := by field_simp
    rw [hδ,hβ]
    exact w.union_cost hN
  · change x * (1/x^4) ≤ 1/2
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h3 hp.le,hp]

end Window
end
end LocallyRamsey.Short
