module

public import LocallyRamsey.Short.Window

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Window
open Signal
variable {t : ℝ} {k N : ℕ} (w : Window t k)
include w

theorem high : 1000 * t^3 ≤ (k:ℝ) :=
  (w.gap le_rfl (by norm_num : 3 < 10)).trans w.lo

theorem kdiv : 1000 * t^2 ≤ (k:ℝ) * (1/t) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ w.pos]
  linarith only [w.high]

theorem data :
    Costs k (((factor t)^2)^(k^10)) (exp (t^200)) (1/t) := by
  have ht := w.pos
  have hh : 1 ≤ t^2 := one_le_pow₀ w.unit
  have hq := w.kdiv
  have hr : t ≤ t^2 := le_self_pow₀ w.unit (by norm_num)
  refine ⟨by positivity, (div_le_one ht).mpr w.unit, by linarith, ?_, exp_pos _, ?_⟩
  · rw [le_div_iff₀ ht,mul_right_comm,← exp_log (show 0 < 2*t by positivity),← exp_add,
      exp_le_one_iff]
    linarith only [log_le_sub_one_of_pos (show 0 < 2*t by positivity),hr,hq,hh]
  · let L := (factor t ^ 2)^(k^10)
    have hp : 0 < L := by unfold L factor; positivity
    have hu : log L ≤ t^112 := w.size_log.trans
      (w.gap (by norm_num) (by norm_num : 111 < 112))
    have hs : log (2*L^2) ≤ t^113 := by
      rw [log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [log_two_lt_d9,hu,one_le_pow₀ w.unit (n := 112),
        w.gap (by norm_num : (3:ℝ) ≤ 1000) (by norm_num : 112 < 113)]
    have h1 := mul_le_mul w.hi hs (by
      have hL : 1 ≤ L := one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right (exp_pos _).le))
      exact log_nonneg (by nlinarith)) (by positivity)
    rw [← pow_add] at h1
    change (k:ℝ) * log (2*L^2) ≤ t^124 at h1
    have h2 : (k:ℝ)^2 ≤ t^124 :=
      (w.kpow 2).2.trans (pow_le_pow_right₀ w.unit (by norm_num))
    have h3 : log L ≤ t^124 := hu.trans (pow_le_pow_right₀ w.unit (by norm_num))
    change (2 * L^2)^k * √(L / exp (t^200)) ≤ _
    rw [← exp_log (show 0 < (2 * L^2)^k * √(L / exp (t^200)) by positivity),
      exp_le_exp, log_mul (by positivity) (by positivity), log_pow,log_sqrt (by positivity),
      log_div hp.ne' (exp_pos _).ne', log_exp]
    linarith only [h1,h2,h3,w.gap (by norm_num : (5:ℝ) ≤ 1000) (by norm_num : 124 < 200)]

theorem total_price (hN : (N:ℝ) ≤ exp t) :
    (N:ℝ)^k * (price k (1/t) k * exp ((k*10*t) * log ((factor t)^2))) ≤ 1/4 := by
  have ht := w.pos
  have hp := w.kbig
  have hp' : (0:ℝ) ≤ k := by positivity
  have hs : log ((factor t)^2) ≤ 4*t := by
    rw [log_pow]
    push_cast
    linarith only [w.factor_log.2]
  have hx := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ k*10*t by positivity)
  have hy := mul_le_mul_of_nonneg_left w.kdiv hp'
  have hz := mul_le_mul_of_nonneg_left (le_self_pow₀ w.unit (show 2 ≠ (0:ℕ) by norm_num)) hp'
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ w.unit (n := 2)) hp'
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN k)
    (by unfold price; positivity)).trans
  rw [price,← exp_nat_mul,← exp_add,← exp_add, le_div_iff₀ (by norm_num),
    ← exp_log (show (0:ℝ) < 4 by norm_num), ← exp_add, exp_le_one_iff]
  rw [exp_log (by norm_num : (0:ℝ) < 4)]
  linarith only [hx,hy,hz,hh,hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem distinct (hN : (N:ℝ) ≤ exp t) {x : ℝ} (hx : t^1000 ≤ 4*x) :
    (N:ℝ)^2 * ((((factor t)^2)^(k^10))^2 *
      (((((factor t)^2)^(k^10))^2)^(k^25) * exp (3*t) * exp (-x/2))) ≤ 1/4 := by
  have ht := w.pos
  let L := ((factor t)^2)^(k^10)
  have hL : 0 < L := by unfold L factor; positivity
  have hc : (L^2)^(k^25) ≤ exp (t^400) :=
    (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity))).trans w.cap_product
  have hp : L ≤ exp (4*t^111) := (log_le_iff_le_exp hL).mp w.size_log
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2)
    (mul_le_mul (pow_le_pow_left₀ hL.le hp 2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
        (exp_pos (-x/2)).le) (by positivity) (by positivity)) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    le_div_iff₀ (by norm_num),← exp_log (by norm_num : (0:ℝ)<4),← exp_add,exp_le_one_iff]
  rw [exp_log (by norm_num : (0:ℝ) < 4)]
  push_cast
  have h1 : t ≤ t^400 := le_self_pow₀ w.unit (by norm_num)
  have h2 : t^111 ≤ t^400 := pow_le_pow_right₀ w.unit (by norm_num)
  linarith only [h1,h2,hx,w.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    w.gap (by norm_num : (200:ℝ) ≤ 1000) (by norm_num : 400 < 1000)]

end Window
end
end LocallyRamsey.Short
