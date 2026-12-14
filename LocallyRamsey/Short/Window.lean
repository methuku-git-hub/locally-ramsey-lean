module

public import LocallyRamsey.Short.Contradiction

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Signal

def factor (t : ℝ) := 1 + exp t

structure Window (t : ℝ) (k : ℕ) : Prop where
  big : 1000 ≤ t
  lo : t^10 ≤ (k:ℝ)
  hi : (k:ℝ) ≤ t^11

namespace Window

variable {t : ℝ} {k : ℕ} (w : Window t k)
include w

theorem pos : 0 < t := by linarith [w.big]
theorem unit : 1 ≤ t := by linarith [w.big]
theorem kbig : 1000 ≤ (k:ℝ) := by
  have hx : t ≤ t^10 := le_self_pow₀ w.unit (by norm_num)
  linarith [w.lo,w.big]

theorem gap {x : ℝ} {i j : ℕ} (hx : x ≤ 1000) (h : i < j) : x*t^i ≤ t^j := by
  apply (mul_le_mul_of_nonneg_right (hx.trans w.big) (pow_nonneg w.pos.le i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ w.unit h

theorem kpow (j : ℕ) : t^(10*j) ≤ (k:ℝ)^j ∧ (k:ℝ)^j ≤ t^(11*j) := by
  rw [pow_mul,pow_mul]
  exact ⟨pow_le_pow_left₀ (pow_nonneg w.pos.le _) w.lo j,
    pow_le_pow_left₀ (Nat.cast_nonneg _) w.hi j⟩

theorem factor_log : 0 ≤ log (factor t) ∧ log (factor t) ≤ 2*t := by
  have h : 1 ≤ factor t := le_add_of_nonneg_right (exp_pos _).le
  have hh : 1 ≤ exp t := one_le_exp_iff.mpr w.pos.le
  refine ⟨log_nonneg h,(log_le_iff_le_exp (zero_lt_one.trans_le h)).mpr ?_⟩
  rw [two_mul,exp_add]
  unfold factor
  nlinarith [add_one_le_exp t,w.big]

theorem noise :
    log (factor t) ≤ ((k^25:ℕ):ℝ) * (1/t^120)^2 ∧
      ((k^10:ℕ):ℝ) * (3*(1/t^120)) ≤ 1/16 := by
  have ht := w.pos
  push_cast
  constructor
  · rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right w.factor_log.2 (by positivity)) ?_
    apply le_trans _ (w.kpow 25).1
    rw [mul_assoc,← pow_succ']
    exact w.gap (by norm_num) (by norm_num)
  · rw [← mul_div_assoc, mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(w.kpow 10).2, w.gap (by norm_num : (48:ℝ) ≤ 1000)
      (by norm_num : 11*10 < 120)]

theorem big_cap :
    factor t * exp (t^400) * exp (3*t) ≤ exp (t^500) := by
  have ht := w.pos
  have h : 0 < factor t := by unfold factor; positivity
  rw [← exp_log h,← exp_add,← exp_add,exp_le_exp]
  have h1 : t ≤ t^400 := le_self_pow₀ w.unit (by norm_num)
  linarith only [h1,w.factor_log.2,w.gap (by norm_num : (6:ℝ) ≤ 1000)
    (by norm_num : 400 < 500)]

theorem cap_product :
    exp (t^200) * ((((factor t)^2)^(k^10))^2)^(k^25) ≤ exp (t^400) := by
  have ht := w.pos
  have hp : 0 < factor t := by unfold factor; positivity
  rw [← exp_log hp,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have he : (k:ℝ)^25 * (k:ℝ)^10 ≤ t^(11*35) := by
    rw [← pow_add]; exact (w.kpow 35).2
  have he' := mul_le_mul he w.factor_log.2 w.factor_log.1 (by positivity)
  have h1 := w.gap (by norm_num : (9:ℝ) ≤ 1000) (by norm_num : 386 < 400)
  have h2 : t^200 ≤ t^386 := pow_le_pow_right₀ w.unit (by norm_num)
  have e : t^(11*35) * (2*t) = 2 * t^386 := by rw [mul_left_comm, ← pow_succ]
  rw [e] at he'
  linarith only [h1,h2,he']

theorem real_k : 0 < k := by
  have h := w.kbig
  exact_mod_cast (show (0:ℝ) < k by linarith)

theorem size_log :
    log (((factor t)^2)^(k^10)) ≤ 4 * t^111 := by
  rw [log_pow,log_pow]
  push_cast
  have h := mul_le_mul (w.kpow 10).2 w.factor_log.2 w.factor_log.1 (pow_nonneg w.pos.le _)
  have e : t^(11*10) * (2*t) = 2 * t^111 := by rw [mul_left_comm, ← pow_succ]
  rw [e] at h
  linarith only [h]

end Window
end
end LocallyRamsey.Short
