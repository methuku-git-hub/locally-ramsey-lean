module

public import LocallyRamsey.Short.Slots

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Filter

namespace Window
variable {t η : ℝ} {k n m r : ℕ} (w : Window t k)
include w

theorem threshold_factor (hη : 1/t ≤ η) :
    factor t ≤ η/4 * exp (3*t) := by
  have ht := w.pos
  have h0 : 1 ≤ exp t := one_le_exp_iff.mpr ht.le
  have h1 : 8*t ≤ exp (2*t) := by
    rw [two_mul,exp_add]
    have hu := mul_le_mul_of_nonneg_right w.big ht.le
    linarith only [hu,ht,pow_le_pow_left₀ (by positivity) (add_one_le_exp t) 2]
  have h2 : 2 ≤ η/4 * exp (2*t) := by
    have hh := (div_le_iff₀ ht).mp hη
    linarith only [mul_le_mul_of_nonneg_left h1 ((by positivity : 0 ≤ 1/t).trans hη),hh]
  rw [show 3*t = 2*t+t by ring,exp_add,← mul_assoc]
  unfold factor
  linarith only [h0,mul_le_mul_of_nonneg_right h2 (exp_pos t).le]

theorem distribution {G : SimpleGraph (Fin n)} (hG : LocalIndep G m r)
    (hm : 0 < m) (hN : ((2*m:ℕ):ℝ) ≤ exp t) (hk : k ≤ r)
    (hn : t^1000 ≤ 4*log (n:ℝ)) (hη : 1/t ≤ η) (hη' : η ≤ 1)
    (hgap : 8*(1/t) ≤ (η/8)^2) :
    Rules G (exp (t^500)) η t (cap n) := by
  intro P hP
  by_contra hf
  have ht := w.pos
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hfac : 2 ≤ factor t := by unfold factor; linarith [add_one_le_exp t]
  have hfac' : 0 < factor t := by linarith
  have hL : 2 ≤ factor t * exp (t^400) :=
    hfac.trans (le_mul_of_one_le_right hfac'.le (one_le_exp_iff.mpr (by positivity)))
  obtain ⟨Z,inst,s,R,hR,hstable,hden⟩ := prepare_failure
    (D := k^10) (J := k^25) (A := exp (3*t)) (L := exp (t^400))
    (M := exp (t^200)) (T := factor t) (ε := 1/t^120)
    (one_le_exp_iff.mpr (by positivity)) hp hη' (one_le_exp_iff.mpr (by positivity))
    rfl hL w.big_cap (w.threshold_factor hη) (by positivity)
    w.noise.1 w.noise.2 (exp_pos _).le w.cap_product hf
  obtain ⟨S,hS⟩ := w.slots hN
  have : NeZero (k^10) := ⟨(pow_pos w.real_k _).ne'⟩
  let C := (((factor t)^2)^(k^10))^2
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < C^(k^25) * exp (3*t) * cap n := by unfold cap; positivity
  have he (x : Fin n) : R.prob x ≤ C^(k^25) * exp (3*t) * cap n :=
    (hR x).trans (mul_le_mul_of_nonneg_left (hP x) (by positivity))
  exact Short.contradiction w.data hden hstable (by positivity) hgap hG hk le_rfl
    (by omega) hS (w.total_price hN) hd he (w.distinct hN hn)

end Window

namespace Large
variable {u : ℝ} (H : Large u)
include H

theorem cutoff_big : 1000 ≤ cutoff u := by
  unfold cutoff
  linarith only [add_one_le_exp (u/1000),H.size]

theorem window : Window (cutoff u) ⌈cutoff u ^ 10⌉₊ := by
  have ht : 0 < cutoff u := exp_pos _
  have ht' : 1 ≤ cutoff u := by linarith [H.cutoff_big]
  refine ⟨H.cutoff_big,Nat.le_ceil _,?_⟩
  have he := Nat.ceil_lt_add_one (show 0 ≤ cutoff u ^ 10 by positivity)
  have hh := mul_le_mul_of_nonneg_left H.cutoff_big (pow_nonneg ht.le 10)
  rw [pow_succ (cutoff u) 10]
  linarith only [he,hh,one_le_pow₀ ht' (n:=10)]

theorem count_positions : ((2*testSize u:ℕ):ℝ) ≤ exp (cutoff u) := by
  have hu := H.pos
  have hs : 4 * u^3 ≤ cutoff u := by
    unfold cutoff
    rw [← log_le_iff_le_exp (by positivity : 0 < 4*u^3),log_mul (by norm_num) (by positivity),
      log_pow]
    push_cast
    linarith only [H.gap,H.size, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have he : 1 ≤ exp (u^3) := one_le_exp_iff.mpr (by positivity)
  have ht : 4 * exp (u^3) ≤ exp (cutoff u) := by
    rw [← exp_log (by norm_num : (0:ℝ)<4),← exp_add,exp_le_exp]
    have hc : 4 ≤ u^3 := by
      have h0 : 1 ≤ u := by linarith [H.size]
      linarith only [le_self_pow₀ h0 (by norm_num : (3:ℕ) ≠ 0),H.size]
    linarith only [hs,hc,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  unfold testSize
  push_cast
  linarith only [he,ht,Nat.ceil_lt_add_one (exp_pos (u^3)).le]

theorem rate_bounds : 1 / cutoff u ≤ rate u ∧ rate u ≤ 1 ∧
    8*(1/cutoff u) ≤ (rate u/8)^2 := by
  unfold rate cutoff
  rw [one_div,← exp_neg]
  have h : 512 * exp (-(u/1000)) ≤ exp (-u/10000)^2 := by
    rw [← exp_log (by norm_num : (0:ℝ)<512),← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512),H.size]
  exact ⟨exp_le_exp.mpr (by linarith [H.pos]),exp_le_one_iff.mpr (by linarith [H.pos]),
    by linarith only [h]⟩

end Large

/-- Lemma 2. Failure would provide a system of tests for which the upper
and lower estimates on the probability of an independent set conflict. -/
theorem distribution_lemma : DistributionLemma := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [order_grows.eventually large_eventually, hg.eventually_ge_atTop 1]
    with n H hn
  intro G hG
  let u := orderLog n
  have he : exp u = target n := exp_log (zero_lt_one.trans_le (hn.trans (order_bounds hn).1))
  have h1 : cutoff u ^ 1000 = exp u := by
    unfold cutoff
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have h2 : exp (cutoff u ^ 500) = change u := by
    unfold cutoff change
    rw [← exp_nat_mul]
    push_cast
    congr 2
    ring
  have h3 : ⌈cutoff u ^ 10⌉₊ ≤ target n := by
    apply Nat.ceil_le.mpr
    rw [← he,← h1]
    exact pow_le_pow_right₀ H.window.unit (by norm_num)
  have h4 : cutoff u ^ 1000 ≤ 4 * log (n:ℝ) := h1.le.trans (he.le.trans (order_bounds hn).2)
  have h5 : 0 < testSize u := Nat.ceil_pos.mpr (exp_pos _)
  have hh := H.window.distribution hG h5 H.count_positions h3 h4
    H.rate_bounds.1 H.rate_bounds.2.1 H.rate_bounds.2.2
  rw [← h2]
  exact hh

end
end LocallyRamsey.Short
