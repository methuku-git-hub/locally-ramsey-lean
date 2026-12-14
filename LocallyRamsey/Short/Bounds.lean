module

public import LocallyRamsey.Short.Threshold
public import LocallyRamsey.Upper.LocalBound

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Filter

theorem loglog_grows :
    Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem compare {n : ℕ} (hn : 1 ≤ log (n : ℝ)) (hx : 4 ≤ log (log (n : ℝ))) :
    log (log (n : ℝ)) ≤ orderLog n ∧ orderLog n ≤ 2 * log (log (n : ℝ)) := by
  obtain ⟨a,b⟩ := order_bounds hn
  have h : 0 < log (n : ℝ) := by linarith
  refine ⟨log_le_log h a, (log_le_log (h.trans_le a) b).trans ?_⟩
  rw [log_mul (by norm_num) h.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

/-- The upper bound uses only the binary construction. -/
theorem upper :
    ∀ᶠ n : ℕ in atTop, log (threshold n (target n) : ℝ) ≤
      80 * (log (log (n : ℝ)))^2 := by
  obtain ⟨N, hN⟩ := BinaryTree.main_upper_bound (1/2) (by norm_num)
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, hg.eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop 4] with n hn ho hx
  have h₂ : 1/2 < log 2 := by linarith [log_two_gt_d9]
  have hp : 0 < log 2 := by linarith
  have hl : 1 ≤ logb 2 (n : ℝ) := by
    rw [logb, le_div_iff₀ hp]; linarith [log_two_lt_d9]
  have ha := logb_nonneg (by norm_num : (1:ℝ) < 2) hl
  have hb : logb 2 (logb 2 (n : ℝ)) ≤ 4 * log (log (n : ℝ)) := by
    have hv := (log_le_log (by linarith : 0 < logb 2 (n : ℝ))
      (Nat.le_ceil (logb 2 (n : ℝ)))).trans (compare ho hx).2
    rw [logb, div_le_iff₀ hp]; nlinarith
  by_cases h : threshold n (target n) = 0
  · simp [h]; positivity
  have ht : 0 < (threshold n (target n) : ℝ) := by positivity
  apply (log_le_log ht (hN n hn)).trans
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
  have he := pow_le_pow_left₀ ha hb 2
  have hc := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (sq_nonneg (logb 2 (logb 2 (n : ℝ))))
  linarith only [he,hc]

/-- Both inequalities with absolute constants. The sole input here is
the finite distribution lemma applied within its asymptotic range. -/
theorem bounds_of_distribution (dist : DistributionLemma) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (log (log (n : ℝ)))^2 / log (log (log (n : ℝ))) ≤
        log (threshold n (target n) : ℝ) ∧
      log (threshold n (target n) : ℝ) ≤ C * (log (log (n : ℝ)))^2 := by
  refine ⟨1/(8*10^8),80,by norm_num,by norm_num,eventually_atTop.mp ?_⟩
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [upper,dist,order_grows.eventually large_eventually,
    hg.eventually_ge_atTop 1, loglog_grows.eventually_ge_atTop 4] with n hu hd hl hn hx
  have hpos := hn.trans (order_bounds hn).1
  have he : exp (orderLog n) = target n := exp_log (by linarith)
  refine ⟨le_trans ?_ (hl.finite_lower hn he hd),hu⟩
  obtain ⟨ha,hb⟩ := compare hn hx
  set x := log (log (n : ℝ))
  have hxp : 0 < x := by linarith
  have hxlog : 0 < log x := log_pos (by linarith)
  have hlog : log (orderLog n) ≤ 2 * log x := by
    apply (log_le_log hl.pos hb).trans
    rw [log_mul (by norm_num) hxp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ x)]
  have hlp := hl.logpos
  rw [div_le_div_iff₀ hxlog (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg x),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxp.le ha 2) hxlog.le]

end
end LocallyRamsey.Short
