module

public import LocallyRamsey.Power.Logarithms
public import LocallyRamsey.Lower.MainBound

@[expose] public section

namespace LocallyRamsey.Power
open Real Filter

/-- Erdős's cubic question, with the ceiling on the order of the tested set.
This uses only the earlier lower bound. -/
theorem erdos_cubic :
    ∀ᶠ n : ℕ in atTop, ⌈(logb 2 (n : ℝ))^3⌉₊ < threshold n (target n) := by
  obtain ⟨N, hN⟩ := main_lower_bound
  have hg : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_rpow_atTop 24 (by norm_num : (0 : ℝ) < 1/2)).bound
    (show 0 < (1/2 : ℝ) * (log 2)^24 from mul_pos (by norm_num) (pow_pos (log_pos (by norm_num)) _))
  filter_upwards [eventually_ge_atTop N, hg.eventually_ge_atTop 2, hg.eventually hs]
    with n hn hx hsmall
  let x := logb 2 (n : ℝ)
  change 2 ≤ x at hx
  have hx' : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  change ‖log x ^ (24 : ℝ)‖ ≤ 1/2 * log 2 ^ 24 * ‖x ^ (1/2 : ℝ)‖ at hsmall
  rw [norm_of_nonneg (rpow_nonneg hlog.le _), norm_of_nonneg (rpow_nonneg hx'.le _),
    show (24 : ℝ) = ((24 : ℕ) : ℝ) by rfl, rpow_natCast] at hsmall
  have hden : 2 * (logb 2 x)^24 ≤ x ^ (1/2 : ℝ) := by
    rw [logb, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hle : (⌈x^3⌉₊ : ℝ) ≤ 2 * x^3 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^3),
      one_le_pow₀ (show 1 ≤ x by linarith) (n := 3)]
  have hp : 0 < logb 2 x := div_pos hlog h₂
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply lt_of_le_of_lt hle
  apply lt_of_le_of_lt _ (hN n hn)
  apply (le_div_iff₀ (by positivity : 0 < (logb 2 x)^24)).mpr
  calc
    _ = x^3 * (2 * (logb 2 x)^24) := by ring
    _ ≤ x^3 * x ^ (1/2 : ℝ) := mul_le_mul_of_nonneg_left hden (by positivity)
    _ = x ^ (7/2 : ℝ) := by
      rw [← rpow_natCast, ← rpow_add hx']; norm_num

end LocallyRamsey.Power
