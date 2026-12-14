module

public import Solution
public import LocallyRamsey.Power.Logarithms

public section

/-!
# Consequences of Theorem 1

Erdős uses base two for the target order. Alon and Sudakov use natural
logarithms. The transfer in `Power.Logarithms` restricts the graph to
⌊√n⌋ vertices before applying the estimate with the base-two target.
-/

namespace LocallyRamsey
open Real Filter

private theorem intermediate_estimate : Power.LowerEstimate := by
  obtain ⟨c, _, hc, _, n₀, h⟩ := locally_ramsey_bounds
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1/2)).bound
    (show 0 < 8 * c by positivity)
  filter_upwards [eventually_ge_atTop n₀, Short.loglog_grows.eventually hs,
    Short.loglog_grows.eventually_ge_atTop 2] with n hn hl hu
  set u := log (log (n : ℝ))
  have hp : 0 < u := by linarith
  have hlog : 0 < log u := log_pos (by linarith)
  change ‖(log u) ^ (1 : ℝ)‖ ≤ 8 * c * ‖u ^ (1/2 : ℝ)‖ at hl
  rw [rpow_one, ← sqrt_eq_rpow, norm_of_nonneg hlog.le, norm_of_nonneg (sqrt_nonneg u)] at hl
  apply le_trans _ (h n hn).1
  rw [le_div_iff₀ hlog, show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add hp, rpow_one,
    ← sqrt_eq_rpow]
  calc
    _ ≤ 1 / 8 * (u * √u) * (8 * c * √u) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = c * u * (√u)^2 := by ring
    _ = c * u^2 := by rw [sq_sqrt hp.le]; ring

/-- The threshold grows faster than every fixed real power of the logarithm. -/
theorem faster_than_every_power (p : ℝ) :
    Tendsto (fun n : ℕ => (threshold n (target n) : ℝ) / (log (n : ℝ))^p) atTop atTop :=
  Power.power_ratio_of_lower intermediate_estimate p

/-- The negative answer with Erdős's convention for logarithms. -/
theorem erdos :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ IsLocallyRamsey G ⌈(logb 2 (n : ℝ))^3⌉₊ (target n) := by
  filter_upwards [Power.every_power_of_lower intermediate_estimate 3] with n hn G hG
  exact hn.not_ge (threshold_le_iff.mpr ⟨G, hG⟩)

/-- The negative answer with the natural logarithms of Alon and Sudakov. -/
theorem alon_sudakov :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ IsLocallyRamsey G ⌈(log (n : ℝ))^100⌉₊ ⌈log (n : ℝ)⌉₊ :=
  Power.alon_sudakov_of_lower intermediate_estimate

end LocallyRamsey
