module

public import LocallyRamsey.Lower.MainBound
public import LocallyRamsey.Upper.LocalBound

@[expose] public section

/-! # The two questions and their logarithm conventions

The target in the draft uses base two. Alon and Sudakov use natural
logarithms throughout their paper. Restricting a graph to the integer
square root of its order gives the transfer between the two questions.
-/

namespace LocallyRamsey.Power
open Real Filter

/-- The lower inequality of the December note, isolated as a proposition. -/
def LowerEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (1 : ℝ)/8 * (log (log (n : ℝ))) ^ (3/2 : ℝ) ≤ log (threshold n (target n) : ℝ)

private theorem loglog_grows :
    Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem log_comparison {n : ℕ} (hn : 1 ≤ log (log (n : ℝ))) :
    1 ≤ logb 2 (n : ℝ) ∧ log (logb 2 (n : ℝ)) ≤ 2 * log (log (n : ℝ)) ∧
    0 ≤ logb 2 (logb 2 (n : ℝ)) ∧ logb 2 (logb 2 (n : ℝ)) ≤ 4 * log (log (n : ℝ)) := by
  have hn' : 1 < log (n : ℝ) := by
    by_contra! h
    linarith [log_nonpos (log_natCast_nonneg n) h]
  have h₂ : 1/2 < log 2 := by linarith [log_two_gt_d9]
  have hp : 0 < log 2 := by linarith
  have h₁ : 1 ≤ logb 2 (n : ℝ) := by
    rw [logb, le_div_iff₀ hp]; linarith [log_two_lt_d9]
  have h₃ : log (logb 2 (n : ℝ)) ≤ 2 * log (log (n : ℝ)) := by
    have h : logb 2 (n : ℝ) ≤ 2 * log (n : ℝ) := by
      rw [logb, div_le_iff₀ hp]; nlinarith
    apply (log_le_log (by linarith) h).trans
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_two_lt_d9]
  refine ⟨h₁, h₃, logb_nonneg (by norm_num) h₁, ?_⟩
  rw [logb, div_le_iff₀ hp]; nlinarith

/-- The upper inequality in the new normalization, from the verified
binary tree construction. The choice of 80 is only for convenience. -/
theorem logarithmic_upper :
    ∀ᶠ n : ℕ in atTop, log (threshold n (target n) : ℝ) ≤
      80 * (log (log (n : ℝ)))^2 := by
  obtain ⟨N, hN⟩ := BinaryTree.main_upper_bound (1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop N, loglog_grows.eventually_ge_atTop 1] with n hn ht
  obtain ⟨_, _, hx, hx'⟩ := log_comparison ht
  by_cases h : threshold n (target n) = 0
  · simp [h]; positivity
  have hp : 0 < (threshold n (target n) : ℝ) := by positivity
  apply (log_le_log hp (hN n hn)).trans
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
  have he := pow_le_pow_left₀ hx hx' 2
  have hc := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (sq_nonneg (logb 2 (logb 2 (n : ℝ))))
  linarith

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

/-- Every fixed power follows, including rounding the test size upwards. -/
theorem every_power_of_lower (lower : LowerEstimate) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌈(logb 2 (n : ℝ))^p⌉₊ < threshold n (target n) := by
  filter_upwards [lower, loglog_grows.eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop ((16 * (p : ℝ) + 16)^2)] with n h ht ht'
  set u := log (log (n : ℝ))
  obtain ⟨hx, hc, _, _⟩ := log_comparison ht
  have hs : 16 * (p : ℝ) + 16 ≤ √u := (le_sqrt (by positivity) (by linarith)).mpr ht'
  have he : u ^ (3/2 : ℝ) = u * √u := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add (by linarith), rpow_one, sqrt_eq_rpow]
  rw [he] at h
  let x := logb 2 (n : ℝ)
  have hx' : 0 < x := by unfold x; linarith
  have hl : log (2 * x^p) < log (threshold n (target n) : ℝ) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    change log x ≤ 2*u at hc
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ u), log_two_lt_d9]
  have hp : 0 < (threshold n (target n) : ℝ) := by
    by_contra! hzero
    rw [le_antisymm hzero (by positivity), log_zero] at h
    nlinarith [Real.sqrt_nonneg u]
  have hle := (log_lt_log_iff (by positivity : 0 < 2 * x^p) hp).mp hl
  apply Nat.cast_lt (α := ℝ) |>.mp
  change (⌈x^p⌉₊ : ℝ) < _
  have h1 : 1 ≤ x^p := one_le_pow₀ hx
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^p)]

/-- An increase in the required order can only increase the threshold. -/
theorem threshold_mono_order {n r s : ℕ} (hrs : r ≤ s) : threshold n r ≤ threshold n s := by
  obtain ⟨G, hG⟩ := exists_graph_at_threshold n s
  apply threshold_le_iff.mpr
  refine ⟨G, fun A hA => ?_⟩
  have shrink (H : SimpleGraph (Fin n)) (h : ∃ K ⊆ A, H.IsNClique s K) :
      ∃ K ⊆ A, H.IsNClique r K := by
    obtain ⟨K, hK, hk⟩ := h
    obtain ⟨L, hL, hl⟩ := Finset.exists_subset_card_eq (s := K) (hk.card_eq.symm ▸ hrs)
    exact ⟨L, hL.trans hK, hk.isClique.subset (Finset.coe_subset.mpr hL), hl⟩
  exact ⟨shrink G (hG A hA).1, shrink Gᶜ (hG A hA).2⟩

private theorem sqrt_comparison {n : ℕ} (hn : 2 ≤ n.sqrt)
    (hx : 3 ≤ logb 2 (n.sqrt : ℝ)) :
    target n.sqrt ≤ ⌈log (n : ℝ)⌉₊ ∧ log (n : ℝ) ≤ logb 2 (n.sqrt : ℝ)^2 := by
  have hp : 0 < (n.sqrt : ℝ) := by exact_mod_cast (by omega : 0 < n.sqrt)
  have he : 0 < (n : ℝ) := by exact_mod_cast (by have := Nat.sqrt_le_self n; omega : 0 < n)
  have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₂' : 0 < log 2 := by linarith
  have h0 := log_natCast_nonneg n.sqrt
  have hlo : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
  have hhi : (n : ℝ) ≤ (n.sqrt : ℝ)^3 := by
    have h : 3 ≤ (n.sqrt : ℝ) := by
      by_contra! h
      have h' : n.sqrt < 3 := by exact_mod_cast h
      have hs : n.sqrt = 2 := by omega
      rw [hs, Nat.cast_ofNat, logb, div_self h₂'.ne'] at hx
      linarith
    have hlt : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by
      exact_mod_cast (by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (n.sqrt : ℝ))]
  have h1 := log_le_log (by positivity) hlo
  have h2 := log_le_log he hhi
  rw [log_pow] at h1 h2
  norm_num at h1 h2
  constructor
  · apply Nat.ceil_mono
    rw [logb, div_le_iff₀ h₂']
    nlinarith [log_natCast_nonneg n]
  · have hle : log (n.sqrt : ℝ) ≤ logb 2 (n.sqrt : ℝ) := by
      rw [logb, le_div_iff₀ h₂']
      nlinarith [log_two_lt_d9]
    nlinarith

/-- The transfer uses the bound at order `⌊√n⌋` with exponent `2p`. -/
theorem natural_power_of_lower (lower : LowerEstimate) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌈(log (n : ℝ))^p⌉₊ < threshold n ⌈log (n : ℝ)⌉₊ := by
  have hg : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop (k*k)).mono fun _ h => Nat.le_sqrt.mpr h
  filter_upwards [hs.eventually (every_power_of_lower lower (2*p)),
    hs.eventually_ge_atTop 2, hs.eventually (hg.eventually_ge_atTop 3)] with n h hn hx
  obtain ⟨hsmall, hlarge⟩ := sqrt_comparison hn hx
  apply lt_of_le_of_lt _ (lt_of_lt_of_le h ((threshold_mono_vertices (Nat.sqrt_le_self n)).trans
    (threshold_mono_order hsmall)))
  rw [pow_mul]
  exact Nat.ceil_mono (pow_le_pow_left₀ (log_natCast_nonneg n) hlarge p)

/-- The formulation on p. 7 of Alon and Sudakov, with natural logarithms. -/
theorem alon_sudakov_of_lower (lower : LowerEstimate) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ IsLocallyRamsey G ⌈(log (n : ℝ))^100⌉₊ ⌈log (n : ℝ)⌉₊ := by
  filter_upwards [natural_power_of_lower lower 100] with n hn G hG
  exact hn.not_ge (threshold_le_iff.mpr ⟨G, hG⟩)

/-- The asymptotic assertion in the abstract, for an arbitrary fixed
real exponent. Increasing the exponent by one after rounding leaves
a factor of at least the logarithm in the ratio. -/
theorem power_ratio_of_lower (lower : LowerEstimate) (p : ℝ) :
    Tendsto (fun n : ℕ => (threshold n (target n) : ℝ) / (log (n : ℝ))^p) atTop atTop := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hg.eventually_ge_atTop (max M 1), every_power_of_lower lower (⌈p⌉₊+1)]
    with n hn h
  have hm := (le_max_left M 1).trans hn
  have h₁ := (le_max_right M 1).trans hn
  have h₂ : 0 < log (n : ℝ) := by linarith
  have hb : log (n : ℝ) ≤ logb 2 (n : ℝ) := by
    rw [logb, le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
    nlinarith [log_two_lt_d9]
  refine hm.trans ((le_div_iff₀ (rpow_pos_of_pos h₂ p)).mpr ?_)
  calc
    _ = log (n : ℝ) ^ (p+1) := by rw [rpow_add h₂, rpow_one, mul_comm]
    _ ≤ log (n : ℝ) ^ ((↑(⌈p⌉₊+1 : ℕ)) : ℝ) :=
      rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith [Nat.le_ceil p])
    _ = log (n : ℝ) ^ (⌈p⌉₊+1 : ℕ) := rpow_natCast _ _
    _ ≤ logb 2 (n : ℝ) ^ (⌈p⌉₊+1 : ℕ) := pow_le_pow_left₀ h₂.le hb _
    _ ≤ _ := Nat.le_of_ceil_le h.le

end LocallyRamsey.Power
