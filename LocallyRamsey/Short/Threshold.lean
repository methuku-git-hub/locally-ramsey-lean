module

public import LocallyRamsey.Short.Scale

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Filter

def cap (n : ℕ) := exp (-(log (n : ℝ))/2)
def orderLog (n : ℕ) := log (target n : ℝ)
def testSize (u : ℝ) := ⌈exp (u^3)⌉₊

def LocalIndep {V : Type} (G : SimpleGraph V) (m r : ℕ) :=
  ∀ A : Finset V, A.card = m → ∃ I ⊆ A, Gᶜ.IsNClique r I

/-- The distribution assertion of Lemma 2, in the normalization used by the tree. -/
def DistributionLemma : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    LocalIndep G (testSize (orderLog n)) (target n) →
      Rules G (change (orderLog n)) (rate (orderLog n)) (cutoff (orderLog n)) (cap n)

theorem large_eventually : ∀ᶠ u : ℝ in atTop, Large u := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^9), tendsto_log_atTop.eventually_ge_atTop 10000,
    isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100000)] with u hu hl hb
  change ‖log u‖ ≤ _ * ‖u‖ at hb
  rw [norm_of_nonneg (by linarith : 0 ≤ log u), norm_of_nonneg (by linarith : 0 ≤ u)] at hb
  exact ⟨hu,hl,by linarith only [hb]⟩

theorem order_bounds {n : ℕ} (hn : 1 ≤ log (n : ℝ)) :
    log (n : ℝ) ≤ target n ∧ (target n : ℝ) ≤ 4 * log (n : ℝ) := by
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have h1 : log (n : ℝ) ≤ logb 2 (n : ℝ) := by
    rw [logb, le_div_iff₀ hp]
    nlinarith [log_two_lt_d9]
  have h2 : logb 2 (n : ℝ) ≤ 2 * log (n : ℝ) := by
    rw [logb, div_le_iff₀ hp]
    nlinarith [log_two_gt_d9]
  exact ⟨h1.trans (Nat.le_ceil _), by
    unfold target
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ logb 2 (n : ℝ))]⟩

theorem order_grows : Tendsto orderLog atTop atTop := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_log_atTop.comp (show Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop from ?_)
  apply tendsto_atTop_mono' _ _ hg
  filter_upwards [hg.eventually_ge_atTop 1] with n hn using (order_bounds hn).1

namespace Large

variable {u : ℝ} (H : Large u)
include H

theorem mass_bound {n : ℕ} (hn : exp u ≤ 4 * log (n : ℝ)) :
    (height u : ℝ) * exp (u/2) ≤ log (n : ℝ)/2 := by
  have hu := H.pos
  have h : 8 * u^2 * exp (u/2) ≤ exp u := by
    rw [← exp_log (show 0 < 8 * u^2 * exp (u/2) by positivity), exp_le_exp,
      log_mul (by positivity) (by positivity), log_exp,
      log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8), H.size, H.gap]
  linarith only [h, hn, mul_le_mul_of_nonneg_right H.height_sq (exp_pos (u/2)).le]

theorem cap_control {n : ℕ} (hn : exp u ≤ 4 * log (n : ℝ)) (hn' : 0 < (n:ℝ)) :
    change u ^ height u * (1/(n:ℝ)) ≤ cap n ∧ 2^height u * cap n ≤ 1/4 := by
  have hm := H.mass_bound hn
  constructor
  · rw [change, ← exp_nat_mul, one_div, ← exp_log hn', ← exp_neg, ← exp_add,
      cap, exp_le_exp]
    linarith
  · rw [le_div_iff₀ (by norm_num), ← exp_log (by norm_num : (0:ℝ)<2),
      ← exp_nat_mul, cap, ← exp_log (by norm_num : (0:ℝ)<4), ← exp_add, ← exp_add, exp_le_one_iff]
    have h1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have h2 : 2 ≤ exp (u/2) := by linarith [add_one_le_exp (u/2), H.size]
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (height u)),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (height u)), H.height_pos, hm,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem test_le : (2:ℝ)^height u / 2 ≤ (testSize u : ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans (b := (2:ℝ) ^ height u)
  · linarith [show 0 < (2:ℝ)^height u by positivity]
  rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul, exp_le_exp]
  have h1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (height u)),
    H.height_sq, mul_le_mul_of_nonneg_right H.size (sq_nonneg u),sq_nonneg u]

theorem finite_lower {n : ℕ} (hn : 1 ≤ log (n : ℝ)) (eu : exp u = target n)
    (dist : ∀ G : SimpleGraph (Fin n), LocalIndep G (testSize u) (target n) →
      Rules G (change u) (rate u) (cutoff u) (cap n)) :
    u^2 / (4 * 10^8 * log u) ≤ log (threshold n (target n) : ℝ) := by
  have hn' : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (by positivity), log_zero] at hn
    norm_num at hn
  have hbound : (2:ℝ)^height u / 2 < (threshold n (target n) : ℝ) := by
    by_contra! h
    obtain ⟨G,hG⟩ := exists_graph_at_threshold n (target n)
    have ht : threshold n (target n) ≤ testSize u := by exact_mod_cast h.trans H.test_le
    have rules := dist G fun A ha => (hG.mono ht A ha).2
    let P : FiniteLaw (Fin n) := ⟨fun _ => 1/(n:ℝ), fun _ => by positivity, by
      simp [hn'.ne']⟩
    have hcap := H.cap_control (eu.le.trans (order_bounds hn).2) hn'
    have hv : 1 ≤ u^2 := one_le_pow₀ (by linarith [H.size])
    exact no_local (P := P) hG (one_le_exp_iff.mpr (exp_pos _).le) (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith [H.pos])) (exp_pos _).le (exp_pos _).le
      rules (fun _ => hcap.1) hcap.2 h hv (H.pattern_bound.trans_eq eu) H.rare
  apply le_trans _ (log_le_log (by positivity) hbound.le)
  rw [log_div (by positivity) (by norm_num), log_pow]
  have h1 : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h2 : u^2 / (4 * 10^8 * log u) = u^2 / (10^8 * log u) / 4 := by ring
  rw [h2]
  linarith only [height_lower (u := u), H.height_pos, mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (height u : ℝ) - 1 by linarith [H.height_pos])]

end Large
end
end LocallyRamsey.Short
