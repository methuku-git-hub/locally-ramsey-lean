module

public import LocallyRamsey.Short.Clique

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

def height (u : ℝ) := ⌊u^2 / (10^8 * log u)⌋₊
def splits (u : ℝ) := ⌊u / (4 * log u)⌋₊
def change (u : ℝ) := exp (exp (u/2))
def rate (u : ℝ) := exp (-u/10000)
def cutoff (u : ℝ) := exp (u/1000)

structure Large (u : ℝ) : Prop where
  size : 10^9 ≤ u
  logs : 10000 ≤ log u
  gap : 100000 * log u ≤ u

namespace Large

variable {u : ℝ} (H : Large u)
include H

theorem pos : 0 < u := by linarith [H.size]
theorem logpos : 0 < log u := by linarith [H.logs]

omit H in
theorem height_lower : u^2 / (10^8 * log u) < (height u : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem height_pos : 4 ≤ (height u : ℝ) := by
  have hu := H.pos
  have ht := H.logpos
  have h : 5 ≤ u^2 / (10^8 * log u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left H.gap hu.le,
      mul_le_mul_of_nonneg_right H.size ht.le, ht]
  linarith [height_lower (u := u)]

theorem height_upper : (height u : ℝ) * (10^8 * log u) ≤ u^2 := by
  have ht := H.logpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem height_sq : (height u : ℝ) ≤ u^2 := by
  have h : 1 ≤ 10^8 * log u := by linarith [H.logs]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans H.height_upper

theorem splits_upper : (splits u : ℝ) * (4 * log u) ≤ u := by
  have hu := H.pos
  have ht := H.logpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem splits_lower : u ≤ (splits u : ℝ) * (8 * log u) := by
  have ht := H.logpos
  have h := (div_lt_iff₀ (show 0 < 4 * log u by positivity)).mp
    (show u / (4 * log u) < (splits u : ℝ) + 1 from Nat.lt_floor_add_one _)
  linarith only [h, H.gap, ht]

theorem pattern_bound :
    (u^2)^(splits u) * (1 + (u^2)⁻¹)^(height u) + 1 ≤ exp u := by
  have hu := H.pos
  have ha : (u^2)^(splits u) ≤ exp (u/2) := by
    rw [← exp_log (show 0 < (u^2)^(splits u) by positivity), log_pow, log_pow, exp_le_exp]
    push_cast
    linarith [H.splits_upper]
  have hb : (1 + (u^2)⁻¹)^(height u) ≤ exp 1 := by
    apply (pow_le_pow_left₀ (by positivity)
      (show 1 + (u^2)⁻¹ ≤ exp ((u^2)⁻¹) by rw [add_comm]; exact add_one_le_exp _) _).trans
    rw [← exp_nat_mul, exp_le_exp, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr H.height_sq
  have hc := mul_le_mul ha hb (by positivity) (exp_pos _).le
  rw [← exp_add] at hc
  have h1 := one_le_exp_iff.mpr (show 0 ≤ u/2+1 by linarith)
  have h2 : 2 * exp (u/2+1) ≤ exp u := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith [H.size]
  linarith only [h1,h2,hc]

theorem small_power : rate u ^ splits u ≤ exp (-(4 * (height u : ℝ))) := by
  rw [rate, ← exp_nat_mul, exp_le_exp]
  apply le_of_mul_le_mul_right _ H.logpos
  linarith only [H.height_upper, mul_le_mul_of_nonneg_left H.splits_lower H.pos.le, sq_nonneg u]

theorem small_error : error (cutoff u) (splits u) ≤ exp (-(4 * (height u : ℝ))) := by
  have hu := H.pos
  have hx : (splits u : ℝ) * log 2 ≤ u / 2000 := by
    have he : log 2 ≤ (4 * log u) / 2000 := by linarith [log_two_lt_d9, H.logs]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (splits u)), H.splits_upper]
  rw [error, cutoff, exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.height_sq
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : (0:ℝ) ≤ 2^splits u)).trans
  rw [← exp_log (show 0 < 4*u^2*2^splits u by positivity), exp_le_exp,
    log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow]
  have h4 : log 4 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  push_cast
  linarith only [hx,h4,H.gap,H.size]

theorem rare :
    (2:ℝ) ^ height u * (4 ^ height u * (rate u ^ splits u + error (cutoff u) (splits u))) ≤ 1/8 := by
  have h := add_le_add H.small_power H.small_error
  rw [← mul_assoc, ← mul_pow]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← two_mul, ← mul_assoc, le_div_iff₀ (by norm_num)]
  have h8 : (2:ℝ)*4 = 2^3 := by norm_num
  have h8' : (8:ℝ) = 2^3 := by norm_num
  rw [h8, h8', ← exp_log (show (0:ℝ) < 2 by norm_num),
    ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
    exp_le_one_iff]
  push_cast
  have h₀ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [H.height_pos,h₀, mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (height u))]

end Large
end
end LocallyRamsey.Short
