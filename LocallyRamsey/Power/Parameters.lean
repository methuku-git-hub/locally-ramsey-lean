module

public import LocallyRamsey.Power.PathEstimate
public import LocallyRamsey.Power.Questions

@[expose] public section

/-! # Parameters in the two trees and the statement in terms of n

Write `v = √(log r)`. The two heights are `⌊2v/15⌋` and `⌊v²/20⌋`.
All estimates include rounding. The cutoff `10000` is used only to keep
the inequalities elementary.
-/

namespace LocallyRamsey.Power
open Real Filter
noncomputable section

def Q (v : ℝ) := 6 * v
def b (v : ℝ) := ⌊exp (v^2 - 20 * Q v)⌋₊
def q (v : ℝ) := ⌊exp (Q v)⌋₊
def k (v : ℝ) := ⌊exp (6 * Q v / 5)⌋₊
def m (v : ℝ) := Nat.sqrt (q v)
def a (v : ℝ) := ⌊2 * v / 15⌋₊
def d (v : ℝ) := ⌊v^2 / 20⌋₊

private theorem floor_exp_lower {x : ℝ} (hx : 1 ≤ x) :
    exp (x-1) ≤ (⌊exp x⌋₊ : ℝ) := by
  have h₁ : 1 ≤ exp (x-1) := one_le_exp_iff.mpr (by linarith)
  have h₂ : exp (x-1) * 2 ≤ exp x := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos (x-1)).le
    rwa [← exp_add, sub_add_cancel] at h
  linarith [Nat.lt_floor_add_one (exp x)]

private theorem first_size {v : ℝ} (hv : 10000 ≤ v) :
    exp (v^2*v/8) ≤ ((b v ^ a v : ℕ) : ℝ) := by
  have h₁ : 13/100 * v ≤ (a v : ℝ) := by
    unfold a
    linarith [Nat.lt_floor_add_one (2*v/15)]
  have h₂ : exp (97/100 * v^2) ≤ (b v : ℝ) := by
    unfold b Q
    apply le_trans _ (floor_exp_lower (by nlinarith : 1 ≤ v^2 - 20 * (6*v)))
    exact exp_le_exp.mpr (by nlinarith)
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h₂ (a v))
  rw [← exp_nat_mul, exp_le_exp]
  have hp : 0 ≤ v^2*v := mul_nonneg (sq_nonneg _) (by linarith)
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg v)]

private theorem second_size {v : ℝ} (hv : 10000 ≤ v) :
    exp (v^2*v/8) ≤ ((m v ^ d v : ℕ) : ℝ) := by
  have h₁ : 49/1000 * v^2 ≤ (d v : ℝ) := by
    unfold d
    nlinarith [Nat.lt_floor_add_one (v^2/20)]
  have hm : ⌊exp (3*v-1)⌋₊ ≤ m v := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have hf := Nat.floor_le (exp_pos (3*v-1)).le
    apply (mul_le_mul hf hf (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp, Q]
    linarith
  have h₂ : exp (14/5 * v) ≤ (m v : ℝ) :=
    (exp_le_exp.mpr (by linarith : 14/5 * v ≤ (3*v-1)-1)).trans
      ((floor_exp_lower (by linarith)).trans (by exact_mod_cast hm))
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h₂ (d v))
  rw [← exp_nat_mul, exp_le_exp]
  have hp : 0 ≤ v := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁ hp, mul_nonneg (sq_nonneg v) hp]

private theorem first_independence {v : ℝ} (hv : 10000 ≤ v) :
    ((k v ^ a v : ℕ) : ℝ) < exp (v^2) := by
  rw [Nat.cast_pow]
  have hp : 0 < v := by linarith
  have hk : (k v : ℝ) ≤ exp (6 * Q v / 5) := Nat.floor_le (exp_pos _).le
  refine lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hk (a v)) ?_
  rw [← exp_nat_mul, exp_lt_exp, Q]
  have ha : (a v : ℝ) ≤ 2 * v / 15 := Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right ha hp.le, sq_pos_of_pos hp]

/-- The two probabilistic statements required from Sections 1–5. -/
def TreeInput (n : ℕ) (v : ℝ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    Mixed (dense G (b v) (k v)) (sparse G (q v) (Q v)) (a v+d v) Set.univ

def BranchInput (n r : ℕ) (v : ℝ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) (f : Path (q v) (d v) ↪ Fin n),
    Good (sparse G (q v) (Q v)) f → PathInput G f (m v) r (Q v)

theorem finite_lower {n r : ℕ} (hr : 0 < r) (hv : 10000 ≤ √(log (r : ℝ)))
    (trees : TreeInput n (√(log (r : ℝ)))) (path : BranchInput n r (√(log (r : ℝ)))) :
    (1 : ℝ)/8 * log (r : ℝ) ^ (3/2 : ℝ) ≤ log (threshold n r : ℝ) := by
  set v := √(log (r : ℝ))
  have he : v^2 = log (r : ℝ) := sq_sqrt (log_natCast_nonneg r)
  have he' : exp (v^2) = (r : ℝ) := by rw [he, exp_log (by positivity)]
  have hd : 0 < d v := Nat.floor_pos.mpr (by nlinarith)
  have hq : 60000 ≤ Q v := by unfold Q; linarith
  have h₁ : exp (20*d v) ≤ (r : ℝ) := by
    apply le_trans _ he'.le
    rw [exp_le_exp]
    have ha : (d v : ℝ) ≤ v^2 / 20 := Nat.floor_le (by positivity)
    linarith
  have h₂ : k v ^ a v < r := by
    exact_mod_cast (first_independence hv).trans_eq he'
  have h := threshold_from_trees hd (Nat.sqrt_le_self (q v)) h₁ hq h₂ trees path
  have h₃ : exp (v^2*v/8) ≤ (threshold n r : ℝ) := by
    apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr h.le)
    rw [Nat.cast_min]
    exact le_min (first_size hv) (second_size hv)
  have hs := log_le_log (exp_pos _) h₃
  rw [log_exp, he] at hs
  have hpos : 0 < log (r : ℝ) := by rw [← he]; nlinarith
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add hpos, rpow_one, ← sqrt_eq_rpow]
  unfold v at hs
  linarith

/-- The remaining tree construction, quantified only in the parameter
range used by the proof. -/
def SamplingTrees : Prop :=
  ∀ᶠ n : ℕ in atTop, TreeInput n (√(log (target n : ℝ)))

/-- The remaining restriction and sampling argument for the second tree. -/
def SamplingBranches : Prop :=
  ∀ᶠ n : ℕ in atTop, BranchInput n (target n) (√(log (target n : ℝ)))

theorem lower_of_sampling (trees : SamplingTrees) (path : SamplingBranches) : LowerEstimate := by
  have hg : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [trees, path, hg.eventually_ge_atTop (10000^2),
    target_tendsto_atTop.eventually_ge_atTop 1] with n ht hp hlog hr
  have hx : 0 < log (n : ℝ) := by
    by_contra! h
    have hzero := le_antisymm h (log_natCast_nonneg n)
    rw [hzero, log_zero] at hlog
    norm_num at hlog
  have hle : log (n : ℝ) ≤ (target n : ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [logb, le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
    nlinarith [log_two_lt_d9]
  have he := log_le_log hx hle
  have hv := (le_sqrt (by norm_num : (0 : ℝ) ≤ 10000) (log_natCast_nonneg (target n))).mpr
    (hlog.trans he)
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) he (by norm_num : (0 : ℝ) ≤ 3/2))
    (by norm_num : (0 : ℝ) ≤ 1/8)).trans (finite_lower hr hv ht hp)

/-- The statement in terms of `n`, with the two missing inputs explicit. -/
theorem bounds_of_sampling (trees : SamplingTrees) (path : SamplingBranches) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 : ℝ)/8 * (log (log (n : ℝ))) ^ (3/2 : ℝ) ≤ log (threshold n (target n) : ℝ) ∧
      log (threshold n (target n) : ℝ) ≤ C * (log (log (n : ℝ)))^2 :=
  ⟨80, eventually_atTop.mp ((lower_of_sampling trees path).and logarithmic_upper)⟩

theorem alon_sudakov_of_sampling (trees : SamplingTrees) (path : SamplingBranches) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      ¬ IsLocallyRamsey G ⌈(log (n : ℝ))^100⌉₊ ⌈log (n : ℝ)⌉₊ :=
  eventually_atTop.mp (alon_sudakov_of_lower (lower_of_sampling trees path))

end
end LocallyRamsey.Power
