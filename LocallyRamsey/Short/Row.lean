module

public import LocallyRamsey.Short.ChooseRow
public import LocallyRamsey.Short.Refresh

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ} {A : Finset J}

theorem prod_exp_bound (f : J → ℝ) (h : ∀ j ∈ A, 0 ≤ f j) {c : ℝ}
    (hs : (∑ j ∈ A, f j) ≤ A.card + c) : (∏ j ∈ A, f j) ≤ exp c := by
  apply (prod_le_prod₀ h (fun j _ => show f j ≤ exp (f j - 1) by
    linarith only [add_one_le_exp (f j-1)])).trans
  rw [← exp_sum, exp_le_exp, sum_sub_distrib]
  simpa using (sub_le_iff_le_add'.mpr hs : (∑ j ∈ A, f j) - (A.card:ℝ) ≤ c)

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) {d : ℝ}

def adjustment (U W : FiniteLaw V) (d : ℝ) (x : V) (z : Z) :=
  s.w z x * s.avoid G W z x / s.pair G U W d z

def good (U : FiniteLaw V) (W : J → FiniteLaw V) (A : Finset J) (d : ℝ) (x : V) :=
  (∑ j ∈ A, s.law.mean (s.adjustment G U (W j) d x)) ≤ A.card

theorem adjust_pos (U W : FiniteLaw V) (hd : 0 < d) (x : V) (z : Z) :
    0 ≤ s.adjustment G U W d x z := div_nonneg
  (mul_nonneg (s.positive z x).le (s.avoid_nonneg G W z x))
  (add_nonneg (sqrt_nonneg _) hd.le)

theorem adjust_mean (U W : FiniteLaw V) (hd : 0 < d) :
    U.mean (fun x => s.law.mean (s.adjustment G U W d x)) ≤ s.law.mean (s.pair G U W d) := by
  rw [mean_comm U s.law (s.adjustment G U W d)]
  apply s.law.mean_mono
  intro z
  have he : U.mean (fun x => s.adjustment G U W d x z) = s.cross G U W z / s.pair G U W d z := by
    simp only [adjustment, cross, FiniteLaw.mean, ← mul_div_assoc, ← sum_div]
  rw [he]
  have h := s.cross_nonneg G U W z
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hd)).mpr
  unfold pair
  nlinarith only [sq_sqrt h, mul_nonneg hd.le (sqrt_nonneg (s.cross G U W z)), sq_nonneg d]

theorem bad_small (U : FiniteLaw V) (W : J → FiniteLaw V) (hd : 0 < d)
    (hs : (∑ j ∈ A, s.law.mean (s.pair G U (W j) d)) ≤
      (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d) :
    U.mean (fun x => if s.good G U W A d x then (0:ℝ) else 1) ≤ 1-2*d := by
  let a := fun j x => s.law.mean (s.adjustment G U (W j) d x)
  have h : U.mean (fun x => ∑ j ∈ A, a j x) ≤ (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d := by
    rw [U.mean_sum A a]
    exact (sum_le_sum fun j _ => s.adjust_mean G U (W j) hd).trans hs
  have h0 (x : V) : 0 ≤ ∑ j ∈ A, a j x :=
    sum_nonneg fun j _ => s.law.mean_nonneg (s.adjust_pos G U (W j) hd x)
  have ha : 0 < (A.card:ℝ) := by
    by_contra! ha
    linarith only [h,U.mean_nonneg h0,ha, mul_nonneg (Nat.cast_nonneg A.card) hd.le,hd]
  apply le_of_mul_le_mul_left _ ha
  rw [← FiniteLaw.mean_mul_const]
  apply le_trans _ (h.trans (by linarith))
  apply U.mean_mono
  intro x
  split
  · rw [mul_zero]; exact h0 x
  · rename_i hx
    rw [mul_one]
    exact (not_le.mp hx).le

/-- On each good vertex the product of the corrected row factors has
mean at most one. The factors used to correct it have exponentially
small product on average. -/
theorem row_bound [Fintype J] [DecidableEq J] (U : FiniteLaw V) (W : J → FiniteLaw V)
    (hd : 0 < d)
    (hs : (∑ j ∈ A, s.law.mean (s.pair G U (W j) d)) ≤
      (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d)
    (L : (J → Z) → V → ℝ) (h0 : ∀ z x, 0 ≤ L z x) (h1 : ∀ z, U.mean (L z) ≤ 1)
    {m : ℝ} (hm : 0 ≤ m) (hl : ∀ z x, L z x ≤ 2*m * ∏ j ∈ A, s.w (z j) x) :
    (iid J s.law).mean (fun z => U.mean (fun x =>
      if s.good G U W A d x then L z x * ∏ j ∈ A, √(s.avoid G (W j) (z j) x) else 0)) ≤
      √(2*m) * exp (-((A.card:ℝ)+1)*d) := by
  let p := iid J s.law
  let q := fun z : J → Z => ∏ j ∈ A, s.pair G U (W j) d (z j)
  let v := fun (z : J → Z) (x : V) => if s.good G U W A d x then
    2*m * ∏ j ∈ A, s.adjustment G U (W j) d x (z j) else 0
  let F := fun (z : J → Z) (x : V) => if s.good G U W A d x then
    L z x * ∏ j ∈ A, √(s.avoid G (W j) (z j) x) else 0
  have hq (j : J) (z : Z) : 0 < s.pair G U (W j) d z :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) hd
  have q0 (z : J → Z) : 0 ≤ q z := prod_nonneg fun j _ => (hq j _).le
  have v0 (z : J → Z) (x : V) : 0 ≤ v z x := by
    unfold v; split
    · exact mul_nonneg (by positivity) (prod_nonneg fun j _ => s.adjust_pos G U _ hd _ _)
    · exact le_rfl
  have hq' : p.mean q ≤ exp (2 * (-((A.card:ℝ)+1)*d)) := by
    unfold p q
    rw [iid_prod s.law A (fun j => s.pair G U (W j) d)]
    exact prod_exp_bound _ (fun j _ => s.law.mean_nonneg fun z => (hq j z).le) (by linarith)
  have hv' : p.mean (fun z => U.mean (v z)) ≤ 2*m := by
    rw [mean_comm p U v]
    apply le_trans _ (U.mean_const (2*m)).le
    apply U.mean_mono
    intro x
    by_cases hx : s.good G U W A d x
    · simp only [v,hx,ite_true,FiniteLaw.mean_mul_const]
      unfold p
      rw [iid_prod s.law A (fun j => s.adjustment G U (W j) d x)]
      apply mul_le_of_le_one_right (by positivity)
      rw [← exp_zero]
      exact prod_exp_bound _ (fun j _ => s.law.mean_nonneg (s.adjust_pos G U _ hd x))
        (by rw [add_zero]; exact hx)
    · simp only [v,hx,ite_false,FiniteLaw.mean_const]
      positivity
  have bound (z : J → Z) (x : V) :
      F z x ^ 2 ≤ L z x * (q z * v z x) := by
    by_cases hx : s.good G U W A d x
    · simp only [v,F,hx,ite_true,mul_pow,← prod_pow]
      simp_rw [sq_sqrt (s.avoid_nonneg G _ _ _)]
      have eq : q z * (∏ j ∈ A, s.adjustment G U (W j) d x (z j)) =
          (∏ j ∈ A, s.w (z j) x) * ∏ j ∈ A, s.avoid G (W j) (z j) x := by
        unfold q
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => mul_div_cancel₀ _ (hq j _).ne'
      rw [mul_left_comm (q z) (2*m), eq, ← mul_assoc (2*m), sq, mul_assoc (L z x)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl z x)
        (prod_nonneg fun j _ => s.avoid_nonneg G _ _ _)) (h0 z x)
    · simp [v,F,hx]
  have pt (z : J → Z) : U.mean (F z)^2 ≤ q z * U.mean (v z) := by
    have h := mean_cauchy U (h0 z) (fun x => mul_nonneg (q0 z) (v0 z x)) (bound z)
    rw [U.mean_mul_const] at h
    exact h.trans (mul_le_of_le_one_left (mul_nonneg (q0 z) (U.mean_nonneg (v0 z))) (h1 z))
  have h := (mean_cauchy p q0 (fun z => U.mean_nonneg (v0 z)) pt).trans
    (mul_le_mul hq' hv' (p.mean_nonneg fun z => U.mean_nonneg (v0 z)) (exp_pos _).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul, mul_comm]
  push_cast
  exact h

end Signal
end
end LocallyRamsey.Short
