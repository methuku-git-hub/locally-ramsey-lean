module

public import LocallyRamsey.Short.Stability

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ}

theorem mean_cauchy (p : FiniteLaw Z) {x y z : Z → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (h : ∀ i, z i ^ 2 ≤ x i * y i) :
    p.mean z ^ 2 ≤ p.mean x * p.mean y := by
  have h1 : p.mean z ≤ √(p.mean x) * √(p.mean y) := by
    apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ
      (fun i => mul_nonneg (p.nonneg i) (hx i)) (fun i => mul_nonneg (p.nonneg i) (hy i)))
    apply sum_le_sum
    intro i _
    rw [← sqrt_mul (mul_nonneg (p.nonneg i) (hx i))]
    apply le_sqrt_of_sq_le
    rw [mul_pow,mul_mul_mul_comm (p.prob i) (x i),← sq]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have h2 : -p.mean z ≤ √(p.mean x) * √(p.mean y) := by
    unfold FiniteLaw.mean
    rw [← sum_neg_distrib]
    apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ
      (fun i => mul_nonneg (p.nonneg i) (hx i)) (fun i => mul_nonneg (p.nonneg i) (hy i)))
    apply sum_le_sum
    intro i _
    rw [← sqrt_mul (mul_nonneg (p.nonneg i) (hx i))]
    apply le_sqrt_of_sq_le
    rw [neg_sq,mul_pow,mul_mul_mul_comm (p.prob i) (x i),← sq]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have t := pow_le_pow_left₀ (abs_nonneg (p.mean z))
    (abs_le.mpr ⟨neg_le.mp h2,h1⟩) 2
  rwa [sq_abs, mul_pow, sq_sqrt (p.mean_nonneg hx), sq_sqrt (p.mean_nonneg hy)] at t

theorem mean_root_sum (p : FiniteLaw Z) {f g : Z → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    p.mean (fun i => √(f i)) ^ 2 + p.mean (fun i => √(g i)) ^ 2 ≤
    p.mean (fun i => √(f i + g i)) ^ 2 := by
  let x := fun i => √(f i + g i)
  have hn (i : Z) : 0 ≤ x i := sqrt_nonneg _
  have split (u : Z → ℝ) (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ f i + g i) :
      p.mean (fun i => √(u i))^2 ≤ p.mean x * p.mean (fun i => u i / x i) := by
    apply mean_cauchy p hn (fun i => div_nonneg (hu i) (hn i))
    intro i
    rw [sq_sqrt (hu i)]
    by_cases hx : 0 < f i + g i
    · exact (mul_div_cancel₀ _ (sqrt_pos.mpr hx).ne').ge
    · exact ((h i).trans (not_lt.mp hx)).trans (mul_nonneg (hn i) (div_nonneg (hu i) (hn i)))
  have he (i : Z) : f i / x i + g i / x i = x i := by
    rw [← add_div, ← show x i ^ 2 = f i + g i from sq_sqrt (add_nonneg (hf i) (hg i))]
    by_cases h : x i = 0
    · simp [h]
    · rw [sq, mul_div_cancel_right₀ _ h]
  have t := add_le_add (split f hf (fun i => le_add_of_nonneg_right (hg i)))
    (split g hg (fun i => le_add_of_nonneg_left (hf i)))
  rw [← mul_add, ← FiniteLaw.mean_add, show (fun i => f i / x i + g i / x i) = x from funext he,
    ← sq] at t
  exact t

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

def avoid (Q : FiniteLaw V) (z : Z) (x : V) :=
  Q.mean fun y => if G.Adj y x then 0 else s.w z y

def cross (P Q : FiniteLaw V) (z : Z) :=
  P.mean fun x => s.w z x * s.avoid G Q z x

theorem avoid_nonneg (Q : FiniteLaw V) (z : Z) (x : V) : 0 ≤ s.avoid G Q z x :=
  Q.mean_nonneg fun y => by split; exact le_rfl; exact (s.positive z y).le

theorem cross_nonneg (P Q : FiniteLaw V) (z : Z) : 0 ≤ s.cross G P Q z :=
  P.mean_nonneg fun x => mul_nonneg (s.positive z x).le (s.avoid_nonneg G Q z x)

theorem cross_edge (P : FiniteLaw V) (z : Z) :
    s.cross G P P z + edge G P (s.w z) = s.prediction P z ^ 2 := by
  unfold cross edge prediction
  rw [← FiniteLaw.mean_add, sq, ← mean_right]
  apply congrArg P.mean
  funext x
  unfold avoid
  rw [← mul_add, ← FiniteLaw.mean_add]
  congr 1
  apply congrArg P.mean
  funext y
  unfold restrict
  split <;> simp

theorem cross_small {P : FiniteLaw V} {d : ℝ} (hd : 0 ≤ d)
    (hp : d ≤ s.law.mean (fun z => √(edge G P (s.w z)))) :
    s.law.mean (fun z => √(s.cross G P P z)) ≤ 1 - d^2/2 := by
  have h0 (z : Z) : 0 ≤ edge G P (s.w z) := by
    apply P.mean_nonneg
    intro x
    apply mul_nonneg (s.positive z x).le
    apply P.mean_nonneg
    intro y
    unfold restrict
    split; exact (s.positive z y).le; exact le_rfl
  have h := mean_root_sum s.law (s.cross_nonneg G P P) h0
  simp_rw [s.cross_edge G P, sqrt_sq (s.pred_pos P _).le, s.pred_mean P] at h
  linarith only [h,pow_le_pow_left₀ hd hp 2,
    sq_nonneg (s.law.mean (fun z => √(s.cross G P P z)) - 1)]

end Signal
end
end LocallyRamsey.Short
