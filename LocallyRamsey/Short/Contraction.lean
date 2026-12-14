module

public import LocallyRamsey.Short.Distribution

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t : ℝ}

/-- A bound uniform in the weights, before revealing the subtree. -/
def Controls (p : RandomElement (Frame G I)) (P : FiniteLaw V) (i : I) (K a d : ℝ) :=
  ∀ f, UnitTest f → p.avg (fun L => L.score i f) ≤ K * (a * P.mean f + d)

theorem weighted_left {p : RandomElement (Frame G I)} {i : I} {K a d : ℝ}
    (h : Controls p P i K a d) (hd : 0 ≤ d) (hk : 0 ≤ K)
    {f : V → ℝ} (hf : UnitTest f) :
    p.avg (fun L => P.mean (rightTest L i f)) ≤ K * (a * edge G P f + d) := by
  rw [RandomElement.avg_mean]
  unfold edge
  rw [← P.mean_mul_const, ← P.mean_const d, ← P.mean_add, ← P.mean_mul_const]
  apply P.mean_mono
  intro y
  unfold rightTest
  rw [RandomElement.avg_mul]
  apply (mul_le_mul_of_nonneg_left (h _ (hf.restrict G y)) (hf y).1).trans
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd (hf y).2) hk]

private theorem scalar_step {z K a d e : ℝ}
    (hk : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : z ≤ K * (a * (K * (a*e + d^2)) + d^2)) :
    √z ≤ K * (a * √e + 2*d) := by
  have hk0 : 0 ≤ K := by linarith
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity, hz.trans ?_⟩
  rw [mul_pow, add_sq, mul_pow, sq_sqrt he]
  have h₁ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ K^2*d^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hk0) (sq_nonneg d)
  have h₃ : 0 ≤ K^2*(2*(a*√e)*(2*d)) := by positivity
  linarith only [h₁, h₂, h₃, show 0 ≤ K^2*d^2 by positivity]

/-- The two subtrees are independent after fixing the common law.
Cauchy–Schwarz introduces just one square root. -/
theorem branch_fixed {p : RandomElement (Frame G I)} {i : I} {K a d : ℝ}
    (h : Controls p P i K a (d^2)) (hk : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 0 ≤ d) {f : V → ℝ} (hf : UnitTest f) :
    (twins p).avg (fun T => T.score (i,true) f) ≤ K * (a * √(edge G P f) + 2*d) := by
  have hk0 : 0 ≤ K := by linarith
  let F := fun T : Frame G (I × Bool) => T.score (i,true) f
  have h0 := (twins p).law.sq_mean_le_mean_sq fun j => F ((twins p).value j)
  have h1 : (twins p).avg (fun T => F T ^ 2) ≤ K * (a * (K * (a*edge G P f + d^2)) + d^2) := by
    rw [twins_avg]
    calc
      _ ≤ p.avg (fun L => K * (a * P.mean (rightTest L i f) + d^2)) := by
        apply p.avg_mono
        intro L
        refine le_trans (p.avg_mono ?_) (h _ (unit_right L i hf))
        intro R
        have e := (join_unit L R i true f hf).1
        change joinScore L R i true f ^ 2 ≤ _
        have hu : joinScore L R i true f ≤ √(R.score i (rightTest L i f)) := min_le_right _ _
        exact (pow_le_pow_left₀ e hu 2).trans_eq (sq_sqrt (R.unit i _ (unit_right L i hf)).1)
      _ ≤ _ := by
        rw [RandomElement.avg_mul, RandomElement.avg_add, RandomElement.avg_mul,
          RandomElement.avg_const]
        exact mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left (weighted_left h (sq_nonneg d) hk0 hf) ha) _) hk0
  have hs := scalar_step hk ha ha' hd (edge_nonneg G P hf) h1
  exact le_trans (le_sqrt_of_sq_le h0) hs

theorem branch {j : ℕ} (r : Rule G P B η t) {K : ℝ}
    (p : ChangeAt P B → RandomElement (Frame G I)) (i : I)
    (h : ∀ Q, Controls (p Q) Q.val i K (η^j) (error t j))
    (hk : 1 ≤ K) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t) :
    Controls (draw r.law (fun Q => twins (p Q))) P (i,true) (K*4)
      (η^(j+1)) (error t (j+1)) := by
  intro f hf
  rw [avg_draw]
  have hk0 : 0 ≤ K := by linarith
  have hd : 0 ≤ error t (j+1) := (exp_pos _).le
  have hu := pow_le_one₀ he he' (n := j)
  calc
    _ ≤ r.law.avg (fun Q => K * (η^j * √(edge G Q.val f) + 2 * error t (j+1))) := by
      apply r.law.avg_mono
      intro Q
      have hh := h Q
      rw [error_succ t j] at hh
      exact branch_fixed hh hk (pow_nonneg he j) hu hd hf
    _ ≤ _ := by
      rw [RandomElement.avg_mul, RandomElement.avg_add, RandomElement.avg_mul,
        RandomElement.avg_const, pow_succ]
      apply (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (r.small f hf) (pow_nonneg he j)) _) hk0).trans
      have h0 : exp (-t) ≤ error t (j+1) := by
        simpa [error] using error_mono ht (Nat.zero_le (j+1))
      have h1 := mul_le_of_le_one_left (exp_pos (-t)).le hu
      have h2 := P.mean_nonneg (X := f) (fun x => (hf x).1)
      rw [mul_assoc K 4]
      apply mul_le_mul_of_nonneg_left _ hk0
      linarith only [h0,h1,hd,show 0 ≤ η^j * η * P.mean f by positivity]

end
end LocallyRamsey.Short
