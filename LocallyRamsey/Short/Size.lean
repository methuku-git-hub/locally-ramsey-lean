module

public import LocallyRamsey.Short.Distribution

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t : ℝ}

def hit (x : V) (L : Frame G I) : ℝ := if x ∈ L.vertices then 1 else 0

omit [Fintype V] in
theorem hit_join (x : V) (L R : Frame G I) :
    hit x (join L R) = hit x L + hit x R - hit x L * hit x R := by
  simp only [hit, join, mem_union]
  split_ifs <;> first | norm_num; done | tauto

omit [Fintype V] in
theorem twins_hit (x : V) (p : RandomElement (Frame G I)) :
    (twins p).avg (hit x) = 2 * p.avg (hit x) - (p.avg (hit x))^2 := by
  rw [twins_avg]
  simp_rw [hit_join, RandomElement.avg_sub, RandomElement.avg_add,
    RandomElement.avg_const, RandomElement.avg_mul]
  have eq : p.avg (fun L => hit x L * p.avg (hit x)) = p.avg (hit x) * p.avg (hit x) := by
    simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]
  rw [eq]
  ring

/-- Two one-point bounds suffice to account for repeated vertices. -/
def Size (p : RandomElement (Frame G I)) (P : FiniteLaw V) (a δ : ℝ) : Prop :=
  ∀ x, (a - a^2*δ) * P.prob x ≤ p.avg (hit x) ∧ p.avg (hit x) ≤ a * P.prob x

theorem size_step {a δ : ℝ} (r : Rule G P B η t)
    (p : ChangeAt P B → RandomElement (Frame G I))
    (h : ∀ Q, Size (p Q) Q.val a δ)
    (hδ : ∀ Q : ChangeAt P B, ∀ x, Q.val.prob x ≤ δ) :
    Size (draw r.law (fun Q => twins (p Q))) P (a*2) δ := by
  intro x
  rw [avg_draw, ← r.mean x, ← RandomElement.avg_mul, ← RandomElement.avg_mul]
  constructor
  · apply r.law.avg_mono
    intro Q
    rw [twins_hit]
    have h₀ : 0 ≤ (p Q).avg (hit x) :=
      (p Q).le_avg fun L => by unfold hit; split <;> norm_num
    have h₁ := pow_le_pow_left₀ h₀ (h Q x).2 2
    have h₂ := mul_le_mul_of_nonneg_left (hδ Q x) (show 0 ≤ a^2 * Q.val.prob x by
      exact mul_nonneg (sq_nonneg _) (Q.val.nonneg _))
    have h₃ : 0 ≤ a^2 * Q.val.prob x * δ := mul_nonneg
      (mul_nonneg (sq_nonneg _) (Q.val.nonneg _)) ((Q.val.nonneg x).trans (hδ Q x))
    linarith only [h₁, h₂, h₃, (h Q x).1]
  · apply r.law.avg_mono
    intro Q
    rw [twins_hit]
    linarith only [(h Q x).2, sq_nonneg ((p Q).avg (hit x))]

theorem size_mean {a δ : ℝ} {p : RandomElement (Frame G I)} (h : Size p P a δ) :
    a - a^2 * δ ≤ p.avg (fun L => (L.vertices.card : ℝ)) := by
  have he (L : Frame G I) : (L.vertices.card : ℝ) = ∑ x, hit x L := by
    simp [hit]
  simp_rw [he]
  rw [avg_sum p univ hit]
  have hs := sum_le_sum (s := univ) fun x _ => (h x).1
  rwa [← mul_sum, P.total, mul_one] at hs

end
end LocallyRamsey.Short
