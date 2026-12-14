module

public import LocallyRamsey.Short.Pattern

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {X Y : Type} {I V : Type} [Fintype I] [Fintype V] {G : SimpleGraph V}

/-- Conditional sampling, allowing a different finite space at each outcome. -/
def draw (p : RandomElement X) (q : X → RandomElement Y) : RandomElement Y where
  Ω := Σ i : p.Ω, (q (p.value i)).Ω
  value ij := (q (p.value ij.1)).value ij.2
  law := {
    prob := fun ij => p.law.prob ij.1 * (q (p.value ij.1)).law.prob ij.2
    nonneg := fun ij => mul_nonneg (p.law.nonneg _) ((q _).law.nonneg _)
    total := by
      rw [Fintype.sum_sigma]
      apply Eq.trans _ p.law.total
      apply sum_congr rfl
      intro i _
      change (∑ j, p.law.prob i * (q (p.value i)).law.prob j) = _
      rw [← mul_sum, (q (p.value i)).law.total, mul_one]
  }

theorem avg_draw (p : RandomElement X) (q : X → RandomElement Y) (f : Y → ℝ) :
    (draw p q).avg f = p.avg fun x => (q x).avg f := by
  unfold RandomElement.avg FiniteLaw.mean
  change (∑ ij : Σ i : p.Ω, (q (p.value i)).Ω, (p.law.prob ij.1 * (q (p.value ij.1)).law.prob ij.2) * f ((q (p.value ij.1)).value ij.2)) = _
  rw [Fintype.sum_sigma]
  simp only [mul_sum, mul_assoc]

omit [Fintype I] in
theorem avg_sum (p : RandomElement X) (S : Finset I) (f : I → X → ℝ) :
    p.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, p.avg (f i) :=
  p.law.mean_sum S fun i j => f i (p.value j)

theorem avg_sqrt (p : RandomElement X) (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) :
    p.avg (fun x => √(f x)) ≤ √(p.avg f) := by
  have h := p.law.sq_mean_le_mean_sq (fun i => √(f (p.value i)))
  simp only [sq_sqrt (hn _)] at h
  exact (le_sqrt (p.le_avg (fun _ => sqrt_nonneg _)) (p.le_avg hn)).mpr h

def twins (p : RandomElement (Frame G I)) : RandomElement (Frame G (I × Bool)) :=
  draw p fun L => p.image (join L)

omit [Fintype V] in
theorem twins_avg (p : RandomElement (Frame G I)) (f : Frame G (I × Bool) → ℝ) :
    (twins p).avg f = p.avg fun L => p.avg fun R => f (join L R) := by
  rw [twins, avg_draw]
  rfl

def edge (G : SimpleGraph V) (P : FiniteLaw V) (f : V → ℝ) :=
  P.mean (fun y => f y * P.mean (restrict G f y))

theorem edge_nonneg (G : SimpleGraph V) (P : FiniteLaw V) {f : V → ℝ} (hf : UnitTest f) :
    0 ≤ edge G P f :=
  P.mean_nonneg fun y => mul_nonneg (hf y).1
    (P.mean_nonneg fun x => (hf.restrict G y x).1)

/-- The part of Lemma 2 used in the tree. Working with weights bounded by
one absorbs the normalization of each test into an additive error. -/
def ChangeAt (P : FiniteLaw V) (B : ℝ) :=
  {Q : FiniteLaw V // ∀ x, Q.prob x ≤ B * P.prob x}

structure Rule (G : SimpleGraph V) (P : FiniteLaw V) (B η t : ℝ) where
  law : RandomElement (ChangeAt P B)
  mean : ∀ x, law.avg (fun Q => Q.val.prob x) = P.prob x
  small : ∀ f, UnitTest f →
    law.avg (fun Q => √(edge G Q.val f)) ≤ η * P.mean f + exp (-t)

theorem Rule.avg_test {P : FiniteLaw V} {B η t : ℝ} (r : Rule G P B η t) (f : V → ℝ) :
    r.law.avg (fun Q => Q.val.mean f) = P.mean f := by
  simp only [RandomElement.avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← r.mean x]
  simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]

def error (t : ℝ) (j : ℕ) : ℝ := exp (-t / 2^j)

theorem error_succ (t : ℝ) (j : ℕ) : error t j = error t (j+1) ^ 2 := by
  unfold error
  rw [sq, ← exp_add, pow_succ]
  congr 1
  ring

theorem error_mono {t : ℝ} (ht : 0 ≤ t) {j k : ℕ} (h : j ≤ k) :
    error t j ≤ error t k := by
  unfold error
  rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end
end LocallyRamsey.Short
