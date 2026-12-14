module

public import LocallyRamsey.Short.Calibration

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I : Type} [Fintype V] [Fintype Z] [Fintype I] {T : ℝ}

theorem mean_sub (q : FiniteLaw I) (f g : I → ℝ) :
    q.mean (fun i => f i - g i) = q.mean f - q.mean g := by
  simp only [FiniteLaw.mean, mul_sub, sum_sub_distrib]

theorem mean_right (q : FiniteLaw I) (f : I → ℝ) (c : ℝ) :
    q.mean (fun i => f i * c) = q.mean f * c := by
  simp only [FiniteLaw.mean, sum_mul, mul_assoc]

namespace Signal
variable (s : Signal V Z T) {P : FiniteLaw V} {A ε : ℝ}

def linear (P : FiniteLaw V) (x : V) : ℝ :=
  s.law.mean fun z => s.w z x * log (s.prediction P z)

theorem linear_mean (P Q : FiniteLaw V) :
    Q.mean (s.linear P) =
    s.law.mean (fun z => s.prediction Q z * log (s.prediction P z)) := by
  unfold linear
  rw [mean_comm Q s.law (fun x z => s.w z x * log (s.prediction P z))]
  simp_rw [mean_right]
  rfl

theorem shifted_variation (P Q : FiniteLaw V) (ε : ℝ) :
    ε * (s.shifted P).law.mean (fun z => |Q.mean ((s.shifted P).w z) - 1|) ≤
      s.energy Q - Q.mean (s.linear P) + 2*ε^2 := by
  have eq : (s.shifted P).law.mean (fun z => |Q.mean ((s.shifted P).w z) - 1|) =
      s.law.mean (fun z => |s.prediction Q z - s.prediction P z|) := by
    have he (z : Z) : Q.mean ((s.shifted P).w z) = s.prediction Q z / s.prediction P z := by
      simp only [FiniteLaw.mean, shifted, prediction, ← mul_div_assoc, ← sum_div]
    simp_rw [he]
    unfold FiniteLaw.mean
    apply sum_congr rfl
    intro z _
    change s.law.prob z * s.prediction P z * _ = _
    rw [mul_assoc]
    have h := s.pred_pos P z
    dsimp only
    rw [div_sub_one h.ne', abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
  rw [eq, ← FiniteLaw.mean_mul_const]
  apply (s.law.mean_mono (fun z => entropy_gap (s.pred_pos Q z) (s.pred_pos P z) ε)).trans
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, mean_sub, mean_sub,
    FiniteLaw.mean_mul_const, FiniteLaw.mean_add, s.pred_mean, s.pred_mean,
    linear_mean, energy]
  linarith

/-- An arbitrary random likelihood of mean one at each vertex. The
reference law of the next observation hardly changes on average. -/
theorem stable_step (q : FiniteLaw I) (f : I → V → ℝ) (hf : ∀ i x, 0 < f i x)
    (hm : ∀ i, 0 < P.mean (f i)) (havg : ∀ x, q.mean (fun i => f i x) = 1)
    (hcap : ∀ i x, f i x ≤ A * P.mean (f i)) (he : 0 < ε)
    (hs : ∀ Q, Dominated Q P A → s.energy Q ≤ s.energy P + ε^2) :
    q.mean (fun i => (s.shifted P).law.mean (fun z =>
      |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)|)) ≤ 3*ε := by
  let Q (i : I) := reweight P (f i) (hf i) (hm i)
  have hd (i : I) : Dominated (Q i) P A := by
    intro x
    change P.prob x * f i x / P.mean (f i) ≤ _
    rw [div_le_iff₀ (hm i)]
    linarith only [mul_le_mul_of_nonneg_left (hcap i x) (P.nonneg x)]
  have eq (i : I) (g : V → ℝ) :
      P.mean (f i) * (Q i).mean g = P.mean (fun x => f i x * g x) :=
    reweight_mean P _ (hf i) (hm i) _
  have step (i : I) :
      ε * (s.shifted P).law.mean (fun z =>
        |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)|) ≤
      P.mean (f i) * (s.energy P + 3*ε^2) - P.mean (fun x => f i x * s.linear P x) := by
    have h := s.shifted_variation P (Q i) ε
    have h' := hs _ (hd i)
    have e (z : Z) :
        |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)| =
        P.mean (f i) * |(Q i).mean ((s.shifted P).w z) - 1| := by
      rw [← eq i ((s.shifted P).w z), ← mul_sub_one, abs_mul, abs_of_pos (hm i)]
    simp_rw [e]
    rw [FiniteLaw.mean_mul_const, mul_left_comm, ← eq i (s.linear P), ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hm i).le
    linarith only [h,h']
  have aux := q.mean_mono step
  rw [FiniteLaw.mean_mul_const, mean_sub, mean_right, mean_comm q P f,
    mean_comm q P (fun i x => f i x * s.linear P x)] at aux
  simp_rw [mean_right, havg, one_mul, FiniteLaw.mean_const] at aux
  rw [s.linear_mean P P] at aux
  unfold energy at aux
  apply le_of_mul_le_mul_left _ he
  linarith only [aux]

end Signal
end
end LocallyRamsey.Short
