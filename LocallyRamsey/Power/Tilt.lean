module

public import LocallyRamsey.Power.PairPayoffs

@[expose] public section

/-! # A test which defeats every change has almost uniform mean -/

namespace LocallyRamsey.Power
open Finset RandomElement
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : Bool → FiniteLaw V} {T ε : ℝ}

theorem mean_diff (D : FiniteLaw V) (u v : V → ℝ) :
    D.mean (fun x => u x - v x) = D.mean u - D.mean v := by
  simp only [FiniteLaw.mean, mul_sub, sum_sub_distrib]

theorem mean_le_const (D : FiniteLaw V) {f : V → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) :
    D.mean f ≤ c := (D.mean_mono h).trans_eq (D.mean_const c)

theorem mean_scaling (D : FiniteLaw V) (u : V → ℝ) (c : ℝ) :
    D.mean (fun x => u x / c) = D.mean u / c := by
  simp only [FiniteLaw.mean, mul_div_assoc, sum_div]

theorem mean_factor (D : FiniteLaw V) (u : V → ℝ) (c : ℝ) :
    D.mean (fun x => u x * c) = D.mean u * c := by
  simp only [FiniteLaw.mean, ← mul_assoc, sum_mul]

private theorem against_tilt {G : SimpleGraph V} {p : RandomElement (Test P T)}
    (hT : 1 ≤ T) (hp : Defeats G p ε) (z : Change P T) (hz : ∀ i v, z.val i v ≤ 2) :
    p.avg (cost G z) ≤ 4*ε^4 := by
  let y : Change P T := ⟨fun i v => 2 - z.val i v, by
    refine ⟨⟨fun i v => sub_nonneg.mpr (hz i v), fun i v => ?_⟩, fun i => ?_⟩
    · change 2 - z.val i v ≤ 2*T
      linarith [dens_nonneg z i v]
    · rw [mean_diff, FiniteLaw.mean_const, dens_mean]
      norm_num⟩
  let a := mix (pureChoice z) (pureChoice y) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have ha : Preserves a := by
    intro i
    unfold a
    rw [avg_mix, avg_pure, avg_pure]
    unfold coordinate y
    dsimp
    ring
  have h := hp a ha
  unfold a at h
  rw [avg_mix, avg_pure, avg_pure] at h
  linarith [p.le_avg (f := cost G y) (cost_nonneg G y)]

/-- We only use the contribution from the positive tilt, which costs a
factor of two in this intermediate estimate. -/
theorem excess_small {G : SimpleGraph V} {p : RandomElement (Test P T)}
    (hT : 1 ≤ T) (hp : Defeats G p ε) (i : Bool) :
    (P i).mean (fun v => max (bar p i v - 1) 0) ≤ 4 * ε^4 := by
  let S := fun j v => if 1 < bar p j v then (1 : ℝ) else 0
  let c := fun j => (P j).mean (S j)
  let u := fun j v => (1 - c j) + S j v
  have h₀ (j : Bool) : 0 ≤ c j := (P j).mean_nonneg (fun v => by unfold S; split <;> norm_num)
  have h₁ (j : Bool) : c j ≤ 1 := mean_le_const (P j) (fun v => by unfold S; split <;> norm_num)
  have hu (j : Bool) (v : V) : 0 ≤ u j v ∧ u j v ≤ 2 := by
    unfold u S
    split <;> constructor <;> linarith [h₀ j, h₁ j]
  let z : Change P T := ⟨u, by
    refine ⟨⟨fun j v => (hu j v).1, fun j v => (hu j v).2.trans (by change 2 ≤ 2*T; linarith)⟩, ?_⟩
    intro j
    unfold u
    rw [FiniteLaw.mean_add, FiniteLaw.mean_const]
    exact sub_add_cancel _ _⟩
  have hz := against_tilt hT hp z (fun j v => (hu j v).2)
  have hd (x : Test P T) : (P i).mean (fun v => u i v * x.val i v) - 1 ≤ cost G z x :=
    (le_abs_self _).trans (deviation_le_cost G z x i)
  have h := (p.avg_mono hd).trans hz
  have he (v : V) : p.avg (fun x => u i v * x.val i v) =
      (1 - c i) * bar p i v + (S i v + max (bar p i v - 1) 0) := by
    rw [avg_mul]
    change u i v * bar p i v = _
    unfold u S
    split
    · rw [max_eq_left (by linarith : 0 ≤ bar p i v - 1)]; ring
    · rw [max_eq_right (by linarith : bar p i v - 1 ≤ 0)]; ring
  rw [avg_sub, avg_const, avg_mean p (P i) (fun x v => u i v * x.val i v)] at h
  simp_rw [he] at h
  rw [FiniteLaw.mean_add, FiniteLaw.mean_mul_const, bar_mean, FiniteLaw.mean_add] at h
  unfold c at h
  linarith

end
end LocallyRamsey.Power
