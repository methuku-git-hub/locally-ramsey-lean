module

public import LocallyRamsey.Power.Tilt

@[expose] public section

/-! # Comparing two random tests

Fix the first random test produced by minimax. For an arbitrary second
random test remove the vertices at which its mean is too large. We
embed the resulting tests into a balanced change and use the first
test to control their common edge weight.
-/

namespace LocallyRamsey.Power
open Finset RandomElement
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : Bool → FiniteLaw V} {T ε : ℝ}

def mask (p : RandomElement (Test P T)) (ε : ℝ) (i : Bool) (v : V) : ℝ :=
  if bar p i v ≤ 1/ε then 1 else 0

theorem mask_mem (p : RandomElement (Test P T)) (ε : ℝ) (i : Bool) (v : V) :
    0 ≤ mask p ε i v ∧ mask p ε i v ≤ 1 := by
  unfold mask; split <;> norm_num

theorem mask_size (p : RandomElement (Test P T)) (he : 0 < ε) (i : Bool) :
    1 - ε ≤ (P i).mean (mask p ε i) := by
  have h (v : V) : 1 - mask p ε i v ≤ ε * bar p i v := by
    unfold mask
    split
    · simpa using mul_nonneg he.le (bar_nonneg p i v)
    · linarith [(div_lt_iff₀ he).mp (lt_of_not_ge (by assumption : ¬bar p i v ≤ 1/ε))]
  have h' := (P i).mean_mono h
  rw [mean_diff, FiniteLaw.mean_const, FiniteLaw.mean_mul_const, bar_mean] at h'
  linarith

def shared (G : SimpleGraph V) (p : RandomElement (Test P T)) (ε : ℝ)
    (x y : Test P T) :=
  clipped P G (fun i v => mask p ε i v * y.val i v * x.val i v)

theorem shared_nonneg (G : SimpleGraph V) (p : RandomElement (Test P T)) (ε : ℝ)
    (x y : Test P T) : 0 ≤ shared G p ε x y :=
  le_min zero_le_one (edgeWeight_nonneg (fun _ _ => mul_nonneg
    (mul_nonneg (mask_mem _ _ _ _).1 (dens_nonneg _ _ _)) (dens_nonneg _ _ _)) _)

/-- Restore the lost mass by adding a constant density on each side. -/
theorem restore (p : RandomElement (Test P T)) (hT : 1 ≤ T) (he : 0 < ε) :
    ∃ f : Test P T → Change P T,
      (∀ y i v, mask p ε i v * y.val i v ≤ (f y).val i v) ∧
      (∀ i v, p.avg (fun y => (f y).val i v) ≤ 1/ε + 1) := by
  let u := fun (y : Test P T) i v => mask p ε i v * y.val i v
  let c := fun y i => 1 - (P i).mean (u y i)
  have hu (y : Test P T) (i : Bool) (v : V) : 0 ≤ u y i v ∧ u y i v ≤ y.val i v :=
    ⟨mul_nonneg (mask_mem _ _ _ _).1 (dens_nonneg _ _ _),
      mul_le_of_le_one_left (dens_nonneg _ _ _) (mask_mem _ _ _ _).2⟩
  have hc (y : Test P T) (i : Bool) : 0 ≤ c y i ∧ c y i ≤ 1 := by
    have h₀ := (P i).mean_nonneg (X := u y i) fun v => (hu y i v).1
    have h₁ := (P i).mean_mono (X := u y i) fun v => (hu y i v).2
    rw [dens_mean] at h₁
    unfold c
    constructor <;> linarith
  let f : Test P T → Change P T := fun y => ⟨fun i v => u y i v + c y i, by
    refine ⟨⟨fun i v => add_nonneg (hu y i v).1 (hc y i).1, fun i v => ?_⟩, ?_⟩
    · change u y i v + c y i ≤ 2*T
      linarith [(hu y i v).2, (hc y i).2, dens_le y i v]
    · intro i
      rw [FiniteLaw.mean_add, FiniteLaw.mean_const]
      unfold c
      ring⟩
  refine ⟨f, fun y i v => le_add_of_nonneg_right (hc y i).1, fun i v => ?_⟩
  change p.avg (fun y => u y i v + c y i) ≤ _
  rw [avg_add]
  apply add_le_add _ (p.avg_le (fun y => (hc y i).2))
  unfold u
  rw [avg_mul]
  change mask p ε i v * bar p i v ≤ _
  unfold mask
  split
  · rwa [one_mul]
  · rw [zero_mul]; positivity

theorem compatible {G : SimpleGraph V} {p : RandomElement (Test P T)}
    (r : RandomElement (Test P T)) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hT : 1 ≤ T) (hp : Defeats G p ε) :
    p.avg (fun x => r.avg (shared G r ε x)) ≤ 4 * ε^3 := by
  obtain ⟨f, hf, hmean⟩ := restore r hT he
  let w := fun _ : Test P T => ε/2
  have hg : 0 < 1 - r.avg w := by unfold w; rw [avg_const]; linarith
  have hR : 1 ≤ 2*T * (1-r.avg w) := by
    unfold w; rw [avg_const]; nlinarith
  have hcap (i : Bool) (v : V) : r.avg (fun y => w y * (f y).val i v) ≤ 1 := by
    unfold w
    rw [avg_mul]
    apply (mul_le_mul_of_nonneg_left (hmean i v) (by positivity : 0 ≤ ε/2)).trans
    field_simp
    nlinarith
  obtain ⟨a, ha, hc⟩ := complete_change r w f (fun _ => by unfold w; positivity) hg hR hcap
  let g := fun z : Change P T => p.avg (loss G z)
  have hg₀ (z) : 0 ≤ g z := p.le_avg (loss_nonneg _ _)
  have hg₁ (z) : g z ≤ 1 := p.avg_le (loss_le _ _)
  have h := (hc g hg₀ hg₁).1.trans
    ((a.avg_mono fun z => p.avg_mono (loss_le_cost G z)).trans (hp a ha))
  have hs (x y : Test P T) : shared G r ε x y ≤ loss G (f y) x := by
    have h₀ (i : Bool) (v : V) := mul_nonneg
      (mul_nonneg (mask_mem r ε i v).1 (dens_nonneg y i v)) (dens_nonneg x i v)
    have h₁ (i : Bool) (v : V) := mul_nonneg (dens_nonneg (f y) i v) (dens_nonneg x i v)
    have hb (i : Bool) (v : V) : mask r ε i v * y.val i v * x.val i v ≤
        1 * ((f y).val i v * x.val i v) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hf y i v) (dens_nonneg _ _ _)
    simpa [shared, loss] using clipped_le (P := P) le_rfl h₀ h₁ hb G
  unfold w at h
  rw [avg_mul] at h
  rw [avg_comm p r (shared G r ε)]
  apply r.avg_mono (f := fun y => p.avg (fun x => shared G r ε x y))
    (g := fun y => g (f y)) (fun y => p.avg_mono fun x => hs x y) |>.trans
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ε/2)).mp
  linarith

end
end LocallyRamsey.Power
