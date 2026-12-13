module

public import LocallyRamsey.Power.Compatibility

@[expose] public section

/-! # Turning a random test into a change of measure

On either side, remove the vertices where the second test has large mean,
then divide by the larger of one and the mean of the first test.
This keeps the pointwise means at most one. We can normalize both sides
simultaneously on the outcomes retaining at least half their mass.
-/

namespace LocallyRamsey.Power
open RandomElement Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : Bool → FiniteLaw V} {T ε : ℝ}

def trimmed (p r : RandomElement (Test P T)) (ε : ℝ) (x : Test P T) (i : Bool) (v : V) :=
  (1 / max 1 (bar p i v)) * (mask r ε i v * x.val i v)

def retained (p r : RandomElement (Test P T)) (ε : ℝ) (x : Test P T) (i : Bool) :=
  (P i).mean (trimmed p r ε x i)

variable (p r : RandomElement (Test P T))

theorem trim_bounds (ε : ℝ) (x : Test P T) (i : Bool) (v : V) :
    0 ≤ trimmed p r ε x i v ∧ trimmed p r ε x i v ≤ mask r ε i v * x.val i v ∧
    mask r ε i v * x.val i v ≤ x.val i v := by
  have hp : 0 < max 1 (bar p i v) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := mul_nonneg (mask_mem r ε i v).1 (dens_nonneg x i v)
  exact ⟨mul_nonneg (by positivity) h,
    mul_le_of_le_one_left h ((div_le_one hp).mpr (le_max_left _ _)),
    mul_le_of_le_one_left (dens_nonneg _ _ _) (mask_mem _ _ _ _).2⟩

theorem retained_bounds (ε : ℝ) (x : Test P T) (i : Bool) :
    0 ≤ retained p r ε x i ∧ retained p r ε x i ≤ 1 := by
  refine ⟨(P i).mean_nonneg fun v => (trim_bounds p r ε x i v).1, ?_⟩
  apply le_trans _ (dens_mean x i).le
  exact (P i).mean_mono fun v => (trim_bounds p r ε x i v).2.1.trans (trim_bounds p r ε x i v).2.2

theorem trim_average (ε : ℝ) (i : Bool) (v : V) :
    mask r ε i v + bar p i v - 1 - max (bar p i v - 1) 0 ≤
      p.avg (fun x => trimmed p r ε x i v) ∧
    p.avg (fun x => trimmed p r ε x i v) ≤ 1 := by
  unfold trimmed
  rw [avg_mul, avg_mul]
  change _ ≤ 1 / max 1 (bar p i v) * (mask r ε i v * bar p i v) ∧
    1 / max 1 (bar p i v) * (mask r ε i v * bar p i v) ≤ _
  obtain ⟨hl, hu⟩ := mask_mem r ε i v
  have hn := bar_nonneg p i v
  rcases le_total (bar p i v) 1 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : bar p i v - 1 ≤ 0)]
    constructor <;> nlinarith
  · have hp : 0 < bar p i v := by linarith
    rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ bar p i v - 1),
      show 1 / bar p i v * (mask r ε i v * bar p i v) = mask r ε i v by field_simp]
    exact ⟨by linarith, hu⟩

theorem retained_mean {G : SimpleGraph V} (hT : 1 ≤ T) (he : 0 < ε)
    (hp : Defeats G p ε) (i : Bool) :
    1 - ε - 4*ε^4 ≤ p.avg (fun x => retained p r ε x i) := by
  have h := (P i).mean_mono fun v => (trim_average p r ε i v).1
  rw [mean_diff, mean_diff, FiniteLaw.mean_add, bar_mean, FiniteLaw.mean_const] at h
  unfold retained
  rw [avg_mean p (P i) (fun x => trimmed p r ε x i)]
  linarith [mask_size r he i, excess_small hT hp i]

def minMass (ε : ℝ) (x : Test P T) :=
  min (retained p r ε x false) (retained p r ε x true)

def assign (ε : ℝ) (x : Test P T) :=
  if 1/2 ≤ minMass p r ε x then (1 - ε) * minMass p r ε x else 0

theorem assign_bounds (he : 0 < ε) (he' : ε ≤ 1/10) (x : Test P T) :
    0 ≤ assign p r ε x ∧ assign p r ε x ≤ 1 - ε ∧
    1 - ε - 2 * (2 - retained p r ε x false - retained p r ε x true) ≤ assign p r ε x := by
  obtain ⟨hf, hf'⟩ := retained_bounds p r ε x false
  obtain ⟨ht, ht'⟩ := retained_bounds p r ε x true
  have h : 0 ≤ minMass p r ε x := le_min hf ht
  have h₁ : minMass p r ε x ≤ 1 := (min_le_left _ _).trans hf'
  have h₂ : retained p r ε x false + retained p r ε x true - 1 ≤ minMass p r ε x :=
    le_min (by linarith) (by linarith)
  unfold assign
  split <;> constructor <;> try constructor
  all_goals nlinarith

theorem missing_mass {G : SimpleGraph V} (hT : 1 ≤ T) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : Defeats G p ε) :
    ε ≤ 1 - p.avg (assign p r ε) ∧ 1 - p.avg (assign p r ε) ≤ 6 * ε := by
  have h := p.avg_mono fun x => (assign_bounds p r he he' x).2.2
  rw [avg_sub, avg_const, avg_mul, avg_sub, avg_sub, avg_const] at h
  have hs : ε^4 ≤ ε / 16 := by
    have h₃ := pow_le_pow_left₀ he.le he' 3
    linarith [mul_le_mul_of_nonneg_left h₃ he.le]
  constructor
  · linarith [p.avg_le (f := assign p r ε) fun x => (assign_bounds p r he he' x).2.1]
  · linarith [retained_mean p r hT he hp false, retained_mean p r hT he hp true]

end
end LocallyRamsey.Power
