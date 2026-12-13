module

public import LocallyRamsey.Power.Information
public import LocallyRamsey.Power.Transversals

@[expose] public section

/-! # Detecting an unlikely event (Lemma 7)

If an event is rare for independent draws after each observation but
frequent under their joint law, the second draw gives information about
the first one. We prove the estimate directly with code weights.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {Ω α V W : Type*} [Fintype Ω]

theorem chance_nonneg (A : Ω → α) (X : Ω → V) (a : α) (x : V) :
    0 ≤ chance A X a x := by unfold chance; positivity

theorem chance_pos (A : Ω → α) (X : Ω → V) (ω : Ω) :
    0 < chance A X (A ω) (X ω) := by
  rw [chance_eq]
  exact div_pos (cell_pos _ _) (cell_pos _ _)

/-- Replacing the second variable by its conditional distribution leaves
the mean of a function of the observation and that variable unchanged. -/
theorem average_chance [Fintype W] (A : Ω → α) (Y : Ω → W) (g : α → W → ℝ) :
    (∑ ω, ∑ y, chance A Y (A ω) y * g (A ω) y) = ∑ ω, g (A ω) (Y ω) := by
  have he (v : Ω) :
      (∑ y, chance A Y (A v) y * g (A v) y) =
      ∑ ω ∈ cell A v, g (A ω) (Y ω) / (cell A ω).card := by
    rw [← sum_fiberwise (cell A v) Y]
    refine sum_congr rfl fun y _ => ?_
    let S := (cell A v).filter fun ω => Y ω = y
    have h (ω : Ω) (hω : ω ∈ S) :
        g (A ω) (Y ω) / (cell A ω).card = g (A v) y / (cell A v).card := by
      obtain ⟨ha, hy⟩ := mem_filter.mp hω
      have h' := (mem_cell _ _ _).mp ha
      rw [cell_eq h', h', hy]
    have eh : chance A Y (A v) y = (S.card : ℝ) / (cell A v).card := by
      have e : (univ.filter fun ω => A ω = A v ∧ Y ω = y) = S := by
        ext ω; simp [S]
      simp only [chance, e, cell]
    rw [eh, sum_congr (s₁ := S) rfl h, sum_const, nsmul_eq_mul]
    ring
  simp_rw [he]
  have hh : (∑ v, ∑ ω ∈ cell A v, g (A ω) (Y ω) / (cell A ω).card) =
      ∑ ω, ((cell A ω).card : ℝ) * (g (A ω) (Y ω) / (cell A ω).card) := by
    simp only [cell, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp_rw [@eq_comm _ (A ω), ← sum_filter, sum_const, nsmul_eq_mul]
  rw [hh]
  exact sum_congr rfl fun ω _ => mul_div_cancel₀ _ (cell_pos _ _).ne'

variable [Fintype V] [Fintype W]

def eventMass (A : Ω → α) (X : Ω → V) (E : α → V → W → Prop) (a : α) (y : W) : ℝ :=
  ∑ x, if E a x y then chance A X a x else 0

omit [Fintype W] in
private theorem boost_sum (A : Ω → α) (X : Ω → V) (E : α → V → W → Prop)
    (z : ℝ) (a : α) (y : W) (S : Finset V) :
    (∑ x ∈ S, chance A X a x * exp (if E a x y then z else 0) / 2) ≤
      (1 + exp z * eventMass A X E a y) / 2 := by
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_)
  · have h := chance_sum A X a univ
    refine le_trans ?_ (add_le_add_left h (exp z * eventMass A X E a y))
    unfold eventMass
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases he : E a x y
    · simp only [he, ↓reduceIte]; linarith [chance_nonneg A X a x]
    · simp [he]
  · intro x _ _
    exact mul_nonneg (chance_nonneg _ _ _ _) (exp_pos _).le

/-- Project conditional mutual information to one event. The hypothesis
uses independent draws from the two conditional laws. -/
theorem entropy_drop [Nonempty Ω] (A : Ω → α) (X : Ω → V) (Y : Ω → W)
    (E : α → V → W → Prop) (z : ℝ)
    (rare : ∀ ω, (∑ y, chance A Y (A ω) y * eventMass A X E (A ω) y) ≤ exp (-z)) :
    ((univ.filter fun ω => E (A ω) (X ω) (Y ω)).card : ℝ) / Fintype.card Ω * z - log 2 ≤
      entropy X A - entropy X (joint A Y) := by
  let w : α × W → V → ℝ := fun p x =>
    chance A X p.1 x * exp (if E p.1 x p.2 then z else 0) / 2
  have hp (ω : Ω) : 0 < w (joint A Y ω) (X ω) :=
    div_pos (mul_pos (chance_pos _ _ _) (exp_pos _)) (by norm_num)
  have hw : (∑ ω, ∑ x ∈ (cell (joint A Y) ω).image X, w (joint A Y ω) x) ≤
      ∑ _ω : Ω, (1 : ℝ) := by
    apply le_trans (sum_le_sum fun ω _ => boost_sum A X E z (A ω) (Y ω) _)
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← average_chance A Y (eventMass A X E)]
    have h := sum_le_sum (s := univ) fun ω _ => rare ω
    have hb := mul_le_mul_of_nonneg_left h (exp_pos z).le
    rw [sum_const, nsmul_eq_mul, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hb
    rw [sum_const, nsmul_eq_mul, mul_one]
    linarith
  have h := entropy_le_mean_cost _ _ w hp hw
  have he (ω : Ω) : -log (w (joint A Y ω) (X ω)) =
      -log (chance A X (A ω) (X ω)) - (if E (A ω) (X ω) (Y ω) then z else 0) + log 2 := by
    simp only [w, joint]
    rw [log_div (mul_pos (chance_pos _ _ _) (exp_pos _)).ne' (by norm_num),
      log_mul (chance_pos _ _ _).ne' (exp_pos _).ne', log_exp]
    ring
  simp_rw [he] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_univ, add_div, sub_div, mul_div_cancel_left₀ _
    (by positivity : (Fintype.card Ω : ℝ) ≠ 0)] at h
  rw [entropy_eq_cost X A, div_mul_eq_mul_div]
  linarith

variable {q : ℕ}

def lightEvent (G : SimpleGraph V) (label : V → Fin q) (L : α → V → Prop)
    (a : α) (x y : V) : Prop :=
  G.Adj y x ∧ label y ≠ label x ∧ L a x ∧ L a y

omit [Fintype W] in
private theorem pair_sum (A : Ω → α) (X : Ω → V) (G : SimpleGraph V)
    (label : V → Fin q) (L : α → V → Prop) (a : α) :
    (∑ y, chance A X a y * eventMass A X (lightEvent G label L) a y) =
    ∑ e ∈ crossEdges G label, (if L a e.1 then chance A X a e.1 else 0) *
      (if L a e.2 then chance A X a e.2 else 0) := by
  unfold eventMass crossEdges
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [lightEvent]
  by_cases h : G.Adj y x ∧ label y ≠ label x
  · by_cases hx : L a x <;> by_cases hy : L a y <;> simp [h.1, h.2, hx, hy]
  · have he : ¬(G.Adj y x ∧ label y ≠ label x ∧ L a x ∧ L a y) :=
      fun he => h ⟨he.1, he.2.1⟩
    simp only [h, he, ↓reduceIte, mul_zero]

omit [Fintype W] in
/-- The graph estimate and the entropy estimate together. Conditional on
each history, the two samples have the same marginal law. We only use
edges whose two labels are light. -/
theorem light_information [Nonempty Ω] (A : Ω → α) (X Y : Ω → V) (G : SimpleGraph V)
    (label : V → Fin q) (L : α → V → Prop) {Q : ℝ} {U : Fin q → Set V}
    (hQ : 60000 ≤ Q) (hs : sparse G q Q U) (hU : ∀ v, v ∈ U (label v))
    (heq : ∀ ω y, chance A Y (A ω) y = chance A X (A ω) y)
    (hcap : ∀ ω i, (∑ v with label v = i, if L (A ω) v then chance A X (A ω) v else 0)
      ≤ exp (-Q/32))
    (often : (0.039 : ℝ) ≤
      ((univ.filter fun ω => lightEvent G label L (A ω) (X ω) (Y ω)).card : ℝ) / Fintype.card Ω) :
    Q / 10000 ≤ entropy X A - entropy X (joint A Y) := by
  have rare (ω : Ω) : (∑ y, chance A Y (A ω) y *
      eventMass A X (lightEvent G label L) (A ω) y) ≤ exp (-(Q/310)) := by
    simp_rw [heq ω]
    rw [pair_sum, ← neg_div]
    apply light_edges_small label _ hs hU (by linarith) _ _ (hcap ω)
    · intro v
      split
      · exact chance_nonneg _ _ _ _
      · exact le_rfl
    · rw [← sum_filter]
      exact chance_sum _ _ _ _
  have h := entropy_drop A X Y (lightEvent G label L) (Q/310) rare
  have hb := mul_le_mul_of_nonneg_right often (by linarith : 0 ≤ Q / 310)
  linarith [log_two_lt_d9]

end
end LocallyRamsey.Power
