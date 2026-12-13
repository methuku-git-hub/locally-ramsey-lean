module

public import LocallyRamsey.Threshold

@[expose] public section

/-! # Conditional entropy on a finite uniform space

A variable is a function on a finite space of equally likely outcomes.
We use the sizes of its fibres, so no conditional distribution has to
be defined at a value of probability zero.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω] {α β γ δ : Type*}

/-- All outcomes giving the same observation as `ω`. -/
def cell (A : Ω → α) (ω : Ω) : Finset Ω := univ.filter fun v => A v = A ω

@[simp] theorem mem_cell (A : Ω → α) (v ω : Ω) : v ∈ cell A ω ↔ A v = A ω := by
  simp [cell]

theorem cell_pos (A : Ω → α) (ω : Ω) : 0 < ((cell A ω).card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨ω, by simp⟩

theorem cell_eq {A : Ω → α} {v ω : Ω} (h : A v = A ω) : cell A v = cell A ω := by
  simp [cell, h]

def joint (A : Ω → α) (X : Ω → β) (ω : Ω) := (A ω, X ω)

/-- The mean logarithm of the number of outcomes consistent with `A`. -/
def residual (A : Ω → α) : ℝ :=
  (∑ ω, log ((cell A ω).card : ℝ)) / Fintype.card Ω

/-- Entropy of `X` conditional on the observation `A`. -/
def entropy (X : Ω → β) (A : Ω → α) : ℝ := residual A - residual (joint A X)

theorem residual_congr {A : Ω → α} {B : Ω → β}
    (h : ∀ v ω, A v = A ω ↔ B v = B ω) : residual A = residual B := by
  have e (ω : Ω) : cell A ω = cell B ω := by ext v; simp [h v ω]
  simp only [residual, e]

theorem entropy_congr {X : Ω → α} {Y : Ω → β} {A : Ω → γ} {B : Ω → δ}
    (ha : ∀ v ω, A v = A ω ↔ B v = B ω)
    (hx : ∀ v ω, A v = A ω → (X v = X ω ↔ Y v = Y ω)) :
    entropy X A = entropy Y B := by
  unfold entropy
  rw [residual_congr ha]
  congr 1
  apply residual_congr
  intro v ω
  simp only [joint, Prod.mk.injEq, ← ha v ω]
  exact and_congr_right (hx v ω)

theorem entropy_chain (X : Ω → α) (Y : Ω → β) (A : Ω → γ) :
    entropy (joint X Y) A = entropy X A + entropy Y (joint A X) := by
  have e : residual (joint A (joint X Y)) = residual (joint (joint A X) Y) := by
    apply residual_congr
    intro v ω
    simp only [joint, Prod.mk.injEq, and_assoc]
  unfold entropy
  rw [e]
  ring

theorem entropy_nonneg (X : Ω → α) (A : Ω → β) : 0 ≤ entropy X A := by
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ Fintype.card Ω)
  refine sum_le_sum fun ω _ => log_le_log (cell_pos _ _) (Nat.cast_le.mpr (card_le_card ?_))
  intro v hv
  exact (mem_cell _ _ _).mpr (congrArg Prod.fst ((mem_cell _ _ _).mp hv))

private theorem sum_cells (A : Ω → α) (f : Ω → ℝ) :
    (∑ v, ∑ ω ∈ cell A v, f ω) = ∑ ω, (cell A ω).card * f ω := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp_rw [@eq_comm _ (A ω), ← sum_filter, sum_const, nsmul_eq_mul]

private theorem sum_cell_weights (A : Ω → α) (X : Ω → β) (w : α → β → ℝ) (v : Ω) :
    (∑ ω ∈ cell A v, w (A ω) (X ω) / (cell (joint A X) ω).card) =
      ∑ x ∈ (cell A v).image X, w (A v) x := by
  rw [← sum_fiberwise_of_maps_to (g := X) (t := (cell A v).image X)
    (fun ω h => mem_image_of_mem X h)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have hA : A y = A v := by simpa using hy
  have he : ((cell A v).filter fun ω => X ω = X y) = cell (joint A X) y := by
    ext ω
    simp [joint, hA]
  rw [he]
  calc
    _ = ∑ _ω ∈ cell (joint A X) y, w (A v) (X y) / (cell (joint A X) y).card := by
      apply sum_congr rfl
      intro ω hω
      have h := (mem_cell _ _ _).mp hω
      rw [cell_eq h, show A ω = A v from (congrArg Prod.fst h).trans hA,
        show X ω = X y from congrArg Prod.snd h]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (cell_pos _ _).ne']

/-- A bound on the mean total code weight suffices for the entropy bound. -/
theorem entropy_le_mean_cost (A : Ω → α) (X : Ω → β) (w : α → β → ℝ)
    (hp : ∀ ω, 0 < w (A ω) (X ω))
    (hw : (∑ v, ∑ x ∈ (cell A v).image X, w (A v) x) ≤ ∑ _v : Ω, (1 : ℝ)) :
    entropy X A ≤ (∑ ω, -log (w (A ω) (X ω))) / Fintype.card Ω := by
  let B := joint A X
  let f := fun ω => w (A ω) (X ω) / ((cell B ω).card : ℝ)
  have hh : (∑ ω, ((cell A ω).card : ℝ) * f ω) ≤ ∑ _ω : Ω, (1 : ℝ) := by
    rw [← sum_cells]
    exact (sum_congr rfl (fun v _ => sum_cell_weights A X w v)).trans_le hw
  have hs : (∑ ω, ((log ((cell A ω).card : ℝ) - log ((cell B ω).card : ℝ)) -
      -log (w (A ω) (X ω)))) ≤ 0 := by
    refine le_trans (b := ∑ ω, (((cell A ω).card : ℝ) * f ω - 1)) ?_
      (by rw [sum_sub_distrib]; exact sub_nonpos.mpr hh)
    refine sum_le_sum fun ω _ => ?_
    apply le_trans _ (log_le_sub_one_of_pos (mul_pos (cell_pos A ω) (div_pos (hp ω) (cell_pos B ω))))
    rw [log_mul (cell_pos _ _).ne' (div_pos (hp ω) (cell_pos B ω)).ne',
      log_div (hp ω).ne' (cell_pos _ _).ne']
    exact le_of_eq (by ring)
  rw [sum_sub_distrib, sum_sub_distrib, sub_nonpos] at hs
  unfold entropy residual
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- Each possible observation may have its own code. -/
theorem entropy_le_cost (A : Ω → α) (X : Ω → β) (w : α → β → ℝ)
    (hp : ∀ ω, 0 < w (A ω) (X ω))
    (hw : ∀ v, (∑ x ∈ (cell A v).image X, w (A v) x) ≤ 1) :
    entropy X A ≤ (∑ ω, -log (w (A ω) (X ω))) / Fintype.card Ω :=
  entropy_le_mean_cost A X w hp (sum_le_sum fun v _ => hw v)

/-- A bound on the number of possible values in each history suffices. -/
theorem entropy_le_log [Nonempty Ω] (A : Ω → α) (X : Ω → β) {N : ℝ}
    (hN : 0 < N) (hw : ∀ v, (((cell A v).image X).card : ℝ) ≤ N) :
    entropy X A ≤ log N := by
  apply le_trans (entropy_le_cost A X (fun _ _ => 1/N) (fun _ => by positivity) ?_)
  · rw [one_div, log_inv, neg_neg, sum_const, nsmul_eq_mul, card_univ]
    exact (mul_div_cancel_left₀ _ (by positivity)).le
  · intro v
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_one hN]
    exact hw v

/-- Conditional probabilities on the uniform sample space. -/
def chance (A : Ω → α) (X : Ω → β) (a : α) (x : β) : ℝ :=
  ((univ.filter fun ω => A ω = a ∧ X ω = x).card : ℝ) /
    (univ.filter fun ω => A ω = a).card

theorem chance_eq (A : Ω → α) (X : Ω → β) (ω : Ω) :
    chance A X (A ω) (X ω) = (cell (joint A X) ω).card / ((cell A ω).card : ℝ) := by
  simp [chance, joint, cell]

theorem chance_sum (A : Ω → α) (X : Ω → β) (a : α) (S : Finset β) :
    (∑ x ∈ S, chance A X a x) ≤ 1 := by
  let T := univ.filter fun ω => A ω = a
  have e (x : β) : (univ.filter fun ω => A ω = a ∧ X ω = x) = T.filter fun ω => X ω = x := by
    ext ω
    simp [T]
  simp only [chance, ← sum_div, e, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter T S X]
  change ((T.filter fun ω => X ω ∈ S).card : ℝ) / T.card ≤ 1
  have h : ((T.filter fun ω => X ω ∈ S).card : ℝ) ≤ T.card := by
    exact_mod_cast card_filter_le T _
  exact (div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ T.card)).trans
    (div_self_le_one _)

theorem entropy_eq_cost (X : Ω → β) (A : Ω → α) :
    entropy X A = (∑ ω, -log (chance A X (A ω) (X ω))) / Fintype.card Ω := by
  unfold entropy residual
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [chance_eq, log_div (cell_pos _ _).ne' (cell_pos _ _).ne', neg_sub]

/-- Revealing a finer observation reduces conditional entropy on average. -/
theorem entropy_condition (X : Ω → β) {A : Ω → α} {B : Ω → γ} (f : γ → α)
    (hf : ∀ ω, f (B ω) = A ω) : entropy X B ≤ entropy X A := by
  refine le_trans (entropy_le_cost B X (fun b x => chance A X (f b) x) ?_
    (fun _ => chance_sum _ _ _ _)) ?_
  · intro ω
    rw [hf, chance_eq]
    exact div_pos (cell_pos _ _) (cell_pos _ _)
  · simp only [hf, entropy_eq_cost, le_refl]

private theorem residual_index {ι δ : Type*} [Fintype ι] [Nonempty ι]
     (D : ι → Ω → δ) :
    (Fintype.card ι : ℝ) * residual (fun p : ι × Ω => (p.1, D p.1 p.2)) =
      ∑ j, residual (D j) := by
  have ec (i : ι) (ω : Ω) : cell (fun p : ι × Ω => (p.1, D p.1 p.2)) (i, ω) =
      ({i} : Finset ι) ×ˢ cell (D i) ω := by
    ext ⟨j, v⟩
    simp only [mem_cell, mem_product, mem_singleton, Prod.mk.injEq]
    exact and_congr_right fun h => by subst j; rfl
  unfold residual
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  simp only [ec, card_product, card_singleton, one_mul]
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

/-- After revealing a uniform independent index and the observation for
that index, the conditional entropy is the average of the separate ones. -/
theorem entropy_index {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Ω → β) (A : ι → Ω → α) :
    (Fintype.card ι : ℝ) * entropy (fun p : ι × Ω => X p.1 p.2)
      (fun p => (p.1, A p.1 p.2)) = ∑ j, entropy (X j) (A j) := by
  have ee : residual (joint (fun p : ι × Ω => (p.1, A p.1 p.2)) (fun p => X p.1 p.2)) =
      residual (fun p : ι × Ω => (p.1, joint (A p.1) (X p.1) p.2)) := by
    apply residual_congr
    intro v ω
    simp only [joint, Prod.mk.injEq, and_assoc]
  simp only [entropy, mul_sub, ee, sum_sub_distrib]
  exact congrArg₂ (· - ·) (residual_index A) (residual_index (fun j => joint (A j) (X j)))

end
end LocallyRamsey.Power
