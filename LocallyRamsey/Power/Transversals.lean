module

public import LocallyRamsey.Power.Trees
public import LocallyRamsey.FiniteProbability

@[expose] public section

/-! # The light labels in Lemma 7

Choose one vertex, or none, independently in each branch. We first
compute the one- and two-vertex probabilities of this experiment.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {q : ℕ} {V : Type*} [Fintype V]

private theorem one_coordinate {Z : Type*} [Fintype Z] (μ : Fin q → FiniteLaw Z)
    (i : Fin q) (X : Z → ℝ) :
    (FiniteLaw.product μ).mean (fun ω => X (ω i)) = (μ i).mean X := by
  let F := fun (j : Fin q) (x : Z) => if j = i then X x else 1
  have h := FiniteLaw.mean_product μ F
  have e (ω : Fin q → Z) : ∏ j, F j (ω j) = X (ω i) := by simp [F]
  have e' (j : Fin q) : (μ j).mean (F j) = if j = i then (μ i).mean X else 1 := by
    by_cases hj : j = i
    · subst j; simp [F]
    · simp [F, hj, FiniteLaw.mean_const]
  simpa only [e, e', prod_ite_eq', mem_univ, ↓reduceIte] using h

private theorem two_coordinates {Z : Type*} [Fintype Z] (μ : Fin q → FiniteLaw Z)
    {i j : Fin q} (hne : i ≠ j) (X Y : Z → ℝ) :
    (FiniteLaw.product μ).mean (fun ω => X (ω i) * Y (ω j)) = (μ i).mean X * (μ j).mean Y := by
  let F := fun (l : Fin q) (x : Z) => (if l = i then X x else 1) * (if l = j then Y x else 1)
  have h := FiniteLaw.mean_product μ F
  have e (ω : Fin q → Z) : ∏ l, F l (ω l) = X (ω i) * Y (ω j) := by
    simp only [F, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
  have e' (l : Fin q) : (μ l).mean (F l) =
      (if l = i then (μ i).mean X else 1) * (if l = j then (μ j).mean Y else 1) := by
    by_cases hi : l = i
    · subst l; simp [F, hne]
    by_cases hj : l = j
    · subst l; simp [F, hne.symm]
    simp [F, hi, hj, FiniteLaw.mean_const]
  simpa only [e, e', prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte] using h

/-- `w v` is the inclusion probability of vertex `v`. The remaining
probability at a label is assigned to selecting no vertex. -/
def draw (label : V → Fin q) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (cap : ∀ i, ∑ v with label v = i, w v ≤ 1) (i : Fin q) : FiniteLaw (Option V) where
  prob := fun x => Option.elim x (1 - ∑ v with label v = i, w v)
    (fun v => if label v = i then w v else 0)
  nonneg := by
    intro x
    cases x with
    | none => exact sub_nonneg.mpr (cap i)
    | some v =>
      change 0 ≤ if label v = i then w v else 0
      split
      · exact hw v
      · exact le_rfl
  total := by rw [Fintype.sum_option]; simp [sum_filter]

def pick (v : V) (x : Option V) : ℝ := if x = some v then 1 else 0

def chosen (label : V → Fin q) (ω : Fin q → Option V) : Finset V :=
  univ.filter fun v => ω (label v) = some v

theorem pick_mean (label : V → Fin q) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (cap : ∀ i, ∑ v with label v = i, w v ≤ 1) (v : V) :
    (draw label w hw cap (label v)).mean (pick v) = w v := by
  unfold FiniteLaw.mean pick
  simp [draw]

theorem picks (label : V → Fin q) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (cap : ∀ i, ∑ v with label v = i, w v ≤ 1) {x y : V} (hne : label x ≠ label y) :
    (FiniteLaw.product (draw label w hw cap)).mean
      (fun ω => pick x (ω (label x)) * pick y (ω (label y))) = w x * w y := by
  rw [two_coordinates _ hne (pick x) (pick y), pick_mean, pick_mean]

variable (label : V → Fin q) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
  (cap : ∀ i, ∑ v with label v = i, w v ≤ 1)

theorem chosen_transversal (W : Fin q → Set V) (hW : ∀ v, v ∈ W (label v))
    (ω : Fin q → Option V) : Transversal W (chosen label ω) := by
  refine ⟨label, ?_, fun v _ => hW v⟩
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  rw [he] at hx'
  exact Option.some.inj (hx'.symm.trans hy')

theorem chosen_card (ω : Fin q → Option V) :
    ((chosen label ω).card : ℝ) = ∑ v, pick v (ω (label v)) := by
  simp [chosen, pick, sum_boole]

theorem mean_size :
    (FiniteLaw.product (draw label w hw cap)).mean
      (fun ω => ((chosen label ω).card : ℝ)) = ∑ v, w v := by
  simp_rw [chosen_card]
  rw [FiniteLaw.mean_sum _ univ (fun v (ω : Fin q → Option V) => pick v (ω (label v)))]
  apply sum_congr rfl
  intro v _
  rw [one_coordinate _ (label v) (pick v), pick_mean]

private theorem pair_bound (x y : V) :
    (FiniteLaw.product (draw label w hw cap)).mean
      (fun ω => pick x (ω (label x)) * pick y (ω (label y))) ≤
      w x * w y + if y = x then w x else 0 := by
  by_cases hx : y = x
  · subst y
    have he (z : Option V) : pick x z * pick x z = pick x z := by
      unfold pick; split <;> norm_num
    simp only [he, one_coordinate, pick_mean, ↓reduceIte]
    exact le_add_of_nonneg_left (mul_nonneg (hw _) (hw _))
  simp only [hx, ↓reduceIte, add_zero]
  by_cases hl : label x = label y
  · have he (z : Option V) : pick x z * pick y z = 0 := by
      by_cases h : z = some y
      · simp [pick, h, hx]
      · simp [pick, h]
    simp only [hl, he, FiniteLaw.mean_const]
    exact mul_nonneg (hw _) (hw _)
  · exact (picks label w hw cap hl).le

theorem mean_square_size :
    (FiniteLaw.product (draw label w hw cap)).mean
      (fun ω => ((chosen label ω).card : ℝ)^2) ≤ (∑ v, w v)^2 + ∑ v, w v := by
  let μ := FiniteLaw.product (draw label w hw cap)
  let X := fun (v : V) (ω : Fin q → Option V) => pick v (ω (label v))
  have he (ω : Fin q → Option V) : ((chosen label ω).card : ℝ)^2 =
      ∑ x, ∑ y, X x ω * X y ω := by
    rw [chosen_card, sq, sum_mul]
    simp only [X, mul_sum]
  simp_rw [he]
  rw [μ.mean_sum _ (fun x ω => ∑ y, X x ω * X y ω)]
  calc
    _ ≤ ∑ x, ∑ y, (w x * w y + if y = x then w x else 0) := by
      refine sum_le_sum fun x _ => ?_
      rw [μ.mean_sum _ (fun y ω => X x ω * X y ω)]
      exact sum_le_sum fun y _ => pair_bound label w hw cap x y
    _ = _ := by simp [sum_add_distrib, ← mul_sum, ← sum_mul, sq]

/-- Ordered edges whose endpoints have different labels. -/
def crossEdges (G : SimpleGraph V) (L : V → Fin q) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ L e.1 ≠ L e.2

def edgeCount (G : SimpleGraph V) (A : Finset V) : ℝ :=
  ((A ×ˢ A).filter fun e => G.Adj e.1 e.2).card

private theorem chosen_edges (G : SimpleGraph V) (ω : Fin q → Option V) :
    edgeCount G (chosen label ω) = ∑ e ∈ crossEdges G label,
      pick e.1 (ω (label e.1)) * pick e.2 (ω (label e.2)) := by
  have he (e : V × V) :
      pick e.1 (ω (label e.1)) * pick e.2 (ω (label e.2)) =
        if e.1 ∈ chosen label ω ∧ e.2 ∈ chosen label ω then (1 : ℝ) else 0 := by
    simp only [pick, chosen, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [sum_boole, edgeCount]
  congr 2
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product, crossEdges, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hx, hy⟩, ha⟩
    refine ⟨⟨ha, fun hh => ha.ne ?_⟩, hx, hy⟩
    have h := (mem_filter.mp hx).2
    rw [hh] at h
    exact Option.some.inj (h.symm.trans (mem_filter.mp hy).2)
  · rintro ⟨⟨ha, _⟩, hx, hy⟩
    exact ⟨⟨hx,hy⟩,ha⟩

theorem mean_edges (G : SimpleGraph V) :
    (FiniteLaw.product (draw label w hw cap)).mean
      (fun ω => edgeCount G (chosen label ω)) =
      ∑ e ∈ crossEdges G label, w e.1 * w e.2 := by
  simp_rw [chosen_edges]
  rw [FiniteLaw.mean_sum _ (crossEdges G label) (fun e (ω : Fin q → Option V) =>
    pick e.1 (ω (label e.1)) * pick e.2 (ω (label e.2)))]
  exact sum_congr rfl fun _ he => picks label w hw cap (mem_filter.mp he).2.2

include hw cap in
/-- The transversal inequality extends to arbitrary nonnegative
weights of total mass at most one at each label. -/
theorem weighted_sparse {G : SimpleGraph V} {W : Fin q → Set V} {Q : ℝ}
    (hs : sparse G q Q W) (hW : ∀ v, v ∈ W (label v)) :
    (∑ e ∈ crossEdges G label, w e.1 * w e.2) ≤
      2 * (exp (Q/50) * (∑ v, w v) + exp (-Q/200) * ((∑ v, w v)^2 + ∑ v, w v)) := by
  let μ := FiniteLaw.product (draw label w hw cap)
  let N := fun ω => ((chosen label ω).card : ℝ)
  have h : μ.mean (fun ω => edgeCount G (chosen label ω)) ≤
      μ.mean (fun ω => 2 * (exp (Q/50) * N ω + exp (-Q/200) * (N ω)^2)) :=
    μ.mean_mono fun ω => hs _ (chosen_transversal label W hW ω)
  rw [μ.mean_mul_const, μ.mean_add, μ.mean_mul_const, μ.mean_mul_const] at h
  unfold μ N at h
  rw [mean_edges, mean_size] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mean_square_size label w hw cap) (exp_pos _).le)) (by norm_num))

/-- Multiply the conclusion by the square of the largest label mass.
The weights here may have total mass less than one, since heavy labels
have been removed. -/
theorem light_edges {G : SimpleGraph V} {W : Fin q → Set V} {Q D : ℝ}
    (hs : sparse G q Q W) (hW : ∀ v, v ∈ W (label v)) (hD : 0 < D) (hD' : D ≤ 1)
    (hn : ∀ v, 0 ≤ w v) (hm : ∑ v, w v ≤ 1)
    (hc : ∀ i, ∑ v with label v = i, w v ≤ D) :
    (∑ e ∈ crossEdges G label, w e.1 * w e.2) ≤ 2*exp (Q/50)*D + 4*exp (-Q/200) := by
  let u := fun v => w v / D
  have hu : ∀ v, 0 ≤ u v := fun v => div_nonneg (hn v) hD.le
  have hcap (i : Fin q) : ∑ v with label v = i, u v ≤ 1 := by
    unfold u
    rw [← sum_div, div_le_one hD]
    exact hc i
  have h := weighted_sparse label u hu hcap hs hW
  have he : (∑ e ∈ crossEdges G label, w e.1 * w e.2) =
      (∑ e ∈ crossEdges G label, u e.1 * u e.2) * D^2 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    unfold u
    field_simp
  rw [he]
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg D)).trans
  have hsum : (∑ v, u v)*D ≤ 1 := by
    unfold u
    rw [← sum_div, div_mul_cancel₀ _ hD.ne']
    exact hm
  have he' : 0 ≤ (∑ v, u v)*D := mul_nonneg (sum_nonneg fun _ _ => hu _) hD.le
  have ha := mul_le_mul_of_nonneg_left hsum (mul_nonneg (exp_pos (Q/50)).le hD.le)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he' hsum 2) (exp_pos (-Q/200)).le
  have hd := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hsum hD.le).trans (show (1 : ℝ) * D ≤ 1 by simpa using hD')) (exp_pos (-Q/200)).le
  linarith

theorem light_edges_small {G : SimpleGraph V} {W : Fin q → Set V} {Q : ℝ}
    (hs : sparse G q Q W) (hW : ∀ v, v ∈ W (label v)) (hQ : 10000 ≤ Q)
    (hn : ∀ v, 0 ≤ w v) (hm : ∑ v, w v ≤ 1)
    (hc : ∀ i, ∑ v with label v = i, w v ≤ exp (-Q/32)) :
    (∑ e ∈ crossEdges G label, w e.1 * w e.2) ≤ exp (-Q/310) := by
  apply (light_edges label w hs hW (exp_pos _) (exp_le_one_iff.mpr (by linarith)) hn hm hc).trans
  rw [mul_assoc, ← exp_add]
  have ha := exp_le_exp.mpr (by linarith : Q/50 + -Q/32 ≤ -Q/200)
  have hb := exp_le_exp.mpr (by linarith : -Q/200 + 6 ≤ -Q/310)
  rw [exp_add] at hb
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 6) (exp_pos (-Q/200)).le, exp_pos (-Q/200)]

end
end LocallyRamsey.Power
