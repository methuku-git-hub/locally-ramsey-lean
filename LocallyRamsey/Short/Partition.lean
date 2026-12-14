module

public import LocallyRamsey.Short.Row

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
  {A : Finset I} {i : I} {f g : I → V → ℝ}

def Free (G : SimpleGraph V) (A : Finset I) (x : I → V) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ G.Adj (x j) (x i)

def cut (B : V → Prop) (u : V → ℝ) (x : V) := if B x then u x else 0

def normFactor (R : FiniteLaw V) (u : V → ℝ) : ℝ := max (1/2) (R.mean u)
def weight (R : FiniteLaw V) (u : V → ℝ) (x : V) := u x / normFactor R u

variable (G : SimpleGraph V) (R : FiniteLaw V)

theorem norm_pos (u : V → ℝ) : 0 < normFactor R u :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

theorem weight_nonneg {u : V → ℝ} {x : V} (h : 0 ≤ u x) :
    0 ≤ weight R u x := div_nonneg h (norm_pos R u).le

theorem weight_le {u : V → ℝ} {x : V} (h : 0 ≤ u x) : weight R u x ≤ 2 * u x := by
  rw [weight,div_le_iff₀ (norm_pos R u)]
  have hh : 1/2 ≤ normFactor R u := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right hh h]

theorem weight_mean (u : V → ℝ) : R.mean (weight R u) = R.mean u / normFactor R u := by
  simp only [weight, FiniteLaw.mean, ← mul_div_assoc, ← sum_div]

theorem weight_one (u : V → ℝ) : R.mean (weight R u) ≤ 1 := by
  rw [weight_mean]
  exact (div_le_one (norm_pos R u)).mpr (le_max_right _ _)

theorem restrict_weight {u : V → ℝ} {x : V} (hu : ∀ y, 0 ≤ u y) {B : V → Prop} (hx : B x) :
    weight R u x ≤ weight R (cut B u) x := by
  have he : cut B u x = u x := ite_eq_left hx
  rw [weight, weight, he]
  apply div_le_div_of_nonneg_left (hu x) (norm_pos R _)
  apply max_le_max le_rfl
  apply R.mean_mono
  intro y
  unfold cut
  split; exact le_rfl; exact hu y

def integral (A : Finset I) (f : I → V → ℝ) : ℝ :=
  (iid I R).mean fun x => if Free G A x then ∏ j ∈ A, weight R (f j) (x j) else 0

theorem integral_le (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) :
    integral G R A f ≤ ∏ j ∈ A, R.mean (weight R (f j)) := by
  rw [← iid_prod R A (fun j => weight R (f j))]
  apply FiniteLaw.mean_mono
  intro x
  split
  · exact le_rfl
  · exact prod_nonneg fun j hj => weight_nonneg R (hf j hj _)

theorem integral_unit (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) : integral G R A f ≤ 1 :=
  (integral_le G R hf).trans (prod_le_one₀
    (fun j hj => R.mean_nonneg fun x => weight_nonneg R (hf j hj x))
    (fun j _ => weight_one R (f j)))

theorem integral_eq (h : ∀ i ∈ A, f i = g i) : integral G R A f = integral G R A g := by
  apply congrArg (iid I R).mean
  funext x
  congr 1
  exact prod_congr rfl fun i hi => by rw [h i hi]

/-- Split the integral according to a condition on one vertex. In either
part further restriction only decreases the normalizing denominator. -/
theorem integral_split (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (B : V → Prop) :
    integral G R A f ≤ integral G R A (Function.update f i (cut (fun x => ¬ B x) (f i))) +
      R.mean (fun u => if B u then weight R (f i) u *
        integral G R (A.erase i) (fun j => cut (fun y => ¬ G.Adj y u) (f j)) else 0) := by
  let g := Function.update f i (cut (fun x => ¬ B x) (f i))
  let F := fun u j => cut (fun y => ¬ G.Adj y u) (f j)
  let term := fun (W : Finset I) (a : I → V → ℝ) (x : I → V) =>
    if Free G W x then ∏ j ∈ W, weight R (a j) (x j) else 0
  have hnn (j : I) (hj : j ∈ A) (x : V) : 0 ≤ g j x := by
    by_cases h : j = i
    · subst j
      unfold g; rw [Function.update_self]
      unfold cut; split; exact hf i hi x; exact le_rfl
    · unfold g; rw [Function.update_of_ne h]; exact hf j hj x
  have aux (x : I → V) (u : V) :
      term A f (Function.update x i u) ≤ term A g (Function.update x i u) +
      (if B u then weight R (f i) u * term (A.erase i) (F u) x else 0) := by
    let y := Function.update x i u
    have hg : 0 ≤ term A g y := by
      unfold term
      split
      · exact prod_nonneg fun j hj => weight_nonneg R (hnn j hj _)
      · exact le_rfl
    have hrest : 0 ≤ term (A.erase i) (F u) x := by
      unfold term
      split
      · apply prod_nonneg
        intro j hj
        apply weight_nonneg
        unfold F cut
        split; exact hf j (mem_erase.mp hj).2 _; exact le_rfl
      · exact le_rfl
    have hy (j : I) (hj : j ∈ A.erase i) : y j = x j :=
      Function.update_of_ne (mem_erase.mp hj).1 _ _
    have hyi : y i = u := Function.update_self _ _ _
    change term A f y ≤ term A g y + _
    by_cases hh : Free G A y
    · by_cases hB : B u
      · rw [ite_eq_left hB]
        apply le_add_of_nonneg_of_le hg
        have he : Free G (A.erase i) x := by
          intro a ha b hb hab
          rw [← hy a ha,← hy b hb]
          exact hh a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab
        unfold term
        rw [ite_eq_left hh,ite_eq_left he,← mul_prod_erase _ _ hi,hyi]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg R (hf i hi u))
        apply prod_le_prod₀ (fun j hj => weight_nonneg R (hf j (mem_erase.mp hj).2 _))
        intro j hj
        rw [hy j hj]
        apply restrict_weight R (hf j (mem_erase.mp hj).2)
        rw [← hy j hj, ← hyi]
        exact hh i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      · rw [ite_eq_right hB,add_zero]
        unfold term
        rw [ite_eq_left hh,ite_eq_left hh]
        apply prod_le_prod₀ (fun j hj => weight_nonneg R (hf j hj _))
        intro j hj
        unfold g
        by_cases h : j = i
        · subst j
          rw [Function.update_self,hyi]
          exact restrict_weight R (hf i hi) hB
        · rw [Function.update_of_ne h]
    · have hz : term A f y = 0 := ite_eq_right hh
      rw [hz]
      apply add_nonneg hg
      split; exact mul_nonneg (weight_nonneg R (hf i hi _)) hrest; exact le_rfl
  change (iid I R).mean (term A f) ≤ (iid I R).mean (term A g) + _
  rw [refresh R i (term A f),refresh R i (term A g)]
  have h := (iid I R).mean_mono (fun x => R.mean_mono (aux x))
  simp_rw [FiniteLaw.mean_add] at h
  rw [mean_comm (iid I R) R (fun x u => if B u then
    weight R (f i) u * term (A.erase i) (F u) x else 0)] at h
  apply h.trans
  apply add_le_add_right
  apply R.mean_mono
  intro u
  by_cases hb : B u
  · simp only [hb,ite_true,FiniteLaw.mean_mul_const]; exact le_rfl
  · simp [hb,FiniteLaw.mean_const]

end
end LocallyRamsey.Short
