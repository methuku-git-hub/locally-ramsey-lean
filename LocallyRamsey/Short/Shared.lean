module

public import LocallyRamsey.Short.Pairing

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I J : Type} [Fintype V] [Fintype Z] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J}

omit [Fintype J] [DecidableEq J] in
theorem prod_mul_prod_sdiff {C A : Finset I} {f : I → ℝ} (h : C ⊆ A) :
    (∏ i ∈ C, f i) * (∏ i ∈ A \ C, f i) = ∏ i ∈ A, f i := by
  rw [mul_comm,prod_sdiff h]

theorem at_most_two (p : FiniteLaw Z) (f : I → Z → ℝ)
    (h : ∀ i ∈ A, ∀ z, 0 ≤ f i z) (ha : A.card ≤ 2) :
    p.mean (fun z => ∏ i ∈ A, √(f i z)) ≤ ∏ i ∈ A, √(p.mean (f i)) := by
  rcases A.eq_empty_or_nonempty with hA|hA
  · simp [hA,FiniteLaw.mean_const]
  obtain ⟨i,hi⟩ := hA
  have hlt : (A.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  simp_rw [← mul_prod_erase A _ hi]
  by_cases hz : A.erase i = ∅
  · simpa [hz] using mean_root p (f i) (h i hi)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 from
    le_antisymm hlt (card_pos.mpr (nonempty_iff_ne_empty.mpr hz)))
  simp only [hj,prod_singleton]
  have hj' : j ∈ A := mem_of_mem_erase (show j ∈ A.erase i by simp [hj])
  rw [← sqrt_mul (p.mean_nonneg (h i hi))]
  apply le_sqrt_of_sq_le
  exact mean_cauchy p (h i hi) (h j hj') fun z => by
    rw [mul_pow, sq_sqrt (h i hi z), sq_sqrt (h j hj' z)]

namespace Signal
variable (s : Signal V Z T) (R : FiniteLaw V)

def toll (A : Finset I) (S : I → Finset J) (j : J) : ℕ :=
  if (hits A S j).card ≤ 2 then 0 else (hits A S j).card

def applySlot (S : I → Finset J) (f : I → V → ℝ) (j : J) (z : Z) (i : I) (x : V) :=
  if j ∈ S i then f i x * s.w z x else f i x

omit [Fintype J] in
theorem avg_slot {f : I → V → ℝ} (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x) (j : J) :
    s.law.mean (fun z => mass R A (s.applySlot S f j z)) ≤
      T^toll A S j * mass R A f := by
  let C := hits A S j
  let F := fun i z => R.mean (fun x => f i x * s.w z x)
  have hsub : C ⊆ A := filter_subset _ _
  have h0 (i : I) (hi : i ∈ C) (z : Z) : 0 ≤ F i z :=
    R.mean_nonneg fun x => mul_nonneg (hf i (hsub hi) x) (s.positive z x).le
  have he (i : I) : s.law.mean (F i) = R.mean (f i) := by
    rw [show F i = (fun z => R.mean fun x => f i x * s.w z x) from rfl,
      mean_comm _ R (fun z x => f i x * s.w z x)]
    simp_rw [FiniteLaw.mean_mul_const,s.balanced,mul_one]
  have split (z : Z) : mass R A (s.applySlot S f j z) =
      (∏ i ∈ C, √(F i z)) * mass R (A \ C) f := by
    unfold mass
    rw [← prod_mul_prod_sdiff hsub]
    congr 1
    · apply prod_congr rfl
      intro i hi
      have h1 := (mem_hits.mp hi).2
      unfold applySlot F
      simp only [h1, ite_true]
    · apply prod_congr rfl
      intro i hi
      have h1 : j ∉ S i := fun h => (mem_sdiff.mp hi).2
        (mem_hits.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
      unfold applySlot
      simp only [h1, ite_false]
  have aux : s.law.mean (fun z => ∏ i ∈ C, √(F i z)) ≤ T^toll A S j * mass R C f := by
    by_cases hc : C.card ≤ 2
    · rw [show toll A S j = 0 from ite_eq_left hc, pow_zero, one_mul]
      simpa only [he,mass] using at_most_two s.law F h0 hc
    rw [show toll A S j = C.card from ite_eq_right hc,← prod_const,mass,← prod_mul_distrib]
    apply le_trans _ (s.law.mean_const _).le
    apply s.law.mean_mono
    intro z
    apply prod_le_prod₀ (fun _ _ => sqrt_nonneg _)
    intro i hi
    have ht := s.scale
    have hm := R.mean_nonneg (hf i (hsub hi))
    have hle : F i z ≤ T * R.mean (f i) := by
      rw [← FiniteLaw.mean_mul_const]
      exact R.mean_mono fun x => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (s.bounds z x).2 (hf i (hsub hi) x)
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
    rw [mul_pow, sq_sqrt hm]
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith) hm)
  simp_rw [split]
  rw [mean_right]
  apply (mul_le_mul_of_nonneg_right aux (mass_nonneg _ _ _)).trans_eq
  rw [mul_assoc]
  exact congrArg (_ * ·) (prod_mul_prod_sdiff hsub)

theorem avg_mass {f : I → V → ℝ} (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x) (U : Finset J) :
    (iid J s.law).mean (fun z => mass R A (s.fill (fun i => S i ∩ U) f z)) ≤
    T^(∑ j ∈ U, toll A S j) * mass R A f := by
  induction U using Finset.induction_on with
  | empty =>
    have h (z : J → Z) : s.fill (fun i => S i ∩ ∅) f z = f := by
      funext i x
      simp [fill,weights]
    simp_rw [h]
    simp [FiniteLaw.mean_const]
  | @insert j U hj ih =>
    let q := iid J s.law
    let g := s.fill (fun i => S i ∩ U) f
    have he (z : J → Z) (w : Z) :
        s.fill (fun i => S i ∩ insert j U) f (Function.update z j w) =
          s.applySlot S (g z) j w := by
      funext i x
      have hn : j ∉ S i ∩ U := fun h => hj (mem_inter.mp h).2
      unfold fill applySlot g
      dsimp only
      by_cases hk : j ∈ S i
      · have hi : S i ∩ insert j U = insert j (S i ∩ U) := by ext k; simp; grind
        rw [ite_eq_left hk, hi]
        have hw : s.weights (insert j (S i ∩ U)) (Function.update z j w) x =
            s.w w x * s.weights (S i ∩ U) z x := by
          unfold weights
          rw [prod_insert hn,Function.update_self]
          exact congrArg (s.w w x * ·) (s.update_weights hn z w x)
        rw [hw,fill]; ring
      · have hi : S i ∩ insert j U = S i ∩ U := by ext k; simp; grind
        rw [hi,ite_eq_right hk, s.update_weights hn z w x]; rfl
    rw [refresh _ j, sum_insert hj, pow_add, mul_assoc]
    simp_rw [he]
    have ht := zero_lt_one.trans_le s.scale
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← FiniteLaw.mean_mul_const]
    exact q.mean_mono fun z => s.avg_slot R (s.fill_nonneg hf _ z) j

end Signal
end
end LocallyRamsey.Short
