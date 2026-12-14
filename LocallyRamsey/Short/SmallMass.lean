module

public import LocallyRamsey.Short.Unreserved

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V Z I J : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J} {f : I → V → ℝ}

def allowed (T : ℝ) (A : Finset I) (S : I → Finset J) (f : I → V → ℝ) :=
  ∀ i ∈ A, ∀ x, 0 ≤ f i x ∧ f i x * T^(S i).card ≤ T ^ Fintype.card J

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem allowed.le (hf : allowed T A S f) (ht : 1 ≤ T) {i : I} (hi : i ∈ A) (x : V) :
    f i x ≤ T ^ Fintype.card J :=
  (le_mul_of_one_le_right (hf i hi x).1 (one_le_pow₀ ht)).trans (hf i hi x).2

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem allowed.nonneg (hf : allowed T A S f) : ∀ i ∈ A, ∀ x, 0 ≤ f i x :=
  fun i hi x => (hf i hi x).1

variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

omit [Fintype V] [Fintype I] in
theorem allowed.next {i : I} {b : I → J} (hf : allowed T A S f)
    (hc : core A S i b) (t : I → Z) (x : V) :
    allowed T (A.erase i) (fun j => S j \ S i) (s.nextWeight G f t x) := by
  intro j hj y
  obtain ⟨ha,hu⟩ := hf j (mem_erase.mp hj).2 y
  have ht := zero_lt_one.trans_le s.scale
  unfold nextWeight
  dsimp only
  split
  · simp [pow_nonneg ht.le]
  refine ⟨mul_nonneg ha (s.positive _ _).le,?_⟩
  have he := card_inter_add_card_sdiff (S j) (S i)
  rw [hc.2.2 j hj, card_singleton] at he
  rw [← he,pow_add,pow_one,← mul_assoc] at hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.bounds _ _).2 ha)
    (pow_nonneg ht.le _)).trans hu

/-- If one conditional density would be too large, the corresponding
unnormalized mass is small enough to pay for all remaining positions. -/
theorem tiny {i : I} (hi : i ∈ A) (hf : allowed T A S f) {M K : ℝ}
    (hm : R.mean (f i) ≤ M)
    (hc : (2 * (T ^ Fintype.card J)^2)^A.card * √M ≤ K) :
    s.experiment G R A S f ≤ K * mass R A f := by
  let L := T ^ Fintype.card J
  let B := 2 * L^2
  have ht := zero_lt_one.trans_le s.scale
  have hl : 1 ≤ L := one_le_pow₀ s.scale
  have hl' : 0 < L := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have hn := hf.nonneg
  have hL (j : I) (hj : j ∈ A) : R.mean (f j) ≤ L :=
    (R.mean_mono (fun x => hf.le s.scale hj x)).trans_eq (R.mean_const _)
  have hmass : (∏ j ∈ A, (2 * L * √(R.mean (f j)))) ≤ K := by
    calc
      _ ≤ (∏ j ∈ A, B * (if j = i then √M else 1)) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        intro j hj
        by_cases h : j = i
        · subst j
          rw [ite_eq_left rfl]
          exact mul_le_mul (by unfold B; nlinarith) (sqrt_le_sqrt hm) (sqrt_nonneg _) hb
        · rw [ite_eq_right h,mul_one]
          have h1 : √(R.mean (f j)) ≤ L := sqrt_le_iff.mpr
            ⟨hl'.le,(hL j hj).trans (by nlinarith)⟩
          unfold B
          linarith only [mul_le_mul_of_nonneg_left h1 hl'.le]
      _ ≤ K := by rw [prod_mul_distrib,prod_const,prod_ite_eq',ite_eq_left hi]; exact hc
  unfold experiment
  apply le_trans _ ((iid J s.law).mean_const _).le
  apply FiniteLaw.mean_mono
  intro z
  apply (integral_le G R (s.fill_nonneg hn S z)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass (mass_nonneg R A f))
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_le_prod₀ (fun j hj => R.mean_nonneg fun x =>
    weight_nonneg R (s.fill_nonneg hn S z j hj x))
  intro j hj
  rw [mul_assoc,mul_self_sqrt (R.mean_nonneg (hn j hj)), ← FiniteLaw.mean_mul_const]
  apply R.mean_mono
  intro x
  apply (weight_le R (s.fill_nonneg hn S z j hj x)).trans
  have hle : s.weights (S j) z x ≤ L := (s.weight_bounds (S j) z x).2.trans
    (pow_le_pow_right₀ s.scale (card_le_univ _))
  unfold fill
  linarith only [mul_le_mul_of_nonneg_left hle (hn j hj x)]

end Signal
end
end LocallyRamsey.Short
