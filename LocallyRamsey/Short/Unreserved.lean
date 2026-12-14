module

public import LocallyRamsey.Short.Shared

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I J : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J}

theorem integral_mass (G : SimpleGraph V) (R : FiniteLaw V)
    {f : I → V → ℝ} (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) : integral G R A f ≤ 2^A.card * mass R A f := by
  apply (integral_le G R hf).trans
  unfold mass
  rw [← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀ (fun j hj => R.mean_nonneg fun x => weight_nonneg R (hf j hj x))
  intro j hj
  have hle : R.mean (weight R (f j)) ≤ 2 * R.mean (f j) := by
    rw [← FiniteLaw.mean_mul_const]
    exact R.mean_mono fun x => weight_le R (hf j hj x)
  have hp := R.mean_nonneg (hf j hj)
  have h := sq_sqrt hp
  have hh := sqrt_nonneg (R.mean (f j))
  rcases le_total (√(R.mean (f j))) 1 with he|he
  · linarith only [hle,h,mul_le_mul_of_nonneg_left he hh]
  · linarith only [weight_one R (f j),he]

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

theorem paired_base {f : I → V → ℝ} (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hp : paired A S) :
    s.experiment G R A S f ≤ 2^A.card * mass R A f := by
  have h := s.avg_mass (S := S) R hf univ
  have h0 (j : J) : toll A S j = 0 := ite_eq_left (hp.two j)
  simp only [h0,sum_const_zero,pow_zero,one_mul,inter_univ] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^A.card))
  rw [← FiniteLaw.mean_mul_const]
  exact FiniteLaw.mean_mono _ fun z => integral_mass G R (s.fill_nonneg hf _ z)

theorem split_unreserved (A : Finset I) (S : I → Finset J) (M : Finset J) :
    s.experiment G R A S (fun _ _ => 1) =
    (iid J s.law).mean (fun z => s.experiment G R A (fun i => S i ∩ M)
      (fun i => s.weights (S i ∩ Mᶜ) z)) := by
  have hid : Set.InjOn (id : J → J) M := Set.injOn_id _
  unfold experiment
  rw [refresh_many _ hid]
  apply congrArg (iid J s.law).mean
  funext z
  apply congrArg (iid J s.law).mean
  funext t
  apply integral_eq
  intro i _
  funext x
  unfold fill
  dsimp only
  rw [one_mul, mul_comm (s.weights _ z _), show S i ∩ Mᶜ = S i \ M by ext; simp]
  unfold weights
  rw [← prod_inter_mul_prod_sdiff (S i) M]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have he : patch M id z t j = t j := patch_on hid z t (mem_inter.mp hj).2
    rw [he]
  · apply prod_congr rfl
    intro j hj
    rw [patch_off z t (by simpa using (mem_sdiff.mp hj).2 : j ∉ M.image id)]

/-- After exposing all unreserved slots, pairs cost nothing in expectation.
Only the slots touching three or more positions contribute to the bound. -/
theorem unreserved [Nonempty J] (h : coversPairs A S) {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ (U : I → Finset J) (f : I → V → ℝ), paired A U →
      (∀ i ∈ A, ∀ x, 0 ≤ f i x ∧ f i x * T^(U i).card ≤ T ^ Fintype.card J) →
      s.experiment G R A U f ≤ K * mass R A f) :
    s.experiment G R A S (fun _ _ => 1) ≤ K * T^(∑ j, toll A S j) := by
  obtain ⟨M,hM⟩ := reserve h
  rw [s.split_unreserved G R A S M]
  have ht := s.scale
  have hp := zero_lt_one.trans_le ht
  have hav := s.avg_mass (S := S) R (A := A) (f := fun _ _ => 1)
    (fun _ _ _ => zero_le_one) Mᶜ
  have h1 : mass R A (fun _ _ => 1) = 1 := by simp [mass, FiniteLaw.mean_const]
  have he (z : J → Z) :
      s.fill (fun i => S i ∩ Mᶜ) (fun _ _ => 1) z = fun i => s.weights (S i ∩ Mᶜ) z := by
    funext i x
    exact one_mul _
  simp_rw [he, h1, mul_one] at hav
  have hc : ∑ j ∈ Mᶜ, toll A S j ≤ ∑ j, toll A S j :=
    sum_le_sum_of_subset (subset_univ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hav.trans (pow_le_pow_right₀ ht hc)) hk)
  rw [← FiniteLaw.mean_mul_const]
  apply FiniteLaw.mean_mono
  intro z
  apply step _ _ hM
  intro i _ x
  have hw := s.weight_bounds (S i ∩ Mᶜ) z x
  refine ⟨(by positivity : 0 ≤ (T^(S i ∩ Mᶜ).card)⁻¹).trans hw.1,?_⟩
  apply (mul_le_mul_of_nonneg_right hw.2 (by positivity)).trans
  rw [← pow_add,show S i ∩ Mᶜ = S i \ M by ext; simp,add_comm,card_inter_add_card_sdiff]
  exact pow_le_pow_right₀ ht (card_le_univ _)

end Signal
end
end LocallyRamsey.Short
