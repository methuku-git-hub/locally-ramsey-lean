module

public import LocallyRamsey.Power.Light
public import LocallyRamsey.Power.Hybrid

@[expose] public section

/-! # How much entropy remains in the next label?

We first bound how much a list of samples can tell us about a second
list. We then apply this bound to the labels of the remaining samples.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {Ω α β γ V : Type*} [Fintype Ω] {q j k : ℕ}

/-- The chain rule with the earlier samples revealed in order. -/
theorem ordered_chain (F : Fin j → Ω → V) (A : Ω → α) :
    entropy (vector F) A =
      ∑ i, entropy (F i) (joint A (others F (fun _ _ => ()) i)) := by
  let U : Fin j → Ω → Unit := fun _ _ => ()
  have h := entropy_hybrid F U A
  have hc (Z : Ω → Unit) (B : Ω → α × (Fin j → Option (V ⊕ Unit))) :
      entropy Z B = 0 := by
    unfold entropy
    exact sub_eq_zero.mpr (residual_congr (by intro v ω; simp [joint]))
  have hu : entropy (vector U) A = 0 := by
    unfold entropy
    exact sub_eq_zero.mpr (residual_congr (by intro v ω; simp [joint, funext_iff, vector, U]))
  simp only [hu, hc, sub_zero] at h
  exact h

theorem exchange_information (A : Ω → α) (F : Ω → β) (R : Ω → γ) :
    entropy R A - entropy R (joint A F) = entropy F A - entropy F (joint A R) := by
  have h : entropy (joint F R) A = entropy (joint R F) A :=
    entropy_congr (fun _ _ => Iff.rfl) (by intro v ω _; simp [joint, and_comm])
  rw [entropy_chain, entropy_chain] at h
  linarith

/-- Expose the first list one entry at a time. Each entry can tell us
at most `2C` about the second list together with its predecessors. -/
theorem list_information (A : Ω → α) (F : Fin j → Ω → V) (R : Ω → β) {C : ℝ}
    (hf : ∀ i, entropy (F i) A -
      entropy (F i) (joint (joint A R) (others F (fun _ _ => ()) i)) ≤ 2*C) :
    entropy R A - entropy R (joint A (vector F)) ≤ j * (2*C) := by
  rw [exchange_information, ordered_chain F (joint A R)]
  apply le_trans (sub_le_sub (entropy_vector_le F A) le_rfl)
  rw [← sum_sub_distrib]
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hf i

theorem entropy_labels [Nonempty Ω] (A : Ω → α) (P : Fin j → Ω → Fin q)
    {Q : ℝ} (hq : (q : ℝ) ≤ exp Q) : entropy (vector P) A ≤ j * Q := by
  apply (entropy_vector_le P A).trans
  have h (i : Fin j) : entropy (P i) A ≤ Q := by
    apply le_trans (entropy_le_log A (P i) (exp_pos Q) ?_) (log_exp Q).le
    intro v
    apply le_trans _ hq
    rw [Nat.cast_le]
    exact le_trans (card_le_univ _) (Fintype.card_fin _).le
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => h i

/-- The labels must be among the retained children. The support
bound measures how few records of the original choices can include
all these labels. -/
theorem labels_reveal_choices [Nonempty Ω] (A : Ω → α) (B : Ω → β) (U : Ω → γ)
    {K M D : ℝ} (hk : M - entropy U A ≤ K)
    (hu : ∀ ω, (((cell (joint A B) ω).image U).card : ℝ) ≤ exp (M - D)) :
    D - K ≤ entropy B A := by
  have h := entropy_le_log _ _ (exp_pos _) hu
  rw [log_exp] at h
  have e := exchange_information A B U
  linarith [entropy_nonneg B (joint A U)]

/-- Lower and upper bounds on the joint entropy of the labels force
a lower bound on the next one. Here `F` consists of the first `j` samples,
`P` of their labels, and `R` of the remaining `k` labels. -/
theorem next_label [Nonempty Ω] (A : Ω → α) (F : Fin j → Ω → V)
    (P : Fin j → Ω → Fin q) (R : Fin k → Ω → Fin q) (B : Ω → Fin q)
    {s : ℕ} {Q C : ℝ} (hq : (q : ℝ) ≤ exp Q)
    (hjoint : 0.43 * s * Q ≤ entropy (joint (vector P) (vector R)) A)
    (hinfo : ∀ i, entropy (F i) A -
      entropy (F i) (joint (joint A (vector R)) (others F (fun _ _ => ()) i)) ≤ 2*C)
    (hsym : ∀ i, entropy (R i) (joint A (vector F)) ≤ entropy B (joint A (vector F)))
    (hs : 0 < s) (hk : k ≤ s) (hj : (j : ℝ)*Q ≤ 0.032*s*Q)
    (hc : (j : ℝ)*(2*C) ≤ 0.12*s*Q) (hQ : 0 < Q) :
    Q/4 ≤ entropy B (joint A (vector F)) := by
  have hp := entropy_labels A P hq
  have he := entropy_condition (vector R) (A := A) (B := joint A (vector P))
    Prod.fst (fun _ => rfl)
  have hi := list_information A F (vector R) hinfo
  have hr : entropy (vector R) (joint A (vector F)) ≤ (s : ℝ) * entropy B (joint A (vector F)) := by
    apply (entropy_vector_le R _).trans
    apply (sum_le_sum (s := univ) (fun i _ => hsym i)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (entropy_nonneg _ _)
  rw [entropy_chain] at hjoint
  have hs' : (0 : ℝ) < s := by positivity
  apply (mul_le_mul_iff_right₀ hs').mp
  linarith [mul_pos hs' hQ]

end
end LocallyRamsey.Power
