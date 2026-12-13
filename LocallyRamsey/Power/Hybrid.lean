module

public import LocallyRamsey.Power.Information

@[expose] public section

/-! # Replacing the samples one at a time (Lemma 6)

The observations before the selected index are the choices, and those
after it are the samples. The proof compares the two lists by changing
one coordinate at a time, conditioning on all unchanged coordinates.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {Ω α β γ δ : Type*} {t : ℕ}

def vector (X : Fin t → Ω → α) (ω : Ω) (i : Fin t) := X i ω

def hybrid (R : Fin t → Ω → α) (Y : Fin t → Ω → β) (k : ℕ)
    (ω : Ω) (i : Fin t) : α ⊕ β :=
  if i.val < k then .inl (R i ω) else .inr (Y i ω)

/-- The observations in the other branches when position `j` is selected. -/
def others (R : Fin t → Ω → α) (Y : Fin t → Ω → β) (j : Fin t)
    (ω : Ω) (i : Fin t) : Option (α ⊕ β) :=
  if i = j then none else some (hybrid R Y j.val ω i)

variable (R : Fin t → Ω → α) (Y : Fin t → Ω → β)

private theorem split_at (j : Fin t) (v ω : Ω) :
    hybrid R Y j.val v = hybrid R Y j.val ω ↔
      joint (others R Y j) (Y j) v = joint (others R Y j) (Y j) ω := by
  simp only [joint, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨by funext i; simp only [others, h], by simpa [hybrid] using congrFun h j⟩
  · rintro ⟨h, hj⟩
    funext i
    by_cases hi : i = j
    · subst i; simp [hybrid, hj]
    · simpa [others, hi] using congrFun h i

private theorem split_after (j : Fin t) (v ω : Ω) :
    hybrid R Y (j.val+1) v = hybrid R Y (j.val+1) ω ↔
      joint (others R Y j) (R j) v = joint (others R Y j) (R j) ω := by
  have eq (i : Fin t) (hi : i ≠ j) : i.val < j.val+1 ↔ i.val < j.val := by omega
  simp only [joint, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, by simpa [hybrid] using congrFun h j⟩
    funext i
    by_cases hi : i = j
    · simp [others, hi]
    · simpa [others, hi, hybrid, eq i hi] using congrFun h i
  · rintro ⟨h, hj⟩
    funext i
    by_cases hi : i = j
    · subst i; simp [hybrid, hj]
    · simpa [others, hi, hybrid, eq i hi] using congrFun h i

variable [Fintype Ω]

/-- The two conditional entropies of the unchanged entries cancel. -/
theorem entropy_hybrid (B : Ω → γ) :
    entropy (vector R) B - entropy (vector Y) B =
      ∑ j, (entropy (R j) (joint B (others R Y j)) -
        entropy (Y j) (joint B (others R Y j))) := by
  let H := fun k => entropy (hybrid R Y k) B
  have left : H 0 = entropy (vector Y) B := by
    apply entropy_congr (fun _ _ => Iff.rfl)
    intro v ω _
    simp [funext_iff, hybrid, vector]
  have right : H t = entropy (vector R) B := by
    apply entropy_congr (fun _ _ => Iff.rfl)
    intro v ω _
    simp [funext_iff, hybrid, vector]
  rw [← left, ← right, ← sum_range_sub H, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have h₁ : H j.val = entropy (joint (others R Y j) (Y j)) B :=
    entropy_congr (fun _ _ => Iff.rfl) (fun v ω _ => split_at R Y j v ω)
  have h₂ : H (j.val+1) = entropy (joint (others R Y j) (R j)) B :=
    entropy_congr (fun _ _ => Iff.rfl) (fun v ω _ => split_after R Y j v ω)
  rw [h₁, h₂, entropy_chain, entropy_chain, add_sub_add_left_eq_sub]

/-- Conditional subadditivity follows by starting with a list of constants. -/
theorem entropy_vector_le (B : Ω → γ) : entropy (vector Y) B ≤ ∑ j, entropy (Y j) B := by
  let U : Fin t → Ω → Unit := fun _ _ => ()
  have hc (Z : Ω → Unit) (A : Ω → γ × (Fin t → Option (β ⊕ Unit))) :
      entropy Z A = 0 := by
    unfold entropy
    exact sub_eq_zero.mpr (residual_congr (by intro v ω; simp [joint]))
  have hu : entropy (vector U) B = 0 := by
    unfold entropy
    exact sub_eq_zero.mpr (residual_congr (by intro v ω; simp [joint, funext_iff, vector, U]))
  have h := entropy_hybrid Y U B
  simp only [hu, hc, sub_zero] at h
  rw [h]
  exact sum_le_sum fun j _ => entropy_condition _ Prod.fst (fun _ => rfl)

/-- The branch index is uniform and independent of the sample space. -/
def selected (X : Fin t → Ω → α) (p : Fin t × Ω) := X p.1 p.2

def history (A : Ω → γ) (j : Fin t) := joint A (others R Y j)

def revealed (A : Ω → γ) (p : Fin t × Ω) := (p.1, history R Y A p.1 p.2)

/-- Averaging over the selected position. -/
theorem entropy_selected [NeZero t] (B : Ω → γ) :
    entropy (vector R) B - entropy (vector Y) B =
      t * (entropy (selected R) (revealed R Y B) - entropy (selected Y) (revealed R Y B)) := by
  rw [entropy_hybrid, sum_sub_distrib, mul_sub]
  have e := entropy_index R (history R Y B)
  have f := entropy_index Y (history R Y B)
  rw [Fintype.card_fin] at e f
  exact congrArg₂ (· - ·) e.symm f.symm

/-- The information gained about the endpoint also pays for revealing
samples in the other branches. -/
theorem entropy_before [NeZero t] (A : Ω → γ) (L : Ω → δ) :
    entropy (vector Y) (joint A L) ≤
      t * entropy (selected Y) (fun p : Fin t × Ω => A p.2) := by
  have h := entropy_index Y (fun _ => joint A L)
  rw [Fintype.card_fin] at h
  refine (entropy_vector_le Y (joint A L)).trans (h.symm.le.trans ?_)
  exact mul_le_mul_of_nonneg_left (entropy_condition _ (fun z => z.2.1) (fun _ => rfl))
    (Nat.cast_nonneg _)

variable {σ : Type*}

/-- Revealing the ordered list costs at most `t Q`. Once the choices in
its `t` branches are specified, there are at most `exp (M - t*N)`
possibilities left for the full record. Here `M` and `N` are logarithms. -/
theorem project_choices [Nonempty Ω] (A : Ω → γ) (L : Ω → δ) (U : Ω → σ)
    {M N Q : ℝ}
    (hL : ∀ ω, (((cell A ω).image L).card : ℝ) ≤ exp (t * Q))
    (hU : ∀ ω, (((cell (joint (joint A L) (vector R)) ω).image U).card : ℝ)
      ≤ exp (M - t * N)) :
    t * N - entropy (vector R) (joint A L) ≤ M - entropy U A + t * Q := by
  have h₁ := entropy_le_log A L (exp_pos _) hL
  have h₂ := entropy_le_log _ U (exp_pos _) hU
  rw [log_exp] at h₁ h₂
  have h₃ (B : Ω → γ) (D : Ω → δ) : entropy U B ≤ entropy D B + entropy U (joint B D) := by
    rw [← entropy_chain]
    have e : entropy (joint D U) B = entropy (joint U D) B :=
      entropy_congr (fun _ _ => Iff.rfl) (by intro v ω _; simp [joint, and_comm])
    rw [e, entropy_chain]
    exact le_add_of_nonneg_right (entropy_nonneg _ _)
  have e : entropy (joint (vector R) U) (joint A L) =
      entropy (joint U (vector R)) (joint A L) :=
    entropy_congr (fun _ _ => Iff.rfl) (by intro v ω _; simp [joint, and_comm])
  rw [entropy_chain, entropy_chain] at e
  linarith [h₃ A L, entropy_nonneg (vector R) (joint (joint A L) U)]

/-- The one-step inequality of Lemma 6 on a finite uniform space.
The independent position is the first coordinate of `Fin t × Ω`. -/
theorem entropy_step [Nonempty Ω] [NeZero t] (A : Ω → γ) (L : Ω → δ) (U : Ω → σ)
    {M N Q : ℝ}
    (hL : ∀ ω, (((cell A ω).image L).card : ℝ) ≤ exp (t * Q))
    (hU : ∀ ω, (((cell (joint (joint A L) (vector R)) ω).image U).card : ℝ)
      ≤ exp (M - t * N)) :
    N - entropy (selected R) (revealed R Y (joint A L)) ≤
      (M - entropy U A) / t + Q +
        (entropy (selected Y) (fun p : Fin t × Ω => A p.2) -
          entropy (selected Y) (revealed R Y (joint A L))) := by
  have h₁ := project_choices R A L U hL hU
  have h₂ := entropy_selected R Y (joint A L)
  have h₃ := entropy_before Y A L
  have ht : 0 < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne']
  linarith

end
end LocallyRamsey.Power
