module

public import LocallyRamsey.Power.Restrictions

@[expose] public section

/-! # The cost of retaining prescribed labels

A uniform restriction keeps all of a given set of `s` labels with
probability at most `(m/q)^s`. We count the choices at unreached nodes
as well, so the bound also applies to the entire record of choices.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {q m s d : ℕ}

theorem choose_restriction (hs : s ≤ m) (hm : m ≤ q) :
    (q-s).choose (m-s) * q^s ≤ q.choose m * m^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hq : s < q := by omega
    have he : (q-s) * (q-(s+1)).choose (m-(s+1)) = (q-s).choose (m-s) * (m-s) := by
      have h := Nat.add_one_mul_choose_eq (q-(s+1)) (m-(s+1))
      rwa [show q-(s+1)+1 = q-s by omega, show m-(s+1)+1 = m-s by omega] at h
    have hratio : (m-s)*q ≤ (q-s)*m := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm q m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s hm) _
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hq)
    calc
      _ = ((q-s) * (q-(s+1)).choose (m-(s+1))) * q * q^s := by ring
      _ = ((q-s).choose (m-s) * q^s) * ((m-s)*q) := by rw [he]; ring
      _ ≤ (q.choose m * m^s) * ((q-s)*m) := Nat.mul_le_mul (ih (by omega)) hratio
      _ = _ := by ring

private theorem cards (q m d : ℕ) :
    Fintype.card (Choices q m (d+1)) =
      q.choose m * Fintype.card (Fin q → Choices q m d) := by
  have he : Fintype.card {S : Finset (Fin q) // S.card = m} = q.choose m := by
    rw [Fintype.card_subtype]
    have e : (univ.filter fun S : Finset (Fin q) => S.card = m) = univ.powersetCard m := by
      ext S; simp
    rw [e, card_powersetCard, card_univ, Fintype.card_fin]
  let e : Choices q m (d+1) ≃ {S : Finset (Fin q) // S.card = m} × (Fin q → Choices q m d) :=
    Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_prod, he]

theorem retain_count (S : Finset (Fin q)) (C : Finset (Choices q m (d+1)))
    (hm : m ≤ q) (h : ∀ ω ∈ C, S ⊆ ω.1.val) :
    C.card * q^S.card ≤ Fintype.card (Choices q m (d+1)) * m^S.card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have hs : S.card ≤ m := (card_le_card (h y hy)).trans_eq y.1.property
  let D := (univ.powersetCard m).filter (S ⊆ ·)
  let f : Choices q m (d+1) → Finset (Fin q) × (Fin q → Choices q m d) :=
    fun ω => (ω.1.val, ω.2)
  have hf : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, y⟩ ⟨⟨x', hx'⟩, y'⟩ he
    simp [f] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl
  have hsub : C.image f ⊆ D ×ˢ univ := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, ω.1.property⟩, h ω hω⟩, mem_univ _⟩
  have hc := card_le_card hsub
  unfold D at hc
  rw [card_image_of_injective _ hf, card_product, card_filter_powersetCard_subset _ _
    _ (subset_univ _) hs, card_univ, Fintype.card_fin, card_univ] at hc
  rw [cards]
  apply (Nat.mul_le_mul_right (q^S.card) hc).trans
  have hh := Nat.mul_le_mul_right (Fintype.card (Fin q → Choices q m d))
    (choose_restriction hs hm)
  simpa only [mul_right_comm _ (Fintype.card (Fin q → Choices q m d))] using hh

theorem retention_support (S : Finset (Fin q)) (C : Finset (Choices q q.sqrt (d+1)))
    {Q : ℝ} (hQ : 60000 ≤ Q) (hq : exp (Q-1) ≤ q) (h : ∀ ω ∈ C, S ⊆ ω.1.val) :
    (C.card : ℝ) ≤ exp (log (Fintype.card (Choices q q.sqrt (d+1)) : ℝ) -
      0.495 * (S.card : ℝ) * Q) := by
  have hq' : 0 < (q : ℝ) := (exp_pos _).trans_le hq
  have hm : (q.sqrt : ℝ) * exp (0.495*Q) ≤ q := by
    have ha : (q.sqrt : ℝ) ≤ √(q : ℝ) :=
      (le_sqrt (by positivity) hq'.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le q)
    have hb : exp (0.495*Q) ≤ √(q : ℝ) := by
      rw [le_sqrt (exp_pos _).le hq'.le, sq, ← exp_add]
      exact (exp_le_exp.mpr (by linarith : 0.495*Q + 0.495*Q ≤ Q-1)).trans hq
    exact (mul_le_mul ha hb (exp_pos _).le (sqrt_nonneg _)).trans_eq (mul_self_sqrt hq'.le)
  have h₀ := retain_count S C (Nat.sqrt_le_self q) h
  have hc : (C.card : ℝ)*q^S.card ≤
      (Fintype.card (Choices q q.sqrt (d+1)) : ℝ)*(q.sqrt : ℝ)^S.card := by exact_mod_cast h₀
  let _ := choices_nonempty (Nat.sqrt_le_self q) (d+1)
  rw [exp_sub, exp_log (by positivity), le_div_iff₀ (exp_pos _),
    show 0.495 * (S.card : ℝ) * Q = S.card * (0.495*Q) by ring, exp_nat_mul]
  apply (mul_le_mul_iff_right₀ (pow_pos hq' S.card)).mp
  calc
    _ = ((C.card : ℝ)*q^S.card) * exp (0.495*Q)^S.card := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ exp (0.495*Q)^S.card)).trans
      rw [mul_assoc, ← mul_pow, mul_comm ((q : ℝ)^S.card)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)

/-- Given the labels and the prior history, every compatible choice
record must contain the specified set at the current node. -/
theorem conditional_support {Ω α β : Type} [Fintype Ω]
    (A : Ω → α) (B : Ω → β) (U : Ω → Choices q q.sqrt (d+1))
    (D : β → Finset (Fin q)) {Q : ℝ} (hQ : 60000 ≤ Q) (hq : exp (Q-1) ≤ q)
    (hc : ∀ ω, (D (B ω)).card = s) (hs : ∀ ω, D (B ω) ⊆ (U ω).1.val) (ω : Ω) :
    (((cell (joint A B) ω).image U).card : ℝ) ≤
      exp (log (Fintype.card (Choices q q.sqrt (d+1)) : ℝ) - 0.495 * s * Q) := by
  rw [← hc ω]
  apply retention_support _ _ hQ hq
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  have he : B v = B ω := congrArg Prod.snd ((mem_cell _ _ _).mp hv)
  rw [← he]
  exact hs v

end
end LocallyRamsey.Power
