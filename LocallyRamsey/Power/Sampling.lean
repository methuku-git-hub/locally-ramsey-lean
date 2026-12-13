module

public import LocallyRamsey.Power.Labels
public import LocallyRamsey.Power.Survival

@[expose] public section

/-! # Local sampling estimate (Lemma 7)

We state explicitly the facts needed about the finite experiment.
In particular the hypotheses concern the support of the choices and
the symmetry of the different draws. These imply the entropy alternative.
-/

namespace LocallyRamsey.Power
open Real Finset
open scoped Classical
noncomputable section

/-- The experiment after observing `j` of the `s` samples. The initial
history is `A`, the remaining choices are `U`, the endpoint is `X` and
the next draw is `Y`. The lists `F` and `Z` contain the samples already
seen and the remaining samples. The labels of the latter are `R`. -/
def DrawData (s j : ℕ) (Q K C h h' : ℝ) : Prop :=
  ∃ (Ω α V : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (_ : Fintype V)
    (q : ℕ) (label : V → Fin q) (G : SimpleGraph V) (W : Fin q → Set V)
    (A : Ω → α) (d : ℕ) (U : Ω → Choices q q.sqrt (d+1)) (X Y : Ω → V)
    (F : Fin j → Ω → V) (Z : Fin (s-j) → Ω → V),
    let R := fun i => label ∘ Z i
    let P := fun i => label ∘ F i
    let B := joint A (vector F)
    let T := fun X' => lightSet B (label ∘ X') Q
    let D := fun z : (Fin j → Fin q) × (Fin (s-j) → Fin q) => univ.image z.1 ∪ univ.image z.2
    exp (Q-1) ≤ q ∧ (q : ℝ) ≤ exp Q ∧ sparse G q Q W ∧ (∀ v, v ∈ W (label v)) ∧
    (∀ ω, G.Adj (Y ω) (X ω)) ∧ (∀ ω, label (Y ω) ≠ label (X ω)) ∧
    log (Fintype.card (Choices q q.sqrt (d+1)) : ℝ) - entropy U A ≤ K ∧
    (∀ ω, (D (joint (vector P) (vector R) ω)).card = s) ∧
    (∀ ω, D (joint (vector P) (vector R) ω) ⊆ (U ω).1.val) ∧
    (∀ i, entropy (F i) A -
      entropy (F i) (joint (joint A (vector R)) (others F (fun _ _ => ()) i)) ≤ 2*C) ∧
    (∀ i, entropy (R i) B ≤ entropy (label ∘ X) B) ∧
    (∀ ω y, chance B Y (B ω) y = chance B X (B ω) y) ∧
    (∀ i, (T X).card = (T (Z i)).card) ∧
    (∀ i l, i ≠ l → (T (Z i) ∩ T (Z l)).card = (T X ∩ T Y).card) ∧
    h = entropy X B ∧ h' = entropy X (joint B Y)

/-- The number of observations used to test the endpoint. -/
def draws (s : ℕ) : ℕ := ⌊32 * √(s : ℝ)⌋₊

private theorem scales {t s j : ℕ} (hs : 1000000 ≤ s) (ht : s = t / 2)
    (hj : j < draws s) :
    1000 ≤ s - j ∧ (j : ℝ) ≤ 0.032 * s ∧
    (j : ℝ) * √(t : ℝ) ≤ 60 * s ∧ 20 * √(t : ℝ) < draws s := by
  have hs' : (1000000 : ℝ) ≤ s := by exact_mod_cast hs
  have h₀ : (1000 : ℝ) ≤ √(s : ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h₁ : √(t : ℝ) ≤ 1.5 * √(s : ℝ) := by
    have h : (t : ℝ) ≤ 2*s + 1 := by exact_mod_cast (by omega : t ≤ 2*s+1)
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]⟩
  have h₂ : (j : ℝ) ≤ 32 * √(s : ℝ) :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have h₃ : (j : ℝ) ≤ 0.032 * s := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]
  have h₄ : (j : ℝ) + 1000 ≤ s := by linarith
  have h₅ : j + 1000 ≤ s := by exact_mod_cast h₄
  refine ⟨by omega, h₃, ?_, ?_⟩
  · have hmul := mul_le_mul h₂ h₁ (sqrt_nonneg _) (by positivity)
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]
  · unfold draws
    linarith [Nat.lt_floor_add_one (32 * √(s : ℝ))]

/-- When the divergence of the choices and the information about the
endpoint are both small, every one of the first `draws s` samples costs
at least `Q/10000` in endpoint entropy. -/
theorem DrawData.gain {t s j : ℕ} {Q K C h h' : ℝ} (hQ : 60000 ≤ Q)
    (hs : 1000000 ≤ s) (ht : s = t/2) (hj : j < draws s)
    (hK : K ≤ (s : ℝ) * Q / 16) (hC : C < √(t : ℝ) * Q / 1000)
    (data : DrawData s j Q K C h h') : Q/10000 ≤ h - h' := by
  obtain ⟨Ω, α, V, fin, ne, fv, q, label, G, W, A, d, U, X, Y, F, Z,
    hq₀, hq, hg, hw, ha, hd, hk, hcount, hsub, hi, he, heq, single, pair, rfl, rfl⟩ := data
  obtain ⟨hnum, hj', ht', _⟩ := scales hs ht hj
  have hpos : 0 < Q := by linarith
  let D := fun z : (Fin j → Fin q) × (Fin (s-j) → Fin q) => univ.image z.1 ∪ univ.image z.2
  have hu := conditional_support A
    (joint (vector (fun i => label ∘ F i)) (vector (fun i => label ∘ Z i))) U D hQ hq₀ hcount hsub
  have hjoint := labels_reveal_choices A
    (joint (vector (fun i => label ∘ F i)) (vector (fun i => label ∘ Z i))) U hk hu
  have hs' : 0 < s := by omega
  have hsQ : 0 ≤ (s : ℝ)*Q := by positivity
  have hinfo : (j : ℝ)*(2*C) ≤ 0.12*s*Q := by
    linarith [mul_le_mul_of_nonneg_right ht' hpos.le,
      mul_le_mul_of_nonneg_left hC.le (Nat.cast_nonneg j)]
  apply information_per_draw _ X Y G label hQ hq hg hw ha hd heq _ hnum Z single pair
  apply next_label A F (fun i => label ∘ F i) (fun i => label ∘ Z i) (label ∘ X)
    hq _ hi he hs' (Nat.sub_le _ _) (mul_le_mul_of_nonneg_right hj' hpos.le) hinfo hpos
  linarith

/-- The entropy facts required from the random ordering and the
conditioning on an early position of the endpoint. -/
def SampleInput (t : ℕ) (Q K C : ℝ) : Prop :=
  let s := t/2
  1000000 ≤ s → ∃ H : ℕ → ℝ, H 0 - H (draws s) ≤ 2*C ∧
    ∀ j < draws s, DrawData s j Q K C (H j) (H (j+1))

theorem sampling_alternative {t : ℕ} {Q K C : ℝ} (hQ : 60000 ≤ Q)
    (data : SampleInput t Q K C) (hs : 1000000 ≤ t/2) :
    ((t/2 : ℕ) : ℝ) * Q / 16 < K ∨ √(t : ℝ) * Q / 1000 ≤ C := by
  by_contra! h
  let s := t/2
  obtain ⟨H, hH, hd⟩ := data hs
  have hsum := sum_le_sum (s := range (draws s)) fun j hj =>
    DrawData.gain hQ hs rfl (mem_range.mp hj) h.1 h.2 (hd j (mem_range.mp hj))
  rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub'] at hsum
  have hpos : 0 < draws s := by
    apply Nat.floor_pos.mpr
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (by unfold s; omega : 1 ≤ s)
    have hroot := (le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg s)).mpr
      (show (1 : ℝ)^2 ≤ s by linarith)
    linarith
  have hlarge := (scales hs rfl hpos).2.2.2
  unfold s at *
  linarith [mul_lt_mul_of_pos_right hlarge (by linarith : 0 < Q)]

end
end LocallyRamsey.Power
