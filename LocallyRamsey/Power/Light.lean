module

public import LocallyRamsey.Power.Projection

@[expose] public section

/-! # Two light labels

An entropy bound forces a substantial probability of a light label.
For the two-sample estimate we only need equality of the first and
second moments of the light-label indicators. Double counting the
pairs of successes avoids conditioning on the witness a second time.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {Ω α V : Type*} [Fintype Ω] {q k : ℕ}

def light (A : Ω → α) (B : Ω → Fin q) (Q : ℝ) (a : α) (i : Fin q) : Prop :=
  chance A B a i ≤ exp (-Q/32)

def lightSet (A : Ω → α) (B : Ω → Fin q) (Q : ℝ) : Finset Ω :=
  univ.filter fun ω => light A B Q (A ω) (B ω)

/-- Entropy at least `Q/4` forces light labels with probability at least `1/5`. -/
theorem many_light [Nonempty Ω] (A : Ω → α) (B : Ω → Fin q)
    {Q : ℝ} (hQ : 60000 ≤ Q) (hq : (q : ℝ) ≤ exp Q) (hB : Q / 4 ≤ entropy B A) :
    (Fintype.card Ω : ℝ) / 5 ≤ (lightSet A B Q).card := by
  let w := fun a i => (if light A B Q a i then exp (-Q) else chance A B a i) / 2
  have hw (ω : Ω) : 0 < w (A ω) (B ω) := by
    apply div_pos _ (by norm_num)
    split
    · exact exp_pos _
    · exact chance_pos _ _ _
  have hsum (v : Ω) (S : Finset (Fin q)) : (∑ i ∈ S, w (A v) i) ≤ 1 := by
    have hS : (S.card : ℝ) ≤ exp Q :=
      le_trans (by exact_mod_cast (by simpa using S.card_le_univ : S.card ≤ q)) hq
    have he : (∑ _i ∈ S, exp (-Q)) ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact hS
    calc
      _ ≤ ∑ i ∈ S, (exp (-Q) + chance A B (A v) i) / 2 := by
        refine sum_le_sum fun i _ => ?_
        unfold w
        split <;> linarith [exp_pos (-Q), chance_nonneg A B (A v) i]
      _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith [chance_sum A B (A v) S]
  have hcost (ω : Ω) : -log (w (A ω) (B ω)) ≤
      log 2 + Q/32 + (if light A B Q (A ω) (B ω) then Q else 0) := by
    unfold w
    split_ifs with h
    · rw [log_div (exp_pos _).ne' (by norm_num), log_exp]
      linarith
    · have hh : exp (-Q/32) < chance A B (A ω) (B ω) := lt_of_not_ge h
      have ht := log_le_log (exp_pos _) hh.le
      rw [log_exp] at ht
      rw [log_div (chance_pos _ _ _).ne' (by norm_num)]
      linarith
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have h := (le_div_iff₀ hn).mp (hB.trans (entropy_le_cost A B w hw (fun ω => hsum ω _)))
  have hs := h.trans (sum_le_sum fun ω _ => hcost ω)
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ] at hs
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < Q)).mp
  unfold lightSet
  linarith [mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ Q / 100) hn.le, mul_nonneg hn.le (by linarith : 0 ≤ Q)]

private theorem pair_count (S : Fin k → Finset Ω) (B : Finset Ω)
    (hS : ∀ i, (Fintype.card Ω : ℝ) / 5 ≤ (S i).card)
    (hB : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ B.card) :
    (k : ℝ)^2 * Fintype.card Ω / 25 ≤ (k : ℝ)^2 * B.card + (k : ℝ) * Fintype.card Ω := by
  let N : ℝ := Fintype.card Ω
  let X := fun (i : Fin k) (ω : Ω) => if ω ∈ S i then (1 : ℝ) else 0
  let Z := fun ω => ∑ i, X i ω
  have h₁ : (k : ℝ) * (N/5) ≤ ∑ ω, Z ω := by
    unfold Z X
    rw [sum_comm]
    simp only [sum_boole, filter_mem_eq_inter, univ_inter]
    simpa [nsmul_eq_mul, N] using sum_le_sum (s := univ) fun i _ => hS i
  have h₂ (i j : Fin k) :
      (∑ ω, X i ω * X j ω) ≤ (B.card : ℝ) + if j = i then N else 0 := by
    have he (ω : Ω) : X i ω * X j ω = if ω ∈ S i ∩ S j then (1 : ℝ) else 0 := by
      by_cases hi : ω ∈ S i <;> by_cases hj : ω ∈ S j <;> simp [X, hi, hj]
    simp only [he, sum_boole, filter_mem_eq_inter, univ_inter]
    by_cases h : j = i
    · subst j
      simp only [↓reduceIte, inter_self]
      have hu : ((S i).card : ℝ) ≤ N := by unfold N; exact_mod_cast (S i).card_le_univ
      exact hu.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · simpa [h] using (Nat.cast_le (α := ℝ)).mpr (hB i j (Ne.symm h))
  have h₃ : (∑ ω, Z ω ^ 2) ≤ (k : ℝ)^2 * B.card + (k : ℝ) * N := by
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h₂ i j
    rw [show (∑ ω, Z ω^2) = ∑ i, ∑ j, ∑ ω, X i ω * X j ω by
      simp only [Z, sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun ω _ => mul_comm _ _]
    apply h.trans
    simp [sum_add_distrib, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h₄ := sum_le_sum (s := univ) fun ω _ => sq_nonneg (Z ω - (k : ℝ) / 5)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum] at h₄
  unfold N at *
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)]

/-- For an exchangeable family, the chance that two specified members
are both light is at least `0.039` when `k ≥ 1000`. -/
theorem two_light [Nonempty Ω] (S : Fin k → Finset Ω) (B : Finset Ω) (hk : 1000 ≤ k)
    (hS : ∀ i, (Fintype.card Ω : ℝ) / 5 ≤ (S i).card)
    (hB : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ B.card) :
    (0.039 : ℝ) ≤ (B.card : ℝ) / Fintype.card Ω := by
  have hk' : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ≤ (k : ℝ)^2/1000 := by nlinarith
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card Ω)).mpr
  apply (mul_le_mul_iff_right₀ (by nlinarith : 0 < (k : ℝ)^2)).mp
  linarith [pair_count S B hS hB, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ)
    (Fintype.card Ω))]

theorem label_chance [Fintype V] (A : Ω → α) (X : Ω → V) (label : V → Fin q)
    (a : α) (i : Fin q) :
    (∑ v with label v = i, chance A X a v) = chance A (label ∘ X) a i := by
  let S := univ.filter fun ω => A ω = a
  have he (v : V) : (univ.filter fun ω => A ω = a ∧ X ω = v) = S.filter fun ω => X ω = v := by
    ext ω; simp [S]
  simp only [chance, ← sum_div, he, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter S _ X]
  congr 3
  ext ω
  simp [S]

/-- Discard heavy labels. Each remaining label has mass at most `exp (-Q/32)`. -/
theorem label_cap [Fintype V] (A : Ω → α) (X : Ω → V) (label : V → Fin q)
    (Q : ℝ) (ω : Ω) (i : Fin q) :
    (∑ v with label v = i, if light A (label ∘ X) Q (A ω) (label v) then
      chance A X (A ω) v else 0) ≤ exp (-Q/32) := by
  have he : (∑ v with label v = i, if light A (label ∘ X) Q (A ω) (label v) then
      chance A X (A ω) v else 0) =
      ∑ v with label v = i, if light A (label ∘ X) Q (A ω) i then chance A X (A ω) v else 0 := by
    refine sum_congr rfl fun v hv => ?_
    rw [(mem_filter.mp hv).2]
  rw [he]
  by_cases hl : light A (label ∘ X) Q (A ω) i
  · simp only [hl, ↓reduceIte, label_chance]
    exact hl
  · simp [hl, (exp_pos _).le]

/-- Equal one- and two-coordinate laws are the only consequences of
exchangeability needed for the information gain at a single draw. -/
theorem information_per_draw [Nonempty Ω] [Fintype V] (A : Ω → α) (X Y : Ω → V)
    (G : SimpleGraph V) (label : V → Fin q) {Q : ℝ} {U : Fin q → Set V}
    (hQ : 60000 ≤ Q) (hq : (q : ℝ) ≤ exp Q) (hs : sparse G q Q U)
    (hU : ∀ v, v ∈ U (label v)) (hadj : ∀ ω, G.Adj (Y ω) (X ω))
    (hdiff : ∀ ω, label (Y ω) ≠ label (X ω))
    (heq : ∀ ω y, chance A Y (A ω) y = chance A X (A ω) y)
    (hB : Q / 4 ≤ entropy (label ∘ X) A)
    (hk : 1000 ≤ k) (Z : Fin k → Ω → V)
    (single : ∀ i, (lightSet A (label ∘ X) Q).card =
      (lightSet A (label ∘ Z i) Q).card)
    (pair : ∀ i j, i ≠ j →
      (lightSet A (label ∘ Z i) Q ∩ lightSet A (label ∘ Z j) Q).card =
      (lightSet A (label ∘ X) Q ∩ lightSet A (label ∘ Y) Q).card) :
    Q/10000 ≤ entropy X A - entropy X (joint A Y) := by
  let L := fun a v => light A (label ∘ X) Q a (label v)
  refine light_information A X Y G label L hQ hs hU heq (label_cap A X label Q) ?_
  have he (ω : Ω) (i : Fin q) :
      chance A (label ∘ Y) (A ω) i = chance A (label ∘ X) (A ω) i := by
    rw [← label_chance, ← label_chance]
    simp_rw [heq ω]
  have he' : (univ.filter fun ω => lightEvent G label L (A ω) (X ω) (Y ω)) =
      lightSet A (label ∘ X) Q ∩ lightSet A (label ∘ Y) Q := by
    ext ω
    unfold lightSet
    rw [mem_inter, mem_filter, mem_filter, mem_filter]
    simp only [mem_univ, true_and, lightEvent, L, hadj, light, Function.comp_apply, he]
    exact and_iff_right (hdiff ω)
  rw [he']
  refine two_light (fun i => lightSet A (label ∘ Z i) Q) _ hk ?_
    (fun i j h => (pair i j h).le)
  exact fun i => (many_light A _ hQ hq hB).trans_eq (congrArg (Nat.cast : ℕ → ℝ) (single i))

end
end LocallyRamsey.Power
