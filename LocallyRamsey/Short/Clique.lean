module

public import LocallyRamsey.Short.Tree

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {k h r : ℕ} {A : Patterns h}

def high (A : Patterns h) (k : ℕ) (L : Frame G A.ι) : ℝ :=
  ∑ i, if k ≤ A.count i then L.score i (fun _ => 1) else 0

theorem high_nonneg (A : Patterns h) (k : ℕ) (L : Frame G A.ι) : 0 ≤ high A k L :=
  sum_nonneg fun i _ => by
    split
    · exact (L.unit i _ (fun _ => ⟨zero_le_one, le_rfl⟩)).1
    · exact le_rfl

/-- A generating function avoids a separate binomial sum estimate. -/
theorem high_of_clique (L : Frame G A.ι) {K : Finset V}
    (hs : K ⊆ L.vertices) (hc : G.IsNClique r K)
    {v : ℝ} (hv : 1 ≤ v) (hl : v^k * (1 + v⁻¹)^h + 1 ≤ (r : ℝ)) :
    1 ≤ high A k L := by
  have hw := L.covers K hs hc.isClique
  rw [hc.card_eq] at hw
  have hu : (r : ℝ) ≤ ∑ i, if Witness (L.score i) K then (1:ℝ) else 0 := by
    exact_mod_cast hw
  have hv0 : 0 < v := by linarith
  apply le_of_add_le_add_left (a := v^k * (1+v⁻¹)^h)
  apply (hl.trans hu).trans
  rw [← A.identity, mul_sum, high, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht : UnitTest (fun _ : V => (1:ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
  by_cases hki : k ≤ A.count i
  · rw [ite_eq_left hki]
    apply le_add_of_nonneg_of_le (by positivity)
    split
    · rename_i hw
      exact (hw _ ht (fun _ _ => rfl)).ge
    · exact (L.unit i _ ht).1
  · rw [ite_eq_right hki, add_zero, inv_pow, ← div_eq_mul_inv]
    have hu' : 1 ≤ v^k / v^A.count i :=
      (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hv (by omega))
    split <;> linarith

variable [Fintype V] {P : FiniteLaw V} {B η t δ : ℝ}

theorem high_mean (p : RandomElement (Frame G A.ι))
    (hc : ∀ i, Controls p P i (4^h) (η ^ min (A.count i) k)
      (error t (min (A.count i) k))) (hη : 0 ≤ η) :
    p.avg (high A k) ≤ 2^h * (4^h * (η^k + error t k)) := by
  have hcount : ((Fintype.card A.ι : ℕ) : ℝ) = 2^h := by
    simpa [one_add_one_eq_two] using A.identity 1
  unfold high
  rw [avg_sum p univ (fun i L => if k ≤ A.count i then L.score i (fun _ => 1) else 0)]
  refine le_trans (b := ∑ _i : A.ι, (4:ℝ)^h * (η^k + error t k)) ?_ ?_
  · apply sum_le_sum
    intro i _
    by_cases hi : k ≤ A.count i
    · simp only [hi, ite_true]
      have hh := hc i (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      simpa only [min_eq_right hi, FiniteLaw.mean_const, mul_one] using hh
    · simp only [hi, ite_false, RandomElement.avg_const]
      unfold error
      positivity
  · simp [hcount]

/-- Finite form of the tree argument. All size and probability hypotheses
are explicit. No information-theoretic assumptions enter this step. -/
theorem no_local {m : ℕ} (localG : IsLocallyRamsey G m r)
    (hB : 1 ≤ B) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (rules : Rules G B η t δ) (hp : ∀ x, B^h * P.prob x ≤ δ)
    (hd : (2:ℝ)^h * δ ≤ 1/4) (hm : (m:ℝ) ≤ (2:ℝ)^h / 2)
    {v : ℝ} (hv : 1 ≤ v) (hl : v^k * (1 + v⁻¹)^h + 1 ≤ (r : ℝ))
    (hb : (2:ℝ)^h * (4^h * (η^k + error t k)) ≤ 1/8) : False := by
  obtain ⟨A,H⟩ := tree h k hB he he' ht hδ rules
  obtain ⟨p,hs,hmx,hc⟩ := H P hp
  have upper : p.avg (fun L => (L.vertices.card : ℝ)) ≤
      p.avg (fun L => (m:ℝ) + 2^h * high A k L) := by
    apply p.law.mean_mono
    intro z
    let L := p.value z
    change (L.vertices.card : ℝ) ≤ (m:ℝ) + 2^h * high A k L
    by_cases hL : m ≤ L.vertices.card
    · obtain ⟨K,hK,ck⟩ := (localG.mono hL L.vertices rfl).1
      have hb' : (L.vertices.card : ℝ) ≤ 2^h := by exact_mod_cast hmx z
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (hb'.trans
        (le_mul_of_one_le_right (by positivity) (high_of_clique L hK ck hv hl)))
    · exact le_add_of_le_of_nonneg (by exact_mod_cast (not_le.mp hL).le)
        (mul_nonneg (by positivity) (high_nonneg _ _ _))
  rw [RandomElement.avg_add, RandomElement.avg_const, RandomElement.avg_mul] at upper
  have hs' := (size_mean hs).trans upper
  have hc' := (high_mean p hc he).trans hb
  have hpos : (0:ℝ) < 2^h := by positivity
  linarith only [hs', mul_le_mul_of_nonneg_left hd hpos.le,
    mul_le_mul_of_nonneg_left hc' hpos.le, hpos, hm]

end
end LocallyRamsey.Short
