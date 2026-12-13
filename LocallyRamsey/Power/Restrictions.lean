module

public import LocallyRamsey.Power.Trees
public import LocallyRamsey.Power.Budget

@[expose] public section

/-! # Uniform restrictions of the second tree

An outcome specifies the children kept at every node, even nodes which
are never reached. Uniform counting on these outcomes is exactly the
independent experiment of the working note.
-/

namespace LocallyRamsey.Power
open Finset Real
open scoped Classical
noncomputable section

variable {q m d r : ℕ} {V : Type*}

/-- All choices of `m` of the `q` children at each internal node. -/
def Choices (q m : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => {S : Finset (Fin q) // S.card = m} × (Fin q → Choices q m d)

instance choicesFintype (q m : ℕ) : (d : ℕ) → Fintype (Choices q m d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    letI := choicesFintype q m d
    inferInstanceAs (Fintype ({S : Finset (Fin q) // S.card = m} × (Fin q → Choices q m d)))

theorem choices_nonempty (hm : m ≤ q) (d : ℕ) : Nonempty (Choices q m d) := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin q))) (by simpa using hm)
  induction d with
  | zero => exact ⟨()⟩
  | succ d ih => exact ⟨(⟨S, hS⟩, fun _ => Classical.choice ih)⟩

/-- The paths that survive all the choices at their successive nodes. -/
def kept : {d : ℕ} → Choices q m d → Finset (Path q d)
  | 0, _ => univ
  | _d+1, ω => univ.filter fun x => x 0 ∈ ω.1.val ∧ Fin.tail x ∈ kept (ω.2 (x 0))

theorem kept_below (ω : Choices q m (d+1)) (i : Fin q) :
    below (kept ω) i = if i ∈ ω.1.val then kept (ω.2 i) else ∅ := by
  ext x
  by_cases hi : i ∈ ω.1.val <;> simp [below, kept, hi, Fin.tail_cons]

theorem card_kept (ω : Choices q m d) : (kept ω).card = m ^ d := by
  induction d with
  | zero => simp [kept, Path]
  | succ d ih =>
    rw [card_eq_sum_below]
    simp only [kept_below, apply_ite Finset.card, ih, card_empty]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, ω.1.property, pow_succ']

/-- At every outcome choose one clique in the surviving leaves. A fixed
shape then occurs with probability at least `q^(-d)` in the chosen cliques. -/
theorem frequent_clique_shape {G : SimpleGraph V} {f : Path q d ↪ V}
    (hd : 0 < d) (hm : m ≤ q) (hr : exp (20*d) ≤ (r : ℝ))
    (hall : ∀ ω : Choices q m d, ∃ K ⊆ (kept ω).map f, G.IsNClique r K) :
    ∃ (A : Choices q m d → Finset (Path q d)) (t : Path q d),
      (∀ ω, A ω ⊆ kept ω ∧ (G.comap f).IsNClique r (A ω)) ∧
      2600 * (d : ℝ) < width t ∧
      Fintype.card (Choices q m d) ≤ q^d * (univ.filter fun ω => t ∈ shapes (A ω)).card := by
  let _ := choices_nonempty hm d
  have h (ω : Choices q m d) :
      ∃ K ⊆ kept ω, (G.comap f).IsNClique r K := by
    obtain ⟨K, hs, hK⟩ := hall ω
    exact clique_preimage_of_embedding f hs hK
  choose A ha hg using h
  obtain ⟨t, ht, hf⟩ := frequent_shape hd hr A fun ω => (hg ω).card_eq.ge
  exact ⟨A, t, fun ω => ⟨ha ω, hg ω⟩, ht, hf⟩

end
end LocallyRamsey.Power
