module

public import LocallyRamsey.Power.Restrictions
public import LocallyRamsey.Power.Sampling

@[expose] public section

/-! # The path argument

This file isolates the probabilistic input still needed for the second tree.
For each step the input specifies the finite variables, support sizes
and symmetry and information hypotheses of the conditional experiment.
The two local inequalities and the final width bound then follow.
-/

namespace LocallyRamsey.Power
open Real Finset
open scoped Classical
noncomputable section

/-- Data at a single step. The two consecutive pairs of numbers are
the divergences of the remaining choices and the entropies of the endpoint.
The full choice record has `exp M` possible values before conditioning,
and the record in a single branch has `exp N` possible values. -/
def RepresentsStep (t : ℕ) (Q K H K' H' : ℝ) : Prop :=
  ∃ (Ω α β γ δ σ : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
    (R : Fin t → Ω → α) (Y : Fin t → Ω → β)
    (A : Ω → γ) (L : Ω → δ) (U : Ω → σ) (M N : ℝ),
      (∀ ω, (((cell A ω).image L).card : ℝ) ≤ exp (t * Q)) ∧
      (∀ ω, (((cell (joint (joint A L) (vector R)) ω).image U).card : ℝ) ≤ exp (M - t * N)) ∧
      K = M - entropy U A ∧
      K' = N - entropy (selected R) (revealed R Y (joint A L)) ∧
      H = entropy (selected Y) (fun p : Fin t × Ω => A p.2) ∧
      H' = entropy (selected Y) (revealed R Y (joint A L))

theorem RepresentsStep.bounds {t : ℕ} {Q K H K' H' : ℝ} (ht : 0 < t)
    (e : RepresentsStep t Q K H K' H') :
    H' ≤ H ∧ K' ≤ K / t + Q + (H - H') := by
  obtain ⟨Ω, α, β, γ, δ, σ, fin, ne, R, Y, A, L, U, M, N, hL, hU,
    rfl, rfl, rfl, rfl⟩ := e
  let _ : NeZero t := ⟨ht.ne'⟩
  exact ⟨entropy_condition _ (fun z => z.2.1.1) (fun _ => rfl), entropy_step R Y A L U hL hU⟩

variable {V : Type*} {q d r m : ℕ}

/-- Remaining path construction and sampling estimate, for one tree.
The chosen cliques may depend arbitrarily on the restriction. -/
def PathInput (G : SimpleGraph V) (f : Path q d ↪ V) (m r : ℕ) (Q : ℝ) : Prop :=
  ∀ (A : Choices q m d → Finset (Path q d)) (t : Path q d),
    (∀ ω, A ω ⊆ kept ω ∧ (G.comap f).IsNClique r (A ω)) →
    Fintype.card (Choices q m d) ≤ q^d * (univ.filter fun ω => t ∈ shapes (A ω)).card →
    ∃ K H : ℕ → ℝ,
      (∀ i, 0 ≤ K i) ∧ (∀ i, 0 ≤ H i) ∧ K 0 ≤ d*Q ∧ H 0 ≤ d*Q ∧
      (∀ i : Fin d, RepresentsStep (arity t i) Q (K i.val) (H i.val) (K (i.val+1)) (H (i.val+1))) ∧
      (∀ i : Fin d, SampleInput (arity t i) Q (K i.val) (H i.val - H (i.val+1)))

/-- With this input, some restriction keeps exactly `m^d` vertices and
has no clique of order `r`. -/
theorem restriction_without_clique {G : SimpleGraph V} {f : Path q d ↪ V} {Q : ℝ}
    (hd : 0 < d) (hm : m ≤ q) (hr : exp (20*d) ≤ (r : ℝ)) (hQ : 60000 ≤ Q)
    (path : PathInput G f m r Q) :
    ∃ B : Finset V, B.card = m^d ∧ ¬ ∃ K ⊆ B, G.IsNClique r K := by
  by_contra! hall
  have h (ω : Choices q m d) : ∃ K ⊆ (kept ω).map f, G.IsNClique r K :=
    hall _ (by rw [card_map, card_kept])
  obtain ⟨A, t, ha, hw, hf⟩ := frequent_clique_shape hd hm hr h
  obtain ⟨K, H, hK, hH, h₀, h₁, step, sample⟩ := path A t ha hf
  have hs (i : Fin d) := RepresentsStep.bounds (by unfold arity; omega) (step i)
  have he := width_le t K H (by linarith : 0 < Q) hK hH h₀ h₁ (fun i => (hs i).1)
    (fun i => (hs i).2) (fun i => sampling_alternative hQ (sample i))
  linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem independent_in_range {b k a : ℕ} {G : SimpleGraph V} {f : Path b a ↪ V}
    (hf : Good (dense G b k) f) {I : Finset V} (hs : I ⊆ univ.map f) (hi : Gᶜ.IsNClique r I) :
    r ≤ k^a := by
  rw [← hi.card_eq]
  refine (card_le_card ?_).trans (independent_le I hi.isClique hf)
  intro v hv
  obtain ⟨x, _, rfl⟩ := mem_map.mp (hs hv)
  exact mem_filter.mpr ⟨hv, Set.mem_range_self _⟩

/-- Finite reduction at a fixed choice of parameters. -/
theorem threshold_from_trees {a b k n : ℕ} {Q : ℝ}
    (hd : 0 < d) (hm : m ≤ q) (hr : exp (20*d) ≤ (r : ℝ)) (hQ : 60000 ≤ Q)
    (hk : k^a < r)
    (trees : ∀ G : SimpleGraph (Fin n),
      Mixed (dense G b k) (sparse G q Q) (a+d) Set.univ)
    (path : ∀ (G : SimpleGraph (Fin n)) (f : Path q d ↪ Fin n),
      Good (sparse G q Q) f → PathInput G f m r Q) :
    min (b^a) (m^d) < threshold n r := by
  obtain ⟨G, hG⟩ := exists_graph_at_threshold n r
  by_contra! hsmall
  rcases extract_trees (dense_hereditary G) (sparse_hereditary G Q) (trees G)
      (a := a) (d := d) le_rfl with ⟨f, _, hf⟩ | ⟨f, _, hf⟩
  · let B := (univ : Finset (Path b a)).map f
    have hB : B.card = b^a := by simp [B, Path]
    obtain ⟨I, hI, hi⟩ := (hG.mono (hsmall.trans (min_le_left _ _)) B hB).2
    exact hk.not_ge (independent_in_range hf hI hi)
  · obtain ⟨B, hB, hfree⟩ := restriction_without_clique hd hm hr hQ (path G f hf)
    exact hfree (hG.mono (hsmall.trans (min_le_right _ _)) B hB).1

end
end LocallyRamsey.Power
