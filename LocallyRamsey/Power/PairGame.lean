module

public import LocallyRamsey.Power.Trim

@[expose] public section

/-! # The pair sampling lemma

This is the first step in the construction of the tree. It works for
arbitrary finite vertex measures, including measures with zero atoms.
-/

namespace LocallyRamsey.Power
open RandomElement Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : Bool → FiniteLaw V} {ε T : ℝ}

/-- On a retained outcome the new density is at most twice the old
one after masking. Its contribution after reweighting is no greater
than the unnormalized trimmed density. -/
theorem normalize_pair (p r : RandomElement (Test P T))
    (hT : 1 ≤ T) (he : 0 < ε) (he' : ε ≤ 1/10) :
    ∃ f : Test P T → Change P T,
      (∀ x i v, assign p r ε x * (f x).val i v ≤ trimmed p r ε x i v) ∧
      (∀ x, 1/2 ≤ minMass p r ε x → ∀ i v,
        (f x).val i v ≤ 2 * (mask r ε i v * x.val i v)) := by
  have good (x : Test P T) (h : 1/2 ≤ minMass p r ε x) (i : Bool) :
      1/2 ≤ retained p r ε x i := by
    cases i
    · exact h.trans (min_le_left _ _)
    · exact h.trans (min_le_right _ _)
  have bd (x : Test P T) (h : 1/2 ≤ minMass p r ε x) (i : Bool) (v : V) :
      trimmed p r ε x i v / retained p r ε x i ≤ 2 * (mask r ε i v * x.val i v) := by
    have hd := good x h i
    have hu := (trim_bounds p r ε x i v).2.1
    have hn := mul_nonneg (mask_mem r ε i v).1 (dens_nonneg x i v)
    exact (div_le_iff₀ (by linarith : 0 < retained p r ε x i)).mpr (by nlinarith)
  let f : Test P T → Change P T := fun x =>
    if h : 1/2 ≤ minMass p r ε x then
      ⟨fun i v => trimmed p r ε x i v / retained p r ε x i, by
        refine ⟨⟨fun i v => div_nonneg (trim_bounds p r ε x i v).1
          (retained_bounds p r ε x i).1, fun i v => ?_⟩, ?_⟩
        · exact (bd x h i v).trans (mul_le_mul_of_nonneg_left
            ((trim_bounds p r ε x i v).2.2.trans (dens_le x i v)) (by norm_num))
        · intro i
          rw [mean_scaling]
          exact div_self (by linarith [good x h i] : retained p r ε x i ≠ 0)⟩
    else unitDensity P (by linarith : 1 ≤ 2*T)
  refine ⟨f, fun x i v => ?_, fun x h i v => ?_⟩
  · by_cases h : 1/2 ≤ minMass p r ε x
    · have hm : minMass p r ε x ≤ retained p r ε x i := by
        cases i
        · exact min_le_left _ _
        · exact min_le_right _ _
      have ht : assign p r ε x ≤ retained p r ε x i := by
        unfold assign
        simp only [h, ↓reduceIte]
        nlinarith
      have hd : 0 < retained p r ε x i := by linarith
      simp only [f, h, ↓reduceDIte]
      exact (mul_le_mul_of_nonneg_right ht
        (div_nonneg (trim_bounds p r ε x i v).1 hd.le)).trans_eq (mul_div_cancel₀ _ hd.ne')
    · simp only [assign, h, ↓reduceIte, zero_mul]
      exact (trim_bounds p r ε x i v).1
  · simp only [f, h, ↓reduceDIte]
    exact bd x h i v

theorem second_response {G : SimpleGraph V} {p : RandomElement (Test P T)}
    (r : RandomElement (Test P T)) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hT : 1 ≤ T) (hlarge : 1 ≤ T*ε) (hp : Defeats G p ε) :
    ∃ a : RandomElement (Change P T), Preserves a ∧
      a.avg (fun z => r.avg (loss G z)) ≤ 8 * ε := by
  obtain ⟨f, hf, hb⟩ := normalize_pair p r hT he he'
  obtain ⟨hm, hm'⟩ := missing_mass p r hT he he' hp
  have hw (x : Test P T) := (assign_bounds p r he he' x).1
  have hc (i : Bool) (v : V) :
      p.avg (fun x => assign p r ε x * (f x).val i v) ≤ 1 :=
    (p.avg_mono fun x => hf x i v).trans (trim_average p r ε i v).2
  have hR : 1 ≤ 2*T * (1 - p.avg (assign p r ε)) :=
    by nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ T)]
  obtain ⟨a, ha, h⟩ := complete_change p (assign p r ε) f hw (he.trans_le hm) hR hc
  let g := fun z : Change P T => r.avg (loss G z)
  have hg := (h g (fun _ => r.le_avg (loss_nonneg _ _)) (fun _ => r.avg_le (loss_le _ _))).2
  have bound (x y : Test P T) :
      assign p r ε x * loss G (f x) y ≤ 4 * shared G r ε x y := by
    by_cases hx : 1/2 ≤ minMass p r ε x
    · have h₀ (i : Bool) (v : V) := mul_nonneg (dens_nonneg (f x) i v) (dens_nonneg y i v)
      have h₁ (i : Bool) (v : V) := mul_nonneg
        (mul_nonneg (mask_mem r ε i v).1 (dens_nonneg y i v)) (dens_nonneg x i v)
      have h₂ (i : Bool) (v : V) :
          (f x).val i v * y.val i v ≤ 2 * (mask r ε i v * y.val i v * x.val i v) := by
        apply (mul_le_mul_of_nonneg_right (hb x hx i v) (dens_nonneg y i v)).trans_eq
        ring
      have h₃ := clipped_le (P := P) (by norm_num : (1 : ℝ) ≤ 2) h₀ h₁ h₂ G
      apply le_trans (mul_le_of_le_one_left (loss_nonneg _ _ _) ((assign_bounds p r he he' x).2.1.trans
        (by linarith : 1 - ε ≤ 1)))
      norm_num [shared, loss] at h₃ ⊢
      exact h₃
    · simp only [assign, hx, ↓reduceIte, zero_mul]
      exact mul_nonneg (by norm_num) (shared_nonneg _ _ _ _ _)
  have hstep (x : Test P T) : assign p r ε x * g (f x) ≤ 4 * r.avg (shared G r ε x) := by
    unfold g
    rw [← avg_mul, ← avg_mul]
    exact r.avg_mono (bound x)
  have hh := p.avg_mono hstep
  rw [avg_mul] at hh
  have he₃ : 16 * ε^3 ≤ 2 * ε := by
    have h₂ := pow_le_pow_left₀ he.le he' 2
    linarith [mul_le_mul_of_nonneg_left h₂ he.le]
  refine ⟨a, ha, hg.trans ?_⟩
  linarith [compatible r he he' hT hp]

/-- Lemma 2. The proof needs only `T * ε ≥ 1`, a weaker hypothesis
than the one used in the note. The same random change works against
all tests, including tests selected after the law of the change is known. -/
theorem pair_game (G : SimpleGraph V) (P : Bool → FiniteLaw V)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hlarge : 1 ≤ T*ε) :
    ∃ a : RandomElement (Change P T), Preserves a ∧
      ((∀ x : Test P T, ε^4 ≤ a.avg (fun z => cost G z x)) ∨
       (∀ x : Test P T, a.avg (fun z => loss G z x) ≤ 10*ε)) := by
  have hT : 1 ≤ T := by nlinarith
  have hne : ∃ a : RandomElement (Change P T), Balanced coordinate a :=
    exists_preserving P (by linarith)
  rcases compact_game coordinate (cost G) (cost_continuous G) hne
      (show ε^4 < 2*ε^4 by linarith [pow_pos he 4]) with ⟨a, ha, h⟩ | ⟨p, hp⟩
  · exact ⟨a, ha, Or.inl h⟩
  have hcont : Continuous (fun z : Change P T × Test P T => -loss G z.1 z.2) :=
    (loss_continuous G).neg
  rcases compact_game coordinate (fun z y => -loss G z y) hcont hne
      (show -(10*ε) < -(9*ε) by linarith) with ⟨a, ha, h⟩ | ⟨r, hr⟩
  · refine ⟨a, ha, Or.inr fun x => ?_⟩
    have h' := h x
    rw [avg_neg] at h'
    exact neg_le_neg_iff.mp h'
  · obtain ⟨a, ha, h⟩ := second_response (p := p) r he he' hT hlarge hp
    have h' := hr a ha
    simp_rw [avg_neg] at h'
    linarith

end
end LocallyRamsey.Power
