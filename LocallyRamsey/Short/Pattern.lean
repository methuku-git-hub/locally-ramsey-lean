module

public import LocallyRamsey.Power.Densities
public import LocallyRamsey.Threshold

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} {G : SimpleGraph V}

/-- We only need test functions taking values in the closed unit interval. -/
def UnitTest (f : V → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

def restrict (G : SimpleGraph V) (f : V → ℝ) (y x : V) : ℝ :=
  if G.Adj x y then f x else 0

theorem UnitTest.restrict {f : V → ℝ} (hf : UnitTest f) (G : SimpleGraph V) (y : V) :
    UnitTest (Short.restrict G f y) := by
  intro x
  unfold Short.restrict
  split
  · exact hf x
  · norm_num

/-- A pattern receives score one whenever the prescribed vertices are assigned weight one. -/
def Witness (F : (V → ℝ) → ℝ) (K : Finset V) :=
  ∀ f, UnitTest f → (∀ x ∈ K, f x = 1) → F f = 1

variable [Fintype I]

/-- A set of vertices together with one score for each possible pattern.
The invariant counts patterns common to all the tests covering a given clique. -/
structure Frame (G : SimpleGraph V) (I : Type) [Fintype I] where
  vertices : Finset V
  score : I → (V → ℝ) → ℝ
  unit : ∀ i f, UnitTest f → 0 ≤ score i f ∧ score i f ≤ 1
  covers : ∀ K ⊆ vertices, G.IsClique (K : Set V) →
    K.card ≤ ∑ i, if Witness (score i) K then 1 else 0

def leaf (G : SimpleGraph V) (x : V) : Frame G Unit where
  vertices := {x}
  score := fun _ f => f x
  unit := fun _ _ hf => hf x
  covers := by
    intro K hs _
    by_cases h : x ∈ K
    · have e : K = {x} := Subset.antisymm hs (singleton_subset_iff.mpr h)
      have hw : Witness (fun f => f x) K := fun _ _ ht => ht x h
      simp [hw, show K.card = 1 by rw [e, card_singleton]]
    · have e : K = ∅ := eq_empty_of_forall_notMem fun y hy =>
        h ((mem_singleton.mp (hs hy)) ▸ hy)
      rw [e, card_empty]
      exact Nat.zero_le _

def rightTest (L : Frame G I) (i : I) (f : V → ℝ) (y : V) : ℝ :=
  f y * L.score i (restrict G f y)

theorem unit_right (L : Frame G I) (i : I) {f : V → ℝ} (hf : UnitTest f) :
    UnitTest (rightTest L i f) := by
  intro y
  have h := L.unit i _ (hf.restrict G y)
  exact ⟨mul_nonneg (hf y).1 h.1, by simpa [rightTest] using mul_le_mul (hf y).2 h.2 h.1 zero_le_one⟩

/-- One selected child gives a maximum. For two children, evaluate the left
test in the neighbourhood of each right vertex before taking a square root. -/
def joinScore (L R : Frame G I) (i : I) (b : Bool) (f : V → ℝ) : ℝ :=
  if b then min (L.score i f) √(R.score i (rightTest L i f)) else max (L.score i f) (R.score i f)

theorem join_unit (L R : Frame G I) (i : I) (b : Bool) (f : V → ℝ) (hf : UnitTest f) :
    0 ≤ joinScore L R i b f ∧ joinScore L R i b f ≤ 1 := by
  cases b
  · exact ⟨le_max_of_le_left (L.unit i f hf).1, max_le (L.unit i f hf).2 (R.unit i f hf).2⟩
  · exact ⟨le_min (L.unit i f hf).1 (sqrt_nonneg _), min_le_of_left_le (L.unit i f hf).2⟩

theorem join_covers (L R : Frame G I) (K : Finset V) (hs : K ⊆ L.vertices ∪ R.vertices)
    (hK : G.IsClique (K : Set V)) :
    K.card ≤ ∑ j : I × Bool, if Witness (joinScore L R j.1 j.2) K then 1 else 0 := by
  let A := K ∩ L.vertices
  let B := K \ L.vertices
  have ha : A ⊆ K := inter_subset_left
  have hb : B ⊆ K := sdiff_subset
  have hb' : B ⊆ R.vertices := fun x hx =>
    (mem_union.mp (hs (hb hx))).resolve_left (mem_sdiff.mp hx).2
  have ca := L.covers A inter_subset_right (hK.subset (coe_subset.mpr ha))
  have cb := R.covers B hb' (hK.subset (coe_subset.mpr hb))
  have ce : K.card = A.card + B.card := (card_inter_add_card_sdiff K L.vertices).symm
  rw [ce, Fintype.sum_prod_type]
  refine (Nat.add_le_add ca cb).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have one : Witness (L.score i) A ∨ Witness (R.score i) B →
      Witness (joinScore L R i false) K := by
    intro h f hf ht
    refine le_antisymm (join_unit L R i false f hf).2 ?_
    change 1 ≤ max _ _
    rcases h with h|h
    · exact le_max_of_le_left (h f hf fun x hx => ht x (ha hx)).ge
    · exact le_max_of_le_right (h f hf fun x hx => ht x (hb hx)).ge
  have both : Witness (L.score i) A → Witness (R.score i) B →
      Witness (joinScore L R i true) K := by
    intro l r f hf ht
    have he : R.score i (rightTest L i f) = 1 := by
      apply r _ (unit_right L i hf)
      intro y hy
      unfold rightTest
      rw [ht y (hb hy), one_mul]
      apply l _ (hf.restrict G y)
      intro x hx
      have hne : x ≠ y := fun he => (mem_sdiff.mp hy).2 (he ▸ (mem_inter.mp hx).2)
      exact (ite_eq_left (hK (ha hx) (hb hy) hne)).trans (ht x (ha hx))
    have hl := l f hf fun x hx => ht x (ha hx)
    simp [joinScore, he, hl]
  rw [Fintype.sum_bool]
  split_ifs <;> first | omega | grind

def join (L R : Frame G I) : Frame G (I × Bool) where
  vertices := L.vertices ∪ R.vertices
  score := fun j => joinScore L R j.1 j.2
  unit := fun j => join_unit L R j.1 j.2
  covers := join_covers L R

end
end LocallyRamsey.Short
