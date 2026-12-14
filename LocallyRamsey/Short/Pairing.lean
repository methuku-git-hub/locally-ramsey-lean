module

public import LocallyRamsey.Short.Experiment

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {I J : Type} [DecidableEq I] [DecidableEq J] {A : Finset I} {S : I → Finset J}

def hits (A : Finset I) (S : I → Finset J) (j : J) := A.filter fun i => j ∈ S i

omit [DecidableEq I] in
@[simp] theorem mem_hits {j : J} {i : I} : i ∈ hits A S j ↔ i ∈ A ∧ j ∈ S i :=
  mem_filter

def coversPairs (A : Finset I) (S : I → Finset J) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ k, hits A S k = {i,j}

def paired (A : Finset I) (S : I → Finset J) :=
  ∀ i ∈ A, ∃ b, core A S i b

theorem paired.erase (hp : paired A S) {i : I} (hi : i ∈ A) :
    paired (A.erase i) (fun j => S j \ S i) := by
  intro j hj
  obtain ⟨b,hb,hs,h⟩ := hp j (mem_erase.mp hj).2
  have hi' : i ∈ A.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
  have hsub : (A.erase i).erase j ⊆ A.erase j := erase_subset_erase _ (erase_subset _ _)
  refine ⟨b,hb.mono (coe_subset.mpr hsub),?_,?_⟩
  · ext k
    rw [mem_sdiff, hs, mem_image, mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      have hne : x ≠ i := by
        rintro rfl
        have he : b x ∈ S x ∩ S j := by rw [h _ hi']; simp
        exact hn (mem_inter.mp he).1
      exact ⟨x,by simp at hx ⊢; tauto,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hsub hx,rfl⟩,?_⟩
      intro hxi
      have hmem : b x ∈ S i ∩ S j := mem_inter.mpr
        ⟨hxi, by rw [hs]; exact mem_image_of_mem b (hsub hx)⟩
      rw [h _ hi',mem_singleton] at hmem
      exact (mem_erase.mp (mem_erase.mp hx).2).1 (hb (hsub hx) hi' hmem)
  · intro x hx
    have hi'' : b x ∉ S i := by
      intro hxi
      have hmem : b x ∈ S i ∩ S j := mem_inter.mpr
        ⟨hxi, by rw [hs]; exact mem_image_of_mem b (hsub hx)⟩
      rw [h _ hi',mem_singleton] at hmem
      exact (mem_erase.mp (mem_erase.mp hx).2).1 (hb (hsub hx) hi' hmem)
    have eq : (S x \ S i) ∩ (S j \ S i) = (S x ∩ S j) \ S i := by
      ext k
      simp only [mem_inter,mem_sdiff]
      tauto
    rw [eq,h x (hsub hx)]
    exact sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hi'')

theorem paired.two (hp : paired A S) (k : J) : (hits A S k).card ≤ 2 := by
  by_cases h : (hits A S k).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨ha,hk⟩ := mem_hits.mp hi
    obtain ⟨b,hb,hs,h⟩ := hp i ha
    rw [hs] at hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have ht : hits A S (b j) ⊆ {i,j} := by
      intro x hx
      by_cases he : x = i
      · simp [he]
      obtain ⟨hx,hk⟩ := mem_hits.mp hx
      have hx' := mem_erase.mpr ⟨he,hx⟩
      have hh : b j ∈ S x ∩ S i :=
        mem_inter.mpr ⟨hk,by rw [hs]; exact mem_image_of_mem b hj⟩
      rw [h x hx',mem_singleton] at hh
      simp [hb hj hx' hh]
    exact (card_le_card ht).trans (by simpa using card_insert_le i ({j} : Finset I))
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Choose exactly one reserved observation for each unordered pair. -/
theorem reserve [Fintype J] [Nonempty J] (h : coversPairs A S) :
    ∃ M : Finset J, paired A (fun i => S i ∩ M) := by
  let C := fun k : J => hits A S k
  -- Choose one representative in every nonempty fibre of the map C.
  let pick := fun H : Finset I => if e : ∃ k, C k = H then {e.choose} else (∅ : Finset J)
  let M := univ.filter fun k => (C k).card = 2 ∧ k ∈ pick (C k)
  by_cases hj : Nonempty J
  · let b := fun i j : I => if e : ∃ k, C k = {i,j} then e.choose else Classical.choice hj
    have be (i j : I) (hi : i ∈ A) (hja : j ∈ A) (hne : i ≠ j) :
        C (b i j) = {i,j} ∧ b i j ∈ M := by
      have e : ∃ k, C k = {i,j} := h i hi j hja hne
      have eq : b i j = e.choose := dite_eq_left e
      refine ⟨by rw [eq]; exact e.choose_spec,?_⟩
      rw [eq,mem_filter,e.choose_spec]
      simp [pick,e,hne]
    refine ⟨M,?_⟩
    intro i hi
    have he (j : I) (hj : j ∈ A.erase i) := be i j hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    have hb (j : I) (hj : j ∈ A.erase i) : b i j ∈ S j ∩ M ∧ b i j ∈ S i ∩ M := by
      have h1 : j ∈ C (b i j) := by rw [(he j hj).1]; simp
      have h2 : i ∈ C (b i j) := by rw [(he j hj).1]; simp
      exact ⟨mem_inter.mpr ⟨(mem_hits.mp h1).2,(he j hj).2⟩,
        mem_inter.mpr ⟨(mem_hits.mp h2).2,(he j hj).2⟩⟩
    have cover (k : J) (hk : k ∈ S i ∩ M) : ∃ j ∈ A.erase i, b i j = k := by
      obtain ⟨hk1,hk2⟩ := mem_inter.mp hk
      obtain ⟨_,hl,hp⟩ := mem_filter.mp hk2
      have hi' : i ∈ C k := mem_hits.mpr ⟨hi,hk1⟩
      obtain ⟨j,hj⟩ := card_eq_one.mp (show ((C k).erase i).card = 1 by
        rw [card_erase_of_mem hi',hl])
      have hc : C k = {i,j} := by rw [← hj,insert_erase hi']
      have hmem := mem_erase.mp (show j ∈ (C k).erase i by simp [hj])
      refine ⟨j,mem_erase.mpr ⟨hmem.1,(mem_hits.mp hmem.2).1⟩,?_⟩
      have h0 : ∃ l, C l = {i,j} := ⟨k,hc⟩
      rw [hc] at hp
      unfold pick at hp
      rw [dite_eq_left h0, mem_singleton] at hp
      exact (dite_eq_left h0).trans hp.symm
    refine ⟨b i,?_,?_,?_⟩
    · intro j hj l hl hbl
      have eq := (he j hj).1
      rw [hbl,(he l hl).1] at eq
      have hj' : j ∈ ({i,l} : Finset I) := by rw [eq]; simp
      exact mem_singleton.mp ((mem_insert.mp hj').resolve_left (mem_erase.mp hj).1)
    · exact Subset.antisymm (fun k hk => mem_image.mpr (cover k hk))
        (image_subset_iff.mpr (fun j hj => (hb j hj).2))
    · intro j hj
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr (hb j hj)))
      intro k hk
      obtain ⟨hk',hk⟩ := mem_inter.mp hk
      obtain ⟨l,hl,rfl⟩ := cover k hk
      have hj' : j ∈ C (b i l) := mem_hits.mpr ⟨(mem_erase.mp hj).2,(mem_inter.mp hk').1⟩
      rw [(he l hl).1] at hj'
      have hje : j = l := mem_singleton.mp ((mem_insert.mp hj').resolve_left (mem_erase.mp hj).1)
      rw [hje]; simp
  · exact False.elim (hj inferInstance)

end Signal
end
end LocallyRamsey.Short
