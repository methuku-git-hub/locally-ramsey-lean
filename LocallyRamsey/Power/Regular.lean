module

public import LocallyRamsey.Threshold

@[expose] public section

/-! # Regular subtrees (Lemma 5)

A leaf is a path of length `d` in the complete `q`-ary tree. A shape uses the
same type, with entry `j` meaning that every node on this level has `j+1`
children. Only the number of children is prescribed, not their labels.
-/

namespace LocallyRamsey.Power

open Finset Real
noncomputable section

abbrev Path (q d : ℕ) := Fin d → Fin q

variable {q d : ℕ}

/-- The part of a leaf set below a specified child, with the first step removed. -/
def below (A : Finset (Path q (d+1))) (i : Fin q) : Finset (Path q d) :=
  univ.filter fun x => Fin.cons i x ∈ A

/-- The set of shapes present in the tree of paths to `A`. At height zero
the empty shape occurs exactly when the unique leaf belongs to `A`. -/
def shapes : {d : ℕ} → Finset (Path q d) → Finset (Path q d)
  | 0, A => A
  | _d+1, A => univ.filter fun t =>
      (t 0).val < (univ.filter fun i => Fin.tail t ∈ shapes (below A i)).card

theorem cons_mem_shapes (A : Finset (Path q (d+1))) (j : Fin q) (t : Path q d) :
    Fin.cons j t ∈ shapes A ↔ j.val < (univ.filter fun i => t ∈ shapes (below A i)).card := by
  simp [shapes, Fin.tail_cons]

private theorem sum_paths {M : Type*} [AddCommMonoid M] (f : Path q (d+1) → M) :
    ∑ x, f x = ∑ i : Fin q, ∑ t : Path q d, f (Fin.cons i t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin q)) f,
    Fintype.sum_prod_type]
  rfl

theorem card_eq_sum_below (A : Finset (Path q (d+1))) :
    A.card = ∑ i : Fin q, (below A i).card := by
  have e := sum_paths (q := q) (d := d) (fun x => if x ∈ A then 1 else (0 : ℕ))
  simpa [below, sum_boole, filter_mem_eq_inter] using e

private theorem count_extensions (S : Finset (Fin q)) :
    (∑ j : Fin q, if j.val < S.card then 1 else (0 : ℕ)) = S.card := by
  have hs : S.card ≤ q := by simpa using S.card_le_univ
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < S.card then 1 else (0 : ℕ)),
    sum_boole]
  have he : (range q).filter (fun j => j < S.card) = range S.card := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp [he]

/-- Count a tail shape once for each child in which it occurs. If it occurs
in `l` children, there are exactly `l` ways to extend it at the root. -/
theorem card_shapes (A : Finset (Path q d)) : (shapes A).card = A.card := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [card_eq_sum_below (shapes A), card_eq_sum_below A]
    have hb (i : Fin q) (B : Finset (Path q (d+1))) :
        (below B i).card = ∑ t : Path q d, if Fin.cons i t ∈ B then 1 else 0 :=
      card_filter _ _
    simp only [hb _ (shapes A), cons_mem_shapes]
    rw [sum_comm]
    simp_rw [count_extensions]
    simp only [card_filter]
    rw [sum_comm]
    simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, ih]

/-- The sum in Lemma 5. -/
def width (t : Path q d) : ℝ := ∑ i, √(((t i).val : ℝ) + 1)

end
end LocallyRamsey.Power
