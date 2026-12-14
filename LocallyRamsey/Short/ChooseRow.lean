module

public import LocallyRamsey.Short.PairScore

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ} {A : Finset J}

def uniformOn (A : Finset J) (ha : A.Nonempty) : FiniteLaw A where
  prob _ := (A.card : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
    simp [h.ne']

theorem uniformOn_mean (ha : A.Nonempty) (f : J → ℝ) :
    (uniformOn A ha).mean (fun i => f i.val) = (∑ i ∈ A, f i) / A.card := by
  rw [div_eq_inv_mul]
  unfold FiniteLaw.mean
  simp only [uniformOn, ← mul_sum]
  congr 1
  exact (sum_subtype A (fun _ => Iff.rfl) f).symm

def mixture {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V) : FiniteLaw V where
  prob := fun x => p.mean (fun i => (U i).prob x)
  nonneg := fun x => p.mean_nonneg fun i => (U i).nonneg _
  total := by
    rw [← p.mean_sum univ (fun x i => (U i).prob x)]
    have he (i : I) : ∑ x, (U i).prob x = 1 := (U i).total
    simp_rw [he, FiniteLaw.mean_const]

theorem mixture_mean {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (f : V → ℝ) : (mixture p U).mean f = p.mean (fun i => (U i).mean f) := by
  change (∑ x, (mixture p U).prob x * f x) = p.mean (fun i => ∑ x, (U i).prob x * f x)
  rw [p.mean_sum univ (fun x i => (U i).prob x * f x)]
  simp only [mean_right, mixture]

theorem mean_root (p : FiniteLaw Z) (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    p.mean (fun z => √(f z)) ≤ √(p.mean f) := by
  have h := p.sq_mean_le_mean_sq fun z => √(f z)
  simp only [sq_sqrt (hf _)] at h
  exact le_sqrt_of_sq_le h

theorem some_le_mean (p : FiniteLaw Z) (f : Z → ℝ) :
    ∃ z, f z ≤ p.mean f := by
  by_contra! h
  have hp : ∃ z, 0 < p.prob z := by
    by_contra! hs
    have he := sum_nonpos (s := univ) (fun z _ => hs z)
    linarith [p.total]
  obtain ⟨i,hi⟩ := hp
  have ht : p.mean (fun _ => p.mean f) < p.mean f :=
    sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (h z).le (p.nonneg z))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [p.mean_const] at ht
  exact lt_irrefl _ ht

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

def pair (U V' : FiniteLaw V) (d : ℝ) (z : Z) := √(s.cross G U V' z) + d

theorem mix_cross {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (z : Z) :
    s.cross G (mixture p U) (mixture p U) z =
      p.mean fun i => p.mean fun j => s.cross G (U i) (U j) z := by
  unfold cross avoid
  simp_rw [mixture_mean]
  apply congrArg p.mean
  funext i
  rw [mean_comm p (U i) (fun j x =>
    s.w z x * (U j).mean (fun y => if G.Adj y x then 0 else s.w z y))]
  simp_rw [FiniteLaw.mean_mul_const]

theorem mix_pair {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (d : ℝ) :
    p.mean (fun i => p.mean fun j => s.law.mean (s.pair G (U i) (U j) d)) ≤
      s.law.mean (s.pair G (mixture p U) (mixture p U) d) := by
  have h (i : I) := mean_comm p s.law (fun j => s.pair G (U i) (U j) d)
  simp_rw [h]
  rw [mean_comm p s.law (fun i z => p.mean fun j => s.pair G (U i) (U j) d z)]
  apply s.law.mean_mono
  intro z
  unfold pair
  simp_rw [FiniteLaw.mean_add, FiniteLaw.mean_const]
  rw [s.mix_cross G p U]
  apply add_le_add_left
  apply le_trans _ (mean_root p _ (fun i => p.mean_nonneg fun j => s.cross_nonneg G (U i) (U j) z))
  exact p.mean_mono fun i => mean_root _ _ fun j => s.cross_nonneg G (U i) (U j) z

/-- Average over all the remaining positions first, then select a row.
Here d is the small deficit, and a is the lower bound on the edge score. -/
theorem choose_row [DecidableEq J] (U : J → FiniteLaw V)
    {R : FiniteLaw V} {M d a : ℝ} (hden : s.dense G R M a)
    (hU : ∀ i ∈ A, Dominated (U i) R M)
    (hd : 0 < d) (ha : 0 ≤ a) (hda : 8*d ≤ a^2) (hh : 1 ≤ A.card*d) :
    ∃ i ∈ A, (∑ j ∈ A.erase i, s.law.mean (s.pair G (U i) (U j) d)) ≤
      ((A.erase i).card : ℝ) - 2 * A.card*d := by
  have hn : A.Nonempty := by
    by_contra! h; simp [h] at hh; linarith
  let p := uniformOn A hn
  let f := fun i j => s.law.mean (s.pair G (U i) (U j) d)
  let u := fun i : A => U i.val
  have hu : Dominated (mixture p u) R M := fun x =>
    (p.mean_mono (fun i => hU i.val i.property x)).trans_eq (p.mean_const _)
  have hz := s.cross_small G ha (hden _ hu)
  have hm := s.mix_pair G p u d
  unfold pair at hm
  rw [FiniteLaw.mean_add,FiniteLaw.mean_const] at hm
  obtain ⟨i,hi⟩ := some_le_mean p (fun i : A => p.mean fun j : A => f i.val j.val)
  replace hi := hi.trans hm
  have h' : p.mean (fun j : A => f i.val j.val) ≤ 1 - 3*d := by
    apply hi.trans
    linarith only [hz,hda]
  rw [show p = uniformOn A hn from rfl,uniformOn_mean hn (f i.val)] at h'
  have hac : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  rw [div_le_iff₀ hac, ← add_sum_erase _ _ i.property] at h'
  have h0 : 0 ≤ f i.val i.val :=
    s.law.mean_nonneg fun z => add_nonneg (sqrt_nonneg _) hd.le
  refine ⟨i.val,i.property,?_⟩
  change (∑ j ∈ A.erase i.val, f i.val j) ≤ _
  rw [card_erase_of_mem i.property, Nat.cast_sub (card_pos.mpr hn), Nat.cast_one]
  linarith only [h',hh,h0]

end Signal
end
end LocallyRamsey.Short
