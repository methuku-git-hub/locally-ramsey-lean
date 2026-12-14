module

public import LocallyRamsey.Short.Experiment

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V}

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

omit [Fintype I] [DecidableEq I] in
theorem next_mass (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hm : ∀ j ∈ A, 0 < R.mean (f j))
    (t : I → Z) (x : V) :
    mass R A (s.nextWeight G f t x) = mass R A f *
      ∏ j ∈ A, √(s.avoid G (positiveLaw R (f j)) (t j) x) := by
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← sqrt_mul (hm j hj).le,avoid,law_mean (hf j hj) (hm j hj)]
  congr 2
  funext y
  unfold nextWeight
  split <;> simp

def chosen (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  s.good G (positiveLaw R (f i)) (fun j => positiveLaw R (f j)) (A.erase i) d

def bad (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  Function.update f i (cut (fun x => ¬s.chosen G R A i f d x) (f i))

def cheap (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  (∑ j ∈ A.erase i, s.law.mean (s.pair G (positiveLaw R (f i)) (positiveLaw R (f j)) d)) ≤
    ((A.erase i).card:ℝ) - 2 * (((A.erase i).card:ℝ)+1)*d

omit [Fintype I] in
theorem bad_mass (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x)
    (hm : ∀ j ∈ A, 0 < R.mean (f j)) (hd : 0 < d) (hle : d ≤ 1)
    (hs : s.cheap G R A i f d) :
    (R.mean (s.bad G R A i f d i) < R.mean (f i)) ∧
    mass R A (s.bad G R A i f d) ≤ (1-d) * mass R A f := by
  let B := s.chosen G R A i f d
  have he : s.bad G R A i f d i = cut (fun x => ¬B x) (f i) := Function.update_self _ _ _
  have h := s.bad_small G (positiveLaw R (f i)) (fun j => positiveLaw R (f j)) hd hs
  have h1 := mul_le_mul_of_nonneg_left h (hm i hi).le
  rw [law_mean (hf i hi) (hm i hi)] at h1
  have h2 : R.mean (s.bad G R A i f d i) ≤ R.mean (f i) * (1-2*d) := by
    rw [he]
    apply le_trans _ h1
    apply R.mean_mono
    intro x
    unfold cut B chosen
    split_ifs <;> first | simp; done | grind
  constructor
  · linarith only [h2,mul_pos (hm i hi) hd]
  have h3 : √(R.mean (s.bad G R A i f d i)) ≤ (1-d)*√(R.mean (f i)) := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
    rw [mul_pow,sq_sqrt (hm i hi).le]
    linarith only [h2, mul_nonneg (sq_nonneg d) (hm i hi).le]
  unfold mass
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => √(R.mean (f j))) hi,← mul_assoc]
  have he' : (∏ j ∈ A.erase i, √(R.mean (s.bad G R A i f d j))) =
      ∏ j ∈ A.erase i, √(R.mean (f j)) := by
    apply prod_congr rfl
    intro j hj
    unfold bad
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he']
  exact mul_le_mul_of_nonneg_right h3 (mass_nonneg R (A.erase i) f)

/-- Remove a single position. The branch in which it fails the row test
is covered by a strict restriction at the same number of positions. -/
theorem eliminate {b : I → J} (hc : core A S i b) (hi : i ∈ A)
    (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hm : ∀ j ∈ A, 0 < R.mean (f j))
    (hd : 0 < d) (hs : s.cheap G R A i f d)
    {K : ℝ} (hk : 0 ≤ K)
    (hnext : ∀ t x, s.experiment G R (A.erase i) (fun j => S j \ S i)
      (s.nextWeight G f t x) ≤ K * mass R (A.erase i) (s.nextWeight G f t x)) :
    s.experiment G R A S f ≤ s.experiment G R A S (s.bad G R A i f d) +
      (K * √2 * exp (-(A.card:ℝ)*d)) * mass R A f := by
  let D := A.erase i
  let P := positiveLaw R (f i)
  let W := fun j => positiveLaw R (f j)
  let B := s.chosen G R A i f d
  let a := fun t : I → Z => fun x : V => ∏ j ∈ D, s.w (t j) x
  let c := fun t => normFactor R (s.rowWeight f A i t)
  let L := fun t x => R.mean (f i) * a t x / c t
  have hp (t : I → Z) (x : V) : 0 ≤ a t x :=
    prod_nonneg fun j _ => (s.positive _ _).le
  have cp (t : I → Z) : 0 < c t := norm_pos R _
  have l0 (t : I → Z) (x : V) : 0 ≤ L t x := div_nonneg
    (mul_nonneg (hm i hi).le (hp t x)) (cp t).le
  have l1 (t : I → Z) : P.mean (L t) ≤ 1 := by
    have aux : P.mean (L t) = R.mean (weight R (s.rowWeight f A i t)) := by
      rw [Short.weight_mean]
      change (∑ x, P.prob x * (R.mean (f i) * a t x / c t)) =
        R.mean (fun x => f i x * a t x) / c t
      rw [← law_mean (hf i hi) (hm i hi)]
      change _ = (R.mean (f i) * ∑ x, P.prob x * a t x) / c t
      rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro x _
      ring
    rw [aux]; exact weight_one R _
  have l2 (t : I → Z) (x : V) : L t x ≤ 2 * R.mean (f i) * a t x := by
    unfold L
    rw [div_le_iff₀ (cp t)]
    have he : 1/2 ≤ c t := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (hm i hi).le (hp t x))]
  have bound := s.row_bound (A := D) G P W hd hs L l0 l1 (hm i hi).le l2
  let r := K * mass R D f
  have hD : (D.card:ℝ) + 1 = (A.card:ℝ) := by exact_mod_cast card_erase_add_one hi
  rw [hD] at bound
  have hb := mul_le_mul_of_nonneg_left bound (show 0 ≤ r from mul_nonneg hk (mass_nonneg _ _ _))
  have eq : r * (√(2 * R.mean (f i)) * exp (-(A.card:ℝ)*d)) =
      (K * √2 * exp (-(A.card:ℝ)*d)) * mass R A f := by
    rw [sqrt_mul (by norm_num),show mass R A f = √(R.mean (f i)) * mass R D f from
      (mul_prod_erase A _ hi).symm]
    unfold r
    ring
  rw [eq, ← FiniteLaw.mean_mul_const] at hb
  apply (s.experiment_split G R hi hf hc B).trans
  apply add_le_add_right
  apply le_trans _ hb
  apply FiniteLaw.mean_mono
  intro t
  have he (g : V → ℝ) : P.mean (fun x => L t x * g x) =
      R.mean (fun x => weight R (s.rowWeight f A i t) x * g x) := by
    have h := law_mean (hf i hi) (hm i hi) (fun x => a t x / c t * g x)
    rw [← FiniteLaw.mean_mul_const] at h
    apply Eq.trans _ (h.trans _)
    · apply congrArg P.mean
      funext x
      unfold L; ring
    · apply congrArg R.mean
      funext x
      change _ = f i x * a t x / c t * g x
      ring
  let v := fun x => ∏ j ∈ D, √(s.avoid G (W j) (t j) x)
  have e : P.mean (fun x => if B x then L t x * v x else 0) =
      R.mean (fun x => weight R (s.rowWeight f A i t) x * (if B x then v x else 0)) := by
    rw [← he (fun x => if B x then v x else 0)]
    simp only [mul_ite,mul_zero]
  change _ ≤ r * P.mean (fun x => if B x then L t x * v x else 0)
  rw [e, ← FiniteLaw.mean_mul_const]
  apply R.mean_mono
  intro x
  by_cases hx : B x
  · rw [ite_eq_left hx,ite_eq_left hx, mul_left_comm r]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg R (mul_nonneg (hf i hi x) (hp t x)))
    apply (hnext t x).trans_eq
    rw [s.next_mass G (fun j hj => hf j (mem_erase.mp hj).2)
      (fun j hj => hm j (mem_erase.mp hj).2),← mul_assoc]
  · simp [hx]

end Signal
end
end LocallyRamsey.Short
