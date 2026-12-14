module

public import LocallyRamsey.Short.SmallMass
public import LocallyRamsey.Short.Elimination

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal

/-- Cost allowed for the remaining a positions out of a set of n.
The exponential saving starts when a exceeds n/2. -/
def price (n : ℕ) (d : ℝ) (a : ℕ) :=
  exp ((n:ℝ) + n*d/4*((n:ℝ)/2-a))

structure Costs (n : ℕ) (L M d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  many : 2 ≤ n*d
  saving : 2 * exp (-(n:ℝ)*d/4) ≤ d
  cap : 0 < M
  slack : (2 * L^2)^n * √(L/M) ≤ exp (-((n:ℝ)^2))

namespace Costs
variable {n a : ℕ} {L M d : ℝ} (c : Costs n L M d)
include c

theorem slack_le (ha : a ≤ n) (hL : 1 ≤ L) :
    (2 * L^2)^a * √(L/M) ≤ price n d a := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ 2 * L^2 by nlinarith) ha) (sqrt_nonneg _)).trans
  apply c.slack.trans
  rw [price,exp_le_exp]
  have hu : (a:ℝ) ≤ n := by exact_mod_cast ha
  have hd := c.pos
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left c.small (sq_nonneg (n:ℝ)),
    show 0 ≤ (n:ℝ)^2*d by positivity, sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

theorem early (ha : (a:ℝ) ≤ (n:ℝ)/2) : (2:ℝ)^a ≤ price n d a := by
  have hd := c.pos
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) a).trans
  rw [← exp_nat_mul,price,exp_le_exp]
  linarith only [ha,Nat.cast_nonneg (α := ℝ) n, mul_nonneg (show 0 ≤ (n:ℝ)*d/4 by positivity)
    (sub_nonneg.mpr ha)]

theorem later (ha : (n:ℝ)/2 < (a:ℝ)) :
    price n d (a-1) * √2 * exp (-(a:ℝ)*d) ≤ price n d a * d := by
  have ha' : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this,Nat.cast_zero] at ha
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : √2 ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  have e : price n d (a-1) * exp (-(a:ℝ)*d) ≤ price n d a * exp (-(n:ℝ)*d/4) := by
    rw [price,price,← exp_add,← exp_add,exp_le_exp,Nat.cast_sub ha',Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right ha.le c.pos.le]
  rw [mul_right_comm]
  apply (mul_le_mul e ht (sqrt_nonneg _) (by unfold price; positivity)).trans
  rw [mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left c.saving (exp_pos _).le

end Costs

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V}
  (s : Signal V Z T) (G : SimpleGraph V)

def rank (A : Finset I) (f : I → V → ℝ) :=
  ∑ i ∈ A, (univ.filter (fun x => 0 < f i x)).card

omit [Fintype I] [DecidableEq J] in
theorem bad_allowed (hf : allowed T A S f) (hi : i ∈ A) (d : ℝ) (R : FiniteLaw V) :
    allowed T A S (s.bad G R A i f d) := by
  intro j hj x
  unfold bad
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    unfold cut
    split
    · exact hf i hi x
    · have ht := zero_lt_one.trans_le s.scale
      rw [zero_mul]
      exact ⟨le_rfl,by positivity⟩
  · rw [Function.update_of_ne h]
    exact hf j hj x

omit [Fintype I] in
theorem rank_lt (hi : i ∈ A)
    (hm : R.mean (s.bad G R A i f d i) < R.mean (f i)) :
    rank A (s.bad G R A i f d) < rank A f := by
  let g := s.bad G R A i f d
  let U := fun (a : V → ℝ) => univ.filter (fun x => 0 < a x)
  have hsub : U (g i) ⊆ U (f i) := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    unfold g bad at hh
    rw [Function.update_self] at hh
    unfold cut at hh
    split at hh
    · exact mem_filter.mpr ⟨mem_univ _,hh⟩
    · exact (lt_irrefl _ hh).elim
  have hlt : (U (g i)).card < (U (f i)).card := by
    apply card_lt_card
    refine ⟨hsub,?_⟩
    intro hc
    apply hm.not_ge
    apply R.mean_mono
    intro x
    unfold bad
    rw [Function.update_self]
    unfold cut
    split
    · exact le_rfl
    · rename_i hx
      by_contra! h0
      have h1 := (mem_filter.mp (hc (mem_filter.mpr ⟨mem_univ x,h0⟩))).2
      unfold g bad at h1
      rw [Function.update_self] at h1
      unfold cut at h1
      rw [ite_eq_right hx] at h1
      exact lt_irrefl _ h1
  apply sum_lt_sum _ ⟨i,hi,hlt⟩
  intro j _
  by_cases hj : j = i
  · subst j; exact hlt.le
  · unfold bad
    rw [Function.update_of_ne hj]

end Signal
end
end LocallyRamsey.Short
