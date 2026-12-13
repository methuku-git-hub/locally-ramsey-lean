module

public import LocallyRamsey.Power.Densities
public import LocallyRamsey.Definitions

@[expose] public section

/-! # Payoffs in the game on two vertices -/

namespace LocallyRamsey.Power
open Finset RandomElement
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : Bool → FiniteLaw V} {T : ℝ}

abbrev Test (P : Bool → FiniteLaw V) (T : ℝ) := Density P T
abbrev Change (P : Bool → FiniteLaw V) (T : ℝ) := Density P (2*T)

def edgeWeight (P : Bool → FiniteLaw V) (G : SimpleGraph V) (u : PairVector V) : ℝ :=
  ∑ e ∈ (univ.filter fun e : V × V => G.Adj e.1 e.2),
    (P false).prob e.1 * (P true).prob e.2 * (u false e.1 * u true e.2)

def clipped (P : Bool → FiniteLaw V) (G : SimpleGraph V) (u : PairVector V) :=
  min 1 (edgeWeight P G u)

def loss (G : SimpleGraph V) (a : Change P T) (p : Test P T) :=
  clipped P G (fun i v => a.val i v * p.val i v)

def deviation (a : Change P T) (p : Test P T) (i : Bool) :=
  |(P i).mean (fun v => a.val i v * p.val i v) - 1|

def cost (G : SimpleGraph V) (a : Change P T) (p : Test P T) :=
  deviation a p false + deviation a p true + loss G a p

private theorem left_cont (i : Bool) (x : V) :
    Continuous (fun z : Change P T × Test P T => z.1.val i x) :=
  (continuous_apply x).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

private theorem right_cont (i : Bool) (x : V) :
    Continuous (fun z : Change P T × Test P T => z.2.val i x) :=
  (continuous_apply x).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem loss_continuous (G : SimpleGraph V) :
    Continuous (fun z : Change P T × Test P T => loss G z.1 z.2) := by
  unfold loss clipped edgeWeight
  apply Continuous.min continuous_const
  apply continuous_finsetSum
  intro e _
  exact continuous_const.mul (((left_cont _ _).mul (right_cont _ _)).mul
    ((left_cont _ _).mul (right_cont _ _)))

theorem cost_continuous (G : SimpleGraph V) :
    Continuous (fun z : Change P T × Test P T => cost G z.1 z.2) := by
  have h := loss_continuous (P := P) (T := T) G
  have hd (i : Bool) : Continuous (fun z : Change P T × Test P T => deviation z.1 z.2 i) := by
    unfold deviation FiniteLaw.mean
    apply Continuous.abs
    apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    intro v _
    exact continuous_const.mul ((left_cont i v).mul (right_cont i v))
  exact ((hd false).add (hd true)).add h

theorem edgeWeight_nonneg {u : PairVector V} (hn : ∀ i v, 0 ≤ u i v) (G : SimpleGraph V) :
    0 ≤ edgeWeight P G u :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg ((P false).nonneg _) ((P true).nonneg _))
    (mul_nonneg (hn _ _) (hn _ _))

theorem loss_nonneg (G : SimpleGraph V) (a : Change P T) (p : Test P T) : 0 ≤ loss G a p :=
  le_min zero_le_one (edgeWeight_nonneg
    (fun _ _ => mul_nonneg (dens_nonneg a _ _) (dens_nonneg p _ _)) G)

theorem loss_le (G : SimpleGraph V) (a : Change P T) (p : Test P T) : loss G a p ≤ 1 :=
  min_le_left _ _

theorem cost_nonneg (G : SimpleGraph V) (a : Change P T) (p : Test P T) : 0 ≤ cost G a p :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (loss_nonneg _ _ _)

theorem loss_le_cost (G : SimpleGraph V) (a : Change P T) (p : Test P T) :
    loss G a p ≤ cost G a p :=
  le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem deviation_le_cost (G : SimpleGraph V) (a : Change P T) (p : Test P T) (i : Bool) :
    deviation a p i ≤ cost G a p := by
  have h := loss_nonneg G a p
  unfold cost deviation
  cases i <;> linarith [abs_nonneg ((P false).mean (fun v => a.val false v * p.val false v) - 1),
    abs_nonneg ((P true).mean (fun v => a.val true v * p.val true v) - 1)]

/-- A pointwise comparison of the densities costs one factor on each side. -/
theorem clipped_le {u v : PairVector V} {c : ℝ} (hc : 1 ≤ c) (hu : ∀ i x, 0 ≤ u i x)
    (hv : ∀ i x, 0 ≤ v i x) (h : ∀ i x, u i x ≤ c * v i x) (G : SimpleGraph V) :
    clipped P G u ≤ c^2 * clipped P G v := by
  have h₁ : edgeWeight P G u ≤ c^2 * edgeWeight P G v := by
    unfold edgeWeight
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    have hm := mul_le_mul (h false e.1) (h true e.2) (hu _ _)
      (mul_nonneg (by linarith) (hv _ _))
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg ((P false).nonneg e.1)
      ((P true).nonneg e.2))).trans_eq ?_
    ring
  unfold clipped
  rcases le_total 1 (edgeWeight P G v) with h₂ | h₂
  · rw [min_eq_left h₂]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right h₂]
    exact (min_le_right _ _).trans h₁

def bar (p : RandomElement (Test P T)) (i : Bool) (v : V) :=
  p.avg (fun x => x.val i v)

theorem bar_nonneg (p : RandomElement (Test P T)) (i : Bool) (v : V) : 0 ≤ bar p i v :=
  p.le_avg (fun _ => dens_nonneg _ _ _)

theorem bar_mean (p : RandomElement (Test P T)) (i : Bool) : (P i).mean (bar p i) = 1 := by
  unfold bar
  rw [← avg_mean p (P i) (fun x v => x.val i v)]
  simp_rw [dens_mean, avg_const]

/-- The random test from the first application of minimax. -/
def Defeats (G : SimpleGraph V) (p : RandomElement (Test P T)) (ε : ℝ) : Prop :=
  ∀ a : RandomElement (Change P T), Preserves a →
    a.avg (fun z => p.avg (cost G z)) ≤ 2 * ε^4

end
end LocallyRamsey.Power
