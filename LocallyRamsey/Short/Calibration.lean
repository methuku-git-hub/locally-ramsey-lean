module

public import LocallyRamsey.Short.Signals

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

/-- A scalar relative entropy estimate, with a free parameter for summation. -/
theorem entropy_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ε : ℝ) :
    ε * |x-y| ≤ x * log x - x * log y + (y-x) + ε^2 * (x+y) := by
  have sx := sqrt_pos.mpr hx
  have sy := sqrt_pos.mpr hy
  have hl := log_le_sub_one_of_pos (div_pos sy sx)
  rw [log_div sy.ne' sx.ne', log_sqrt hy.le, log_sqrt hx.le] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx.le
  have he : √y / √x * x = √y * √x := by
    rw [div_mul_eq_mul_div, div_eq_iff sx.ne', mul_assoc, mul_self_sqrt hx.le]
  have hq : (√x-√y)^2 ≤ x * log x - x * log y + (y-x) := by
    rw [mul_sub x (√y / √x), mul_comm x (√y / √x), he] at hm
    linarith only [hm, sq_sqrt hx.le, sq_sqrt hy.le]
  have hb (z : ℝ) : z * (x-y) ≤ (√x-√y)^2 + z^2 * (x+y) := by
    have h := sq_nonneg ((√x-√y) - z/2*(√x+√y))
    have t := sq_nonneg (z*(√x-√y))
    have ht := mul_nonneg (sq_nonneg z) (add_nonneg hx.le hy.le)
    have u := sq_sqrt hx.le
    have v := sq_sqrt hy.le
    linarith only [h,t,ht,congrArg (fun b => z*b) u,congrArg (fun b => z*b) v,
      congrArg (fun b => z^2*b) u,congrArg (fun b => z^2*b) v]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hb ε,hq]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hb (-ε),hq]

namespace Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {T : ℝ} (s : Signal V Z T)

def prediction (P : FiniteLaw V) (z : Z) := P.mean (s.w z)

theorem pred_bounds (P : FiniteLaw V) (z : Z) :
    T⁻¹ ≤ s.prediction P z ∧ s.prediction P z ≤ T := mean_mass P (s.bounds z)

theorem pred_pos (P : FiniteLaw V) (z : Z) : 0 < s.prediction P z :=
  (inv_pos.mpr (zero_lt_one.trans_le s.scale)).trans_le (s.pred_bounds P z).1

theorem pred_mean (P : FiniteLaw V) : s.law.mean (s.prediction P) = 1 := by
  unfold prediction
  rw [mean_comm s.law P s.w]
  simp_rw [s.balanced, FiniteLaw.mean_const]

def energy (P : FiniteLaw V) := s.law.mean fun z => s.prediction P z * log (s.prediction P z)

theorem energy_range (P : FiniteLaw V) : 0 ≤ s.energy P ∧ s.energy P ≤ log T := by
  have h1 (z : Z) : s.prediction P z - 1 ≤ s.prediction P z * log (s.prediction P z) := by
    have h := s.pred_pos P z
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) h.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at hh
  have h2 (z : Z) : s.prediction P z * log (s.prediction P z) ≤ log T * s.prediction P z := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (log_le_log (s.pred_pos P z) (s.pred_bounds P z).2)
      (s.pred_pos P z).le
  have u := s.law.mean_mono h1
  have v := s.law.mean_mono h2
  rw [FiniteLaw.mean_mul_const, s.pred_mean, mul_one] at v
  have hsub : s.law.mean (fun z => s.prediction P z - 1) = 0 := by
    simp only [FiniteLaw.mean, mul_sub, mul_one, sum_sub_distrib, FiniteLaw.total]
    exact sub_eq_zero.mpr (s.pred_mean P)
  rw [hsub] at u
  exact ⟨u,v⟩

/-- Find a starting law at which no bounded change can increase the
entropy potential appreciably. This replaces the choice of a random history. -/
theorem stabilize (P : FiniteLaw V) (J : ℕ) {A ε : ℝ} (ha : 1 ≤ A)
    (hj : log T ≤ J * ε^2) :
    ∃ R, Dominated R P (A^J) ∧
      ∀ Q, Dominated Q R A → s.energy Q ≤ s.energy R + ε^2 := by
  by_contra! hf
  have aux (j : ℕ) (hle : j ≤ J) :
      ∃ R, Dominated R P (A^j) ∧ (j:ℝ) * ε^2 ≤ s.energy R := by
    induction j with
    | zero =>
      refine ⟨P,fun x => by simp, ?_⟩
      simpa using (s.energy_range P).1
    | succ j ih =>
      obtain ⟨R,hR,hr⟩ := ih (by omega)
      obtain ⟨Q,hQ,hq⟩ := hf R (hR.mono (pow_le_pow_right₀ ha (by omega)))
      rw [pow_succ']
      exact ⟨Q,hQ.trans hR (by linarith),by push_cast; linarith⟩
  obtain ⟨R,hR,hr⟩ := aux J le_rfl
  obtain ⟨Q,_,hq⟩ := hf R hR
  linarith [sq_nonneg ε,(s.energy_range Q).2]

def shiftedLaw (P : FiniteLaw V) : FiniteLaw Z where
  prob := fun z => s.law.prob z * s.prediction P z
  nonneg := fun z => mul_nonneg (s.law.nonneg z) (s.pred_pos P z).le
  total := s.pred_mean P

def shifted (P : FiniteLaw V) : Signal V Z (T^2) where
  law := s.shiftedLaw P
  w := fun z x => s.w z x / s.prediction P z
  scale := one_le_pow₀ s.scale
  bounds := by
    intro z x
    have ht := zero_lt_one.trans_le s.scale
    have hp := s.pred_pos P z
    have hw := s.bounds z x
    have hq := s.pred_bounds P z
    constructor
    · rw [sq, mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_of_nonneg_right hw.1 ht.le).trans
      exact div_le_div_of_nonneg_left (s.positive z x).le hp hq.2
    · rw [div_le_iff₀ hp]
      have hh := mul_le_mul_of_nonneg_left hq.1 ht.le
      rw [mul_inv_cancel₀ ht.ne'] at hh
      linarith only [hw.2,mul_le_mul_of_nonneg_left hh ht.le]
  balanced := by
    intro x
    apply Eq.trans _ (s.balanced x)
    unfold FiniteLaw.mean
    apply sum_congr rfl
    intro z _
    change s.law.prob z * s.prediction P z * (s.w z x / s.prediction P z) = _
    rw [mul_assoc, mul_div_cancel₀ _ (s.pred_pos P z).ne']

theorem shifted_score (P U : FiniteLaw V) (G : SimpleGraph V) :
    (s.shifted P).law.mean (fun z => √(edge G U ((s.shifted P).w z))) =
      s.law.mean (fun z => √(edge G U (s.w z))) := by
  unfold FiniteLaw.mean
  apply sum_congr rfl
  intro z _
  change s.law.prob z * s.prediction P z * _ = _
  rw [mul_assoc]
  congr 1
  symm
  apply edge_scale G (s.pred_pos P z).le
  intro x
  change _ = _ * (U.prob x * (s.w z x / s.prediction P z))
  rw [mul_left_comm, mul_div_cancel₀ _ (s.pred_pos P z).ne']

end Signal
end
end LocallyRamsey.Short
