module

public import LocallyRamsey.Short.Hard

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z : Type} [Fintype V] [Fintype Z] {G : SimpleGraph V}
  {P Q : FiniteLaw V} {T B L : ℝ}

theorem mean_comm {Y : Type} [Fintype Y] (P : FiniteLaw V) (q : FiniteLaw Y) (f : V → Y → ℝ) :
    P.mean (fun x => q.mean (f x)) = q.mean (fun y => P.mean fun x => f x y) := by
  simp only [FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_mass (P : FiniteLaw V) {f : V → ℝ} {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) :
    a ≤ P.mean f ∧ P.mean f ≤ b :=
  ⟨(P.mean_const a).symm.trans_le (P.mean_mono fun x => (h x).1),
   (P.mean_mono fun x => (h x).2).trans_eq (P.mean_const b)⟩

def reweight (P : FiniteLaw V) (f : V → ℝ) (h : ∀ x, 0 < f x)
    (hm : 0 < P.mean f) : FiniteLaw V where
  prob := fun x => P.prob x * f x / P.mean f
  nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) (h x).le) hm.le
  total := by rw [← sum_div]; exact div_self hm.ne'

theorem reweight_mean (P : FiniteLaw V) (f : V → ℝ) (h : ∀ x, 0 < f x)
    (hm : 0 < P.mean f) (g : V → ℝ) :
    P.mean f * (reweight P f h hm).mean g = P.mean (fun x => f x * g x) := by
  unfold FiniteLaw.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change P.mean f * (P.prob x * f x / P.mean f * g x) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_assoc]

theorem edge_scale {f g : V → ℝ} (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, P.prob x * f x = c * (Q.prob x * g x)) :
    √(edge G P f) = c * √(edge G Q g) := by
  have e (y : V) : P.mean (restrict G f y) = c * Q.mean (restrict G g y) := by
    unfold FiniteLaw.mean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold restrict
    split
    · exact h x
    · simp
  rw [← sqrt_sq hc, ← sqrt_mul (sq_nonneg c)]
  congr 1
  unfold edge
  rw [← Q.mean_mul_const]
  unfold FiniteLaw.mean
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc, h y]
  have hh := e y
  unfold FiniteLaw.mean at hh
  rw [hh]
  ring

/-- Given a vertex x, the probability of z is the reference mass times w z x. -/
structure Signal (V Z : Type) [Fintype Z] (T : ℝ) where
  law : FiniteLaw Z
  w : Z → V → ℝ
  scale : 1 ≤ T
  bounds : ∀ z x, T⁻¹ ≤ w z x ∧ w z x ≤ T
  balanced : ∀ x, law.mean (fun z => w z x) = 1

def Signal.dense (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V) (L d : ℝ) :=
  ∀ U : FiniteLaw V, Dominated U R L → d ≤ s.law.mean (fun z => √(edge G U (s.w z)))

omit [Fintype V] in
theorem Signal.positive (s : Signal V Z T) (z : Z) (x : V) : 0 < s.w z x :=
  lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one s.scale)) (s.bounds z x).1

def signalOf (p : RandomElement (Test P T)) (ht : 1 ≤ T) : Signal V p.Ω T where
  law := p.law
  w := fun i x => (p.value i).val x / bar p x
  scale := ht
  bounds := by
    intro i x
    have h := bar_bounds p x
    have hp : 0 < bar p x := by linarith
    have ht' : 0 < T := by linarith
    constructor
    · rw [← one_div]
      apply (one_div_le_one_div_of_le hp h.2).trans
      exact div_le_div_of_nonneg_right ((p.value i).property.1.1 x) hp.le
    · exact (div_le_self (zero_le_one.trans ((p.value i).property.1.1 x)) h.1).trans
        ((p.value i).property.1.2 x)
  balanced := by
    intro x
    simp only [FiniteLaw.mean, ← mul_div_assoc, ← sum_div]
    exact div_self (ne_of_gt (zero_lt_one.trans_le (bar_bounds p x).1))

theorem signal_dense {R : FiniteLaw V} {d : ℝ}
    (p : RandomElement (Test P T)) (ht : 1 ≤ T)
    (hf : ∀ Q, Dominated Q R (T*L) → d * Q.mean (bar p) ≤ cost G p Q) :
    (signalOf p ht).dense G R L d := by
  intro U hu
  have ht' : 0 < T := by linarith
  let f := fun x => (bar p x)⁻¹
  have hb (x : V) : 0 < bar p x := zero_lt_one.trans_le (bar_bounds p x).1
  have h (x : V) : T⁻¹ ≤ f x ∧ f x ≤ 1 :=
    ⟨inv_anti₀ (hb x) (bar_bounds p x).2,
      inv_le_one_of_one_le₀ (bar_bounds p x).1⟩
  have hm := (mean_mass U h).1
  have hp := (inv_pos.mpr ht').trans_le hm
  let Q := reweight U f (fun x => inv_pos.mpr (hb x)) hp
  have hq : Dominated Q U T := by
    intro x
    change U.prob x * f x / U.mean f ≤ _
    rw [div_le_iff₀ hp]
    have h1 := mul_le_mul_of_nonneg_left hm ht'.le
    rw [mul_inv_cancel₀ ht'.ne'] at h1
    linarith only [mul_le_mul_of_nonneg_left (h x).2 (U.nonneg x),
      mul_le_mul_of_nonneg_left h1 (U.nonneg x)]
  have hi := mul_le_mul_of_nonneg_left (hf Q (hq.trans hu ht'.le)) hp.le
  have he : U.mean f * Q.mean (bar p) = 1 := by
    unfold Q
    rw [reweight_mean]
    simp only [f, inv_mul_cancel₀ (hb _).ne', FiniteLaw.mean_const]
  rw [mul_left_comm, he, mul_one] at hi
  apply hi.trans_eq
  unfold cost RandomElement.avg
  rw [← FiniteLaw.mean_mul_const]
  apply congrArg p.law.mean
  funext z
  symm
  apply edge_scale G hp.le
  intro x
  change U.prob x * ((p.value z).val x / bar p x) =
    U.mean f * (U.prob x * f x / U.mean f * (p.value z).val x)
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  unfold f
  ring

end
end LocallyRamsey.Short
