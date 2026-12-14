module

public import LocallyRamsey.Short.Peel

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : FiniteLaw V} {B η t : ℝ}

/-- The compact spaces of allowed measures and of tests. Adding one to
a test makes the pointwise normalization strictly positive everywhere. -/
def actions (P : FiniteLaw V) (B : ℝ) : Set (V → ℝ) :=
  Set.Icc 0 (fun x => B * P.prob x) ∩ {u | ∑ x, u x = 1}

def tests (P : FiniteLaw V) (T : ℝ) : Set (V → ℝ) :=
  Set.Icc 1 (fun _ => T) ∩ {f | P.mean f ≤ 2}

abbrev Action (P : FiniteLaw V) (B : ℝ) := ↥(actions P B)
abbrev Test (P : FiniteLaw V) (T : ℝ) := ↥(tests P T)

instance (P : FiniteLaw V) (B : ℝ) : CompactSpace (Action P B) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

instance (P : FiniteLaw V) (T : ℝ) : CompactSpace (Test P T) := by
  apply isCompact_iff_compactSpace.mp
  apply isCompact_Icc.inter_right
  apply isClosed_le _ continuous_const
  unfold FiniteLaw.mean
  fun_prop

def actionLaw (a : Action P B) : FiniteLaw V := ⟨a.val, a.property.1.1, a.property.2⟩

def actionAt (a : Action P B) : ChangeAt P B := ⟨actionLaw a, a.property.1.2⟩

def feature (P : FiniteLaw V) (B : ℝ) (x : V) (a : Action P B) :=
  a.val x + (1 - P.prob x)

theorem balanced_iff (p : RandomElement (Action P B)) :
    Balanced (feature P B) p ↔ ∀ x, p.avg (fun a => a.val x) = P.prob x := by
  unfold RandomElement.Balanced feature
  simp_rw [avg_add, avg_const]
  exact forall_congr' fun _ => by constructor <;> intro h <;> linarith

def reward (G : SimpleGraph V) {T : ℝ} (a : Action P B) (f : Test P T) :=
  -√(edge G (actionLaw a) f.val)

theorem continuous_reward (G : SimpleGraph V) (P : FiniteLaw V) (B T : ℝ) :
    Continuous (fun z : Action P B × Test P T => reward G z.1 z.2) := by
  unfold reward edge FiniteLaw.mean restrict
  simp only [actionLaw]
  apply Continuous.neg
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro y _
  have h1 (x : V) : Continuous (fun z : Action P B × Test P T => z.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have h2 (x : V) : Continuous (fun z : Action P B × Test P T => z.2.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
  apply Continuous.mul (h1 y)
  apply Continuous.mul (h2 y)
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul (h1 x)
  split
  · exact h2 x
  · exact continuous_const

theorem edge_upper (G : SimpleGraph V) (Q : FiniteLaw V) {f : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) : √(edge G Q f) ≤ Q.mean f := by
  apply (sqrt_le_iff).mpr
  refine ⟨Q.mean_nonneg hf, ?_⟩
  unfold edge
  rw [sq]
  have eq : Q.mean f * Q.mean f = Q.mean (fun y => f y * Q.mean f) := by
    simp only [FiniteLaw.mean, sum_mul, mul_assoc]
  rw [eq]
  apply Q.mean_mono
  intro y
  apply mul_le_mul_of_nonneg_left _ (hf y)
  apply Q.mean_mono
  intro x
  unfold restrict
  split <;> simp [hf x]

theorem edge_compare (G : SimpleGraph V) (Q : FiniteLaw V) {f g : V → ℝ} {c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hc : 0 ≤ c)
    (h : ∀ x, f x ≤ c * g x) :
    √(edge G Q f) ≤ c * √(edge G Q g) := by
  rw [← sqrt_sq hc, ← sqrt_mul (sq_nonneg c)]
  apply sqrt_le_sqrt
  unfold edge
  rw [← Q.mean_mul_const]
  apply Q.mean_mono
  intro y
  rw [sq, mul_mul_mul_comm, ← Q.mean_mul_const c]
  apply mul_le_mul (h y) _ _ (mul_nonneg hc (hg y))
  · apply Q.mean_mono
    intro x
    unfold restrict
    split
    · exact h x
    · simp
  · apply Q.mean_nonneg
    intro x
    unfold restrict
    split <;> simp [hf x]

theorem rule_of_game (hη : η ≤ 1) (p : RandomElement (Action P B))
    (hp : Balanced (feature P B) p)
    (hs : ∀ g : Test P (1 + exp t), -η ≤ p.avg fun a => reward G a g) :
    Nonempty (Rule G P B η t) := by
  refine ⟨p.image actionAt, (balanced_iff p).mp hp, ?_⟩
  intro f hf
  let c := P.mean f + exp (-t)
  have h0 := P.mean_nonneg (X := f) fun x => (hf x).1
  have hc : 0 < c := add_pos_of_nonneg_of_pos h0 (exp_pos _)
  let g : Test P (1 + exp t) := ⟨fun x => 1 + c⁻¹ * f x, by
    refine ⟨⟨fun x => le_add_of_nonneg_right (mul_nonneg (by positivity) (hf x).1), ?_⟩, ?_⟩
    · intro x
      apply add_le_add_right
      apply (mul_le_of_le_one_right (inv_nonneg.mpr hc.le) (hf x).2).trans
      have hh := one_div_le_one_div_of_le (exp_pos (-t)) (le_add_of_nonneg_left h0)
      simpa only [c, one_div, exp_neg, inv_inv] using hh
    · change P.mean (fun x => 1 + c⁻¹ * f x) ≤ 2
      rw [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mean_mul_const]
      have ht : c⁻¹ * P.mean f ≤ 1 := (inv_mul_le_iff₀ hc).mpr
        (by rw [mul_one]; exact le_add_of_nonneg_right (exp_pos _).le)
      linarith⟩
  have hsg := hs g
  unfold reward at hsg
  rw [avg_neg, neg_le_neg_iff] at hsg
  rw [avg_image]
  apply (p.avg_mono (g := fun a => c * √(edge G (actionLaw a) g.val)) (fun a =>
    edge_compare G (actionLaw a) (fun x => (hf x).1)
      (fun x => zero_le_one.trans (g.property.1.1 x)) hc.le (fun x => by
        change f x ≤ c * (1 + c⁻¹ * f x)
        rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        exact le_add_of_nonneg_left hc.le))).trans
  rw [avg_mul]
  apply (mul_le_mul_of_nonneg_left hsg hc.le).trans
  unfold c
  linarith only [mul_le_of_le_one_left (exp_pos (-t)).le hη]

end
end LocallyRamsey.Short
