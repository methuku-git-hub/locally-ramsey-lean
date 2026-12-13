module

public import LocallyRamsey.Power.Game

@[expose] public section

/-! # Completing a partial random change of measure

The two sides of a pair are indexed by `Bool`. The probability measures
on the two sides may be different. A random change must preserve both
measures in expectation, at each individual vertex.
-/

namespace LocallyRamsey.Power
open Finset RandomElement
open scoped Classical
noncomputable section

namespace RandomElement

variable {X Y V : Type} [Fintype V]

theorem avg_sub (p : RandomElement X) (f g : X → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, FiniteLaw.mean, mul_sub, sum_sub_distrib]

theorem avg_neg (p : RandomElement X) (f : X → ℝ) :
    p.avg (fun x => - f x) = -p.avg f := by
  simp only [avg, FiniteLaw.mean, mul_neg, sum_neg_distrib]

theorem avg_mean (p : RandomElement X) (P : FiniteLaw V) (f : X → V → ℝ) :
    p.avg (fun x => P.mean (f x)) = P.mean (fun v => p.avg (fun x => f x v)) := by
  simp only [avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_le (p : RandomElement X) {f : X → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) :
    p.avg f ≤ r := (p.avg_mono h).trans_eq (p.avg_const r)

theorem le_avg (p : RandomElement X) {f : X → ℝ} {r : ℝ} (h : ∀ x, r ≤ f x) :
    r ≤ p.avg f := (p.avg_const r).symm.trans_le (p.avg_mono h)

/-- Complete the weights by giving the remaining mass to one outcome. -/
def extend (p : RandomElement X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : p.avg w ≤ 1) (f : X → Y) (z : Y) : RandomElement Y where
  Ω := Option p.Ω
  value := fun i => Option.elim i z (fun j => f (p.value j))
  law := {
    prob := fun i => Option.elim i (1-p.avg w) (fun j => p.law.prob j * w (p.value j))
    nonneg := by
      rintro (_|i)
      · exact sub_nonneg.mpr hm
      · exact mul_nonneg (p.law.nonneg i) (hw _)
    total := by
      rw [Fintype.sum_option]
      change (1 - p.avg w) + p.avg w = 1
      ring
  }

theorem avg_extend (p : RandomElement X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : p.avg w ≤ 1) (f : X → Y) (z : Y) (g : Y → ℝ) :
    (p.extend w hw hm f z).avg g =
      (1-p.avg w) * g z + p.avg (fun x => w x * g (f x)) := by
  change (∑ i : Option p.Ω, Option.elim i (1 - p.avg w) (fun j => p.law.prob j * w (p.value j)) *
    g (Option.elim i z (fun j => f (p.value j)))) = _
  rw [Fintype.sum_option]
  simp [avg, FiniteLaw.mean, mul_assoc]

def image (p : RandomElement X) (f : X → Y) : RandomElement Y where
  Ω := p.Ω
  law := p.law
  value := f ∘ p.value

@[simp] theorem avg_image (p : RandomElement X) (f : X → Y) (g : Y → ℝ) :
    (p.image f).avg g = p.avg (fun x => g (f x)) := rfl

end RandomElement

variable {V X : Type} [Fintype V]

abbrev PairVector (V : Type) := Bool → V → ℝ

def densities (P : Bool → FiniteLaw V) (R : ℝ) : Set (PairVector V) :=
  Set.Icc 0 (fun _ _ => R) ∩ {f | ∀ i, (P i).mean (f i) = 1}

abbrev Density (P : Bool → FiniteLaw V) (R : ℝ) := ↥(densities P R)

instance densityCompact (P : Bool → FiniteLaw V) (R : ℝ) : CompactSpace (Density P R) := by
  apply isCompact_iff_compactSpace.mp
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  unfold FiniteLaw.mean
  fun_prop

variable {P : Bool → FiniteLaw V} {R : ℝ}

theorem dens_nonneg (f : Density P R) (i : Bool) (v : V) : 0 ≤ f.val i v :=
  f.property.1.1 i v

theorem dens_le (f : Density P R) (i : Bool) (v : V) : f.val i v ≤ R :=
  f.property.1.2 i v

theorem dens_mean (f : Density P R) (i : Bool) : (P i).mean (f.val i) = 1 :=
  f.property.2 i

def unitDensity (P : Bool → FiniteLaw V) (hR : 1 ≤ R) : Density P R :=
  ⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun _ _ => hR⟩, fun i => (P i).mean_const _⟩

def coordinate (p : Bool × V) (f : Density P R) := f.val p.1 p.2

abbrev Preserves (a : RandomElement (Density P R)) := Balanced coordinate a

theorem exists_preserving (P : Bool → FiniteLaw V) (hR : 1 ≤ R) :
    ∃ a : RandomElement (Density P R), Preserves a := by
  exact ⟨pureChoice (unitDensity P hR), fun i => (avg_pure _ _).trans rfl⟩

/-- If the assigned weights leave mass `γ`, the residual density is
the pointwise deficit divided by `γ`. This is bounded by `1/γ`. -/
theorem complete_change (p : RandomElement X) (w : X → ℝ) (f : X → Density P R)
    (hw : ∀ x, 0 ≤ w x) (hγ : 0 < 1 - p.avg w) (hR : 1 ≤ R * (1 - p.avg w))
    (hcap : ∀ i v, p.avg (fun x => w x * (f x).val i v) ≤ 1) :
    ∃ a : RandomElement (Density P R), Preserves a ∧
      ∀ g : Density P R → ℝ, (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
        p.avg (fun x => w x * g (f x)) ≤ a.avg g ∧
        a.avg g ≤ 1 - p.avg w + p.avg (fun x => w x * g (f x)) := by
  let u := fun i v => p.avg (fun x => w x * (f x).val i v)
  let γ := 1 - p.avg w
  have hu (i : Bool) : (P i).mean (u i) = p.avg w := by
    unfold u
    rw [← avg_mean p (P i) (fun x v => w x * (f x).val i v)]
    simp_rw [FiniteLaw.mean_mul_const, dens_mean, mul_one]
  let z : PairVector V := fun i v => (1 - u i v) / γ
  have hz : z ∈ densities P R := by
    refine ⟨⟨fun i v => div_nonneg (sub_nonneg.mpr (hcap i v)) hγ.le, ?_⟩, ?_⟩
    · intro i v
      have hn : 0 ≤ u i v := p.le_avg (fun x => mul_nonneg (hw x) (dens_nonneg _ _ _))
      exact (div_le_iff₀ hγ).mpr ((sub_le_self _ hn).trans hR)
    · intro i
      have he : z i = fun v => γ⁻¹ * (1 + -1 * u i v) := by
        funext v; unfold z; ring
      rw [he, FiniteLaw.mean_mul_const, FiniteLaw.mean_add, FiniteLaw.mean_const,
        FiniteLaw.mean_mul_const, hu, neg_one_mul, ← sub_eq_add_neg]
      exact inv_mul_cancel₀ hγ.ne'
  let g : Density P R := ⟨z, hz⟩
  refine ⟨p.extend w hw (by linarith) f g, ?_, ?_⟩
  · intro i
    rw [avg_extend]
    change γ * ((1-u i.1 i.2) / γ) + u i.1 i.2 = 1
    rw [mul_div_cancel₀ _ hγ.ne']
    ring
  · intro G h₀ h₁
    rw [avg_extend]
    exact ⟨le_add_of_nonneg_left (mul_nonneg hγ.le (h₀ g)),
      add_le_add_left (mul_le_of_le_one_right hγ.le (h₁ g)) _⟩

end
end LocallyRamsey.Power
