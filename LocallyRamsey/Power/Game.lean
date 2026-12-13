module

public import LocallyRamsey.Lower.Minimax

@[expose] public section

/-! # A finite random test for a compact game

The pair argument uses a minimax statement twice. A strategy is a finite
random choice of points, subject to prescribed linear mean constraints.
Only the space of pure choices and the space of tests need be compact.
-/

namespace LocallyRamsey.Power
open Finset
open scoped Classical
noncomputable section

/-- A random element with an explicit finite sample space. -/
structure RandomElement (X : Type) where
  Ω : Type
  [finite : Fintype Ω]
  law : FiniteLaw Ω
  value : Ω → X

attribute [instance] RandomElement.finite

namespace RandomElement

variable {X Y : Type} {I : Type*}

def avg (p : RandomElement X) (f : X → ℝ) := p.law.mean fun i => f (p.value i)

theorem avg_mono (p : RandomElement X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g := p.law.mean_mono fun i => h (p.value i)

@[simp] theorem avg_const (p : RandomElement X) (c : ℝ) : p.avg (fun _ => c) = c :=
  p.law.mean_const _

theorem avg_add (p : RandomElement X) (f g : X → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := p.law.mean_add _ _

theorem avg_mul (p : RandomElement X) (c : ℝ) (f : X → ℝ) :
    p.avg (fun x => c * f x) = c * p.avg f := p.law.mean_mul_const _ _

theorem avg_comm (p : RandomElement X) (q : RandomElement Y) (f : X → Y → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def pureChoice (x : X) : RandomElement X where
  Ω := Unit
  law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  value := fun _ => x

@[simp] theorem avg_pure (x : X) (f : X → ℝ) : (pureChoice x).avg f = f x := by
  change (∑ _i : Unit, (1 : ℝ) * f x) = _
  simp

def mix (p q : RandomElement X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : RandomElement X where
  Ω := p.Ω ⊕ q.Ω
  value := Sum.elim p.value q.value
  law := {
    prob := Sum.elim (fun i => a * p.law.prob i) (fun j => b * q.law.prob j)
    nonneg := by
      rintro (i|j)
      · exact mul_nonneg ha (p.law.nonneg i)
      · exact mul_nonneg hb (q.law.nonneg j)
    total := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, p.law.total, q.law.total, mul_one, hab]
  }

@[simp] theorem avg_mix (p q : RandomElement X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : X → ℝ) :
    (mix p q ha hb hab).avg f = a * p.avg f + b * q.avg f := by
  change (∑ ω : p.Ω ⊕ q.Ω, Sum.elim (fun i => a * p.law.prob i) (fun j => b * q.law.prob j) ω *
    f (Sum.elim p.value q.value ω)) = _
  rw [Fintype.sum_sum_type]
  simp only [avg, FiniteLaw.mean, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_assoc]

/-- Each coordinate of the change has mean one. -/
def Balanced (v : I → X → ℝ) (p : RandomElement X) := ∀ i, p.avg (v i) = 1

theorem Balanced.mix {v : I → X → ℝ} {p q : RandomElement X}
    (hp : Balanced v p) (hq : Balanced v q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Balanced v (p.mix q ha hb hab) := by
  intro i
  rw [avg_mix, hp i, hq i, mul_one, mul_one, hab]

end RandomElement

open RandomElement
variable {X Y : Type} {I : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y]

/-- One finite set of tests approximates the payoffs uniformly in
the strategy, regardless of the number of outcomes in its support. -/
private theorem finite_tests (u : X → Y → ℝ)
    (hu : Continuous (fun z : X × Y => u z.1 z.2)) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set Y, S.Finite ∧ ∀ y, ∃ i : S, ∀ p : RandomElement X,
      p.avg (fun x => u x i) ≤ p.avg (fun x => u x y) + η := by
  have he := CompactSpace.uniformContinuous_of_continuous hu
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp he η hη
  obtain ⟨S, _, hfin, hcover⟩ := (isCompact_univ (X := Y)).finite_cover_balls hδ
  refine ⟨S, hfin, fun y => ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ y))
  obtain ⟨hS, hdist⟩ := Set.mem_iUnion.mp hz
  refine ⟨⟨z, hS⟩, fun p => ?_⟩
  have hb (x : X) : u x z ≤ u x y + η := by
    have hd : dist (x,z) (x,y) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hδ, by rw [dist_comm]; exact hdist⟩
    have hh : dist (u x z) (u x y) < η := h hd
    rw [Real.dist_eq, abs_lt] at hh
    linarith
  simpa only [avg_add, avg_const] using p.avg_mono (g := fun x => u x y + η) hb

/-- Either one balanced change has payoff at least `a` against every
test, or one finite random test keeps every balanced change below `b`. -/
theorem compact_game (v : I → X → ℝ) (u : X → Y → ℝ)
    (hu : Continuous (fun z : X × Y => u z.1 z.2)) (hne : ∃ p, Balanced v p)
    {a b : ℝ} (hab : a < b) :
    (∃ p, Balanced v p ∧ ∀ y, a ≤ p.avg (fun x => u x y)) ∨
    ∃ t : RandomElement Y, ∀ p, Balanced v p → p.avg (fun x => t.avg (u x)) ≤ b := by
  apply or_iff_not_imp_left.mpr
  intro hfail
  push Not at hfail
  let η := (b-a)/3
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨S, hfin, htest⟩ := finite_tests u hu hη
  let _ := hfin.fintype
  let score := fun (p : RandomElement X) (i : S) => -p.avg (fun x => u x i)
  let D : Set (S → ℝ) := {z | ∃ p, Balanced v p ∧ z = score p}
  have hn : D.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨score p, p, hp, rfl⟩
  have hconv : Convex ℝ D := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ c d hc hd hcd
    refine ⟨p.mix q hc hd hcd, hp.mix hq hc hd hcd, ?_⟩
    funext i
    simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, avg_mix]
    ring
  have hcomp : IsCompact (closure D) := by
    obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
    apply (isCompact_Icc (a := fun _ : S => -M) (b := fun _ : S => M)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨p, _, rfl⟩
    have h (x : X) (i : S) : -M ≤ u x i ∧ u x i ≤ M := by
      have h' : ‖u x i‖ ≤ M := hm (x,i) (Set.mem_univ _)
      rwa [Real.norm_eq_abs, abs_le] at h'
    constructor
    · intro i
      have he := p.avg_mono (f := fun x => u x i) (g := fun _ => M) (fun x => (h x i).2)
      rw [avg_const] at he
      exact neg_le_neg he
    · intro i
      have he := p.avg_mono (f := fun _ => -M) (g := fun x => u x i) (fun x => (h x i).1)
      rw [avg_const] at he
      exact neg_le.mp he
  have hcoords : ∀ z ∈ closure D, ∃ i, -b < z i := by
    intro z hz
    obtain ⟨_, ⟨p, hp, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz η hη
    obtain ⟨y, hy⟩ := hfail p hp
    obtain ⟨i, hi⟩ := htest y
    refine ⟨i, ?_⟩
    have hh := lt_of_le_of_lt (dist_le_pi_dist z (score p) i) hdist
    rw [Real.dist_eq, abs_lt] at hh
    unfold score at hh
    unfold η at *
    linarith [hi p]
  obtain ⟨μ, hμ⟩ := exists_mixed_response hcomp hn.closure hconv.closure (-b) hcoords
  let t : RandomElement Y := ⟨S, μ, Subtype.val⟩
  refine ⟨t, fun p hp => ?_⟩
  rw [avg_comm p t u]
  have hx := hμ (score p) (subset_closure (show score p ∈ D from ⟨p, hp, rfl⟩))
  simp only [score, FiniteLaw.mean, mul_neg, sum_neg_distrib] at hx
  exact (neg_lt_neg_iff.mp hx).le

end
end LocallyRamsey.Power
