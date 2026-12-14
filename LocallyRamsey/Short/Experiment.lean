module

public import LocallyRamsey.Short.Partition
public import LocallyRamsey.Short.Patch
public import LocallyRamsey.Short.Product

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J}

def mass (R : FiniteLaw V) (A : Finset I) (f : I → V → ℝ) :=
  ∏ i ∈ A, √(R.mean (f i))

def positiveLaw (R : FiniteLaw V) (u : V → ℝ) : FiniteLaw V :=
  if h : (∀ x, 0 ≤ u x) ∧ 0 < R.mean u then {
    prob := fun x => R.prob x * u x / R.mean u
    nonneg := fun x => div_nonneg (mul_nonneg (R.nonneg x) (h.1 x)) h.2.le
    total := by rw [← sum_div]; exact div_self h.2.ne'
  } else R

theorem law_mean {R : FiniteLaw V} {u : V → ℝ} (hu : ∀ x, 0 ≤ u x) (hm : 0 < R.mean u)
    (g : V → ℝ) : R.mean u * (positiveLaw R u).mean g = R.mean (fun x => u x * g x) := by
  rw [positiveLaw,dite_eq_left ⟨hu,hm⟩]
  unfold FiniteLaw.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change R.mean u * (R.prob x * u x / R.mean u * g x) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem mass_nonneg (R : FiniteLaw V) (A : Finset I) (f : I → V → ℝ) :
    0 ≤ mass R A f := prod_nonneg fun _ _ => sqrt_nonneg _

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

def fill (S : I → Finset J) (f : I → V → ℝ) (z : J → Z) (i : I) (x : V) :=
  f i x * s.weights (S i) z x

def experiment (A : Finset I) (S : I → Finset J) (f : I → V → ℝ) :=
  (iid J s.law).mean fun z => integral G R A (s.fill S f z)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] in
theorem fill_nonneg (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (S : I → Finset J)
    (z : J → Z) : ∀ j ∈ A, ∀ x, 0 ≤ s.fill S f z j x :=
  fun j hj x => mul_nonneg (hf j hj x) (prod_nonneg fun _ _ => (s.positive _ x).le)

def core (A : Finset I) (S : I → Finset J) (i : I) (b : I → J) :=
  Set.InjOn b (A.erase i) ∧ S i = (A.erase i).image b ∧
    ∀ j ∈ A.erase i, S j ∩ S i = {b j}

omit [Fintype I] [Fintype J] [Fintype V] in
theorem pivot_fill {b : I → J} (hc : core A S i b) (z : J → Z) (t : I → Z) (x : V) :
    s.fill S f (patch (A.erase i) b z t) i x =
      f i x * ∏ j ∈ A.erase i, s.w (t j) x := by
  unfold fill weights
  rw [hc.2.1, prod_image hc.1]
  congr 1
  exact prod_congr rfl fun j hj => by rw [patch_on hc.1 z t hj]

omit [Fintype I] [Fintype J] [Fintype V] in
theorem rest_fill {b : I → J} (hc : core A S i b) (z : J → Z) (t : I → Z)
    {j : I} (hj : j ∈ A.erase i) (x : V) :
    s.fill S f (patch (A.erase i) b z t) j x =
      f j x * s.w (t j) x * s.weights (S j \ S i) z x := by
  unfold fill weights
  rw [← prod_inter_mul_prod_sdiff (S j) (S i), hc.2.2 j hj, prod_singleton,
    patch_on hc.1 z t hj, mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by
    rw [patch_off _ _ (by rw [← hc.2.1]; exact (mem_sdiff.mp hk).2)]

def nextWeight (G : SimpleGraph V) (f : I → V → ℝ) (t : I → Z) (x : V) (j : I) (y : V) :=
  if G.Adj y x then 0 else f j y * s.w (t j) y

def rowWeight (f : I → V → ℝ) (A : Finset I) (i : I) (t : I → Z) (x : V) :=
  f i x * ∏ j ∈ A.erase i, s.w (t j) x

theorem experiment_split (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x)
    {b : I → J} (hc : core A S i b) (B : V → Prop) :
    s.experiment G R A S f ≤
    s.experiment G R A S (Function.update f i (cut (fun x => ¬ B x) (f i))) +
    (iid I s.law).mean (fun t => R.mean (fun x => if B x then
      weight R (s.rowWeight f A i t) x *
      s.experiment G R (A.erase i) (fun j => S j \ S i) (s.nextWeight G f t x) else 0)) := by
  let g := Function.update f i (cut (fun x => ¬ B x) (f i))
  let D := A.erase i
  let S' := fun j => S j \ S i
  let F := fun z t => s.fill S f (patch D b z t)
  let tail₁ := fun z t x => if B x then weight R (s.rowWeight f A i t) x *
      integral G R D (s.fill S' (s.nextWeight G f t x) z) else 0
  have step (z : J → Z) (t : I → Z) :
      integral G R A (F z t) ≤ integral G R A (s.fill S g (patch D b z t)) +
        R.mean (tail₁ z t) := by
    apply (integral_split G R hi (s.fill_nonneg hf S _) B).trans_eq
    congr 1
    · apply integral_eq
      intro j _
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        funext x
        unfold fill g
        rw [Function.update_self]
        unfold cut
        split <;> simp
      · rw [Function.update_of_ne hj]
        unfold fill g
        rw [Function.update_of_ne hj]
    · apply congrArg R.mean
      funext x
      unfold tail₁
      have hp : F z t i = s.rowWeight f A i t := funext (s.pivot_fill hc z t)
      have he : integral G R D (fun j => cut (fun y => ¬G.Adj y x) (F z t j)) =
          integral G R D (s.fill S' (s.nextWeight G f t x) z) := by
        apply integral_eq
        intro j hj
        funext y
        unfold cut F
        rw [s.rest_fill hc z t hj]
        unfold fill nextWeight
        by_cases hy : G.Adj y x <;> simp [hy,S']
      simp only [F,D] at hp he ⊢
      rw [hp,he]
  unfold experiment
  rw [refresh_many s.law hc.1, refresh_many s.law hc.1
    (fun z => integral G R A (s.fill S g z))]
  have hh := (iid J s.law).mean_mono fun z => (iid I s.law).mean_mono (step z)
  simp_rw [FiniteLaw.mean_add] at hh
  apply hh.trans_eq
  congr 1
  rw [mean_comm (iid J s.law) (iid I s.law) (fun z t => R.mean (tail₁ z t))]
  apply congrArg (iid I s.law).mean
  funext t
  rw [mean_comm (iid J s.law) R (fun z => tail₁ z t)]
  apply congrArg R.mean
  funext x
  unfold tail₁
  by_cases hx : B x
  · simp only [hx,ite_true,FiniteLaw.mean_mul_const]; rfl
  · simp [hx,FiniteLaw.mean_const]

end Signal
end
end LocallyRamsey.Short
