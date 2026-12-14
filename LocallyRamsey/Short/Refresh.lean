module

public import LocallyRamsey.Short.Signals

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]

def iid (I : Type) [Fintype I] [DecidableEq I] (p : FiniteLaw Z) :=
  FiniteLaw.product (fun _ : I => p)

/-- Refresh one coordinate of a product law. The proof swaps two independent
draws. It never divides by the probability of an observation. -/
theorem refresh (p : FiniteLaw Z) (i : I) (f : (I → Z) → ℝ) :
    (iid I p).mean f = (iid I p).mean fun z => p.mean fun u => f (Function.update z i u) := by
  let swap (a : (I → Z) × Z) := (Function.update a.1 i a.2, a.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨z,u⟩
    simp [swap]
  let E := hi.toPerm
  have prob (z : I → Z) (u : Z) :
      (iid I p).prob z * p.prob u = (iid I p).prob (Function.update z i u) * p.prob (z i) := by
    have hz (w : I → Z) : (iid I p).prob w =
        (∏ j ∈ univ.erase i, p.prob (w j)) * p.prob (w i) :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    rw [hz, hz, Function.update_self]
    have he : (∏ j ∈ univ.erase i, p.prob (Function.update z i u j)) =
        ∏ j ∈ univ.erase i, p.prob (z j) := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, mul_right_comm]
  have aux (g : ((I → Z) × Z) → ℝ) :
      ((iid I p).staged (fun _ => p)).mean g =
      ((iid I p).staged (fun _ => p)).mean (fun a => g (swap a)) := by
    apply Fintype.sum_equiv E
    intro a
    change ((iid I p).prob a.1 * p.prob a.2) * g a =
      ((iid I p).prob (swap a).1 * p.prob (swap a).2) * g (swap (swap a))
    rw [hi a, prob]
  have h := aux (fun a => f a.1)
  rw [FiniteLaw.staged_mean, FiniteLaw.staged_mean] at h
  simpa only [FiniteLaw.mean_const, swap] using h

/-- A product over an arbitrary fixed subset of the positions. -/
theorem iid_prod (p : FiniteLaw Z) (A : Finset I) (f : I → Z → ℝ) :
    (iid I p).mean (fun z => ∏ i ∈ A, f i (z i)) = ∏ i ∈ A, p.mean (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [FiniteLaw.mean_const]
  | @insert i A hi ih =>
    rw [refresh _ i, prod_insert hi, ← ih]
    have eq (z : I → Z) (u : Z) : (∏ j ∈ insert i A, f j (Function.update z i u j)) =
        f i u * ∏ j ∈ A, f j (z j) := by
      rw [prod_insert hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (by grind : j ≠ i)]
    simp_rw [eq]
    rw [← FiniteLaw.mean_mul_const]
    apply congrArg (iid I p).mean
    funext z
    simp only [FiniteLaw.mean, sum_mul, mul_assoc]

theorem iid_coord (p : FiniteLaw Z) (i : I) (f : Z → ℝ) :
    (iid I p).mean (fun z => f (z i)) = p.mean f := by
  simpa using iid_prod p {i} (fun _ => f)

end
end LocallyRamsey.Short
