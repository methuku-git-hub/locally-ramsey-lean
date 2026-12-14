module

public import LocallyRamsey.Short.Refresh

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Z]
  {A : Finset I} {b : I → J}

def patch (A : Finset I) (b : I → J) (z : J → Z) (t : I → Z) (j : J) :=
  if h : ∃ i ∈ A, b i = j then t h.choose else z j

omit [Fintype I] [Fintype J] [DecidableEq I] [Fintype Z] in
theorem patch_on (hb : Set.InjOn b A) (z : J → Z) (t : I → Z) {i : I} (hi : i ∈ A) :
    patch A b z t (b i) = t i := by
  have h : ∃ k ∈ A, b k = b i := ⟨i,hi,rfl⟩
  rw [patch, dite_eq_left h, hb h.choose_spec.1 hi h.choose_spec.2]

omit [Fintype I] [Fintype J] [DecidableEq I] [Fintype Z] in
theorem patch_off (z : J → Z) (t : I → Z) {j : J} (hj : j ∉ A.image b) :
    patch A b z t j = z j := dite_eq_right (fun h => hj (mem_image.mpr h))

theorem refresh_many (p : FiniteLaw Z) (hb : Set.InjOn b A) (f : (J → Z) → ℝ) :
    (iid J p).mean f = (iid J p).mean fun z =>
      (iid I p).mean (fun t => f (patch A b z t)) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have he (z : J → Z) (t : I → Z) : patch ∅ b z t = z := by
      funext j
      exact patch_off z t (by simp)
    simp_rw [he,FiniteLaw.mean_const]
  | @insert i A hi ih =>
    have hs : Set.InjOn b A := hb.mono (fun k hk => mem_insert_of_mem hk)
    have e (z : J → Z) (t : I → Z) :
        patch (insert i A) b z t = Function.update (patch A b z t) (b i) (t i) := by
      funext j
      by_cases h : j = b i
      · subst j
        rw [Function.update_self, patch_on hb z t (mem_insert_self _ _)]
      rw [Function.update_of_ne h]
      by_cases hj : j ∈ A.image b
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        rw [patch_on hs z t hk, patch_on hb z t (mem_insert_of_mem hk)]
      · rw [patch_off z t hj, patch_off z t (by simp [h,hj])]
    have e' (z : J → Z) (t : I → Z) (u : Z) :
        patch A b z (Function.update t i u) = patch A b z t := by
      funext j
      by_cases hj : j ∈ A.image b
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        rw [patch_on hs _ _ hk, patch_on hs _ _ hk, Function.update_of_ne (by grind : k ≠ i)]
      rw [patch_off _ _ hj,patch_off _ _ hj]
    rw [refresh p (b i) f, ih hs]
    apply congrArg (iid J p).mean
    funext z
    symm
    rw [refresh p i]
    simp_rw [e,e',Function.update_self]

end
end LocallyRamsey.Short
