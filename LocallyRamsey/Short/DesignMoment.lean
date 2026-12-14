module

public import LocallyRamsey.Short.Refresh
public import LocallyRamsey.IndependentBlocks

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ} {A : Finset I}

def chosen (A : Finset I) (x : I → Bool) := A.filter fun i => x i = true
def overflow (A : Finset I) (x : I → Bool) :=
  if (chosen A x).card ≤ 2 then 0 else (chosen A x).card

theorem count_generating (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ) :
    (iid I (bernoulli p h0 h1)).mean (fun x => c^(chosen A x).card) =
      (p*c + (1-p))^A.card := by
  let f := fun (_ : I) (b : Bool) => if b then c else 1
  have he (x : I → Bool) : c^(chosen A x).card = ∏ i ∈ A, f i (x i) := by
    unfold chosen f
    rw [← prod_filter,prod_const]
  have hu (i : I) : (bernoulli p h0 h1).mean (f i) = p*c+(1-p) := by
    simp [f,FiniteLaw.mean]
  simp_rw [he,iid_prod _ A f,hu,prod_const]

theorem control_overflow (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ)
    (hc : 3 ≤ c) (hp : A.card * (p*c) ≤ 1) :
    (iid I (bernoulli p h0 h1)).mean (fun x => exp (overflow A x : ℝ)) ≤
      exp (81 / c^3) := by
  let q := iid I (bernoulli p h0 h1)
  have hc' : 0 < c := by linarith
  have hpow : q.mean (fun x => c^(chosen A x).card) ≤ 3 := by
    rw [count_generating h0 h1]
    apply (pow_le_pow_left₀ (add_nonneg (mul_nonneg h0 hc'.le) (sub_nonneg.mpr h1))
      (show p*c+(1-p) ≤ exp (p*c) by linarith [add_one_le_exp (p*c)]) A.card).trans
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr hp).trans (by linarith [exp_one_lt_d9])
  have h (x : I → Bool) :
      exp (overflow A x : ℝ) ≤ 1 + (27 / c^3)*c^(chosen A x).card := by
    unfold overflow
    split
    · rw [Nat.cast_zero,exp_zero]; exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      apply le_add_of_nonneg_of_le zero_le_one
      set b := (chosen A x).card
      have he : b = 3+(b-3) := by omega
      rw [← mul_one (b:ℝ),exp_nat_mul,he,pow_add,pow_add,
        ← mul_assoc,div_mul_cancel₀ _ (by positivity : c^3 ≠ 0)]
      have ht : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
      exact mul_le_mul (by linarith only [pow_le_pow_left₀ (exp_pos 1).le ht 3])
        (pow_le_pow_left₀ (exp_pos _).le (ht.trans hc) _) (by positivity) (by norm_num)
  apply (q.mean_mono h).trans
  rw [FiniteLaw.mean_add,FiniteLaw.mean_const,FiniteLaw.mean_mul_const]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 27 / c^3 by positivity)) _).trans
  convert add_one_le_exp (81/c^3) using 1
  ring

theorem hit_pair (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : A.card * p ≤ 1/2)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    p^2/2 ≤ (iid I (bernoulli p h0 h1)).event (fun x => chosen A x = {i,j}) := by
  let H : Finset I := {i,j}
  have hH : H ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  let q := bernoulli p h0 h1
  let f := fun k (b : Bool) => if (b = true ↔ k ∈ H) then (1:ℝ) else 0
  have he (x : I → Bool) : (if chosen A x = H then (1:ℝ) else 0) = ∏ k ∈ A, f k (x k) := by
    by_cases hx : chosen A x = H
    · rw [ite_eq_left hx]
      symm
      apply prod_eq_one
      intro k hk
      have h : k ∈ chosen A x ↔ k ∈ H := by rw [hx]
      exact ite_eq_left (by simpa [chosen,hk] using h)
    rw [ite_eq_right hx]
    symm
    have h' : ∃ k ∈ A, ¬ (x k = true ↔ k ∈ H) := by
      by_contra! h
      apply hx
      ext k
      by_cases hk : k ∈ A
      · simpa [chosen,hk] using h k hk
      · simp [chosen,hk,show k ∉ H from fun h => hk (hH h)]
    obtain ⟨k,hk,hkx⟩ := h'
    exact prod_eq_zero hk (ite_eq_right hkx)
  rw [← FiniteLaw.mean_indicator]
  change p^2/2 ≤ (iid I q).mean (fun x => if chosen A x = H then 1 else 0)
  simp_rw [he,iid_prod q A f]
  rw [← prod_sdiff hH]
  have ht : (∏ k ∈ H, q.mean (f k)) = p^2 := by
    rw [prod_congr (rfl : H = H) (g := fun _ => p) (fun k hk => by
      simp [q,FiniteLaw.mean,f,hk]),prod_const]
    simp [H,hne]
  have hu : (∏ k ∈ A \ H, q.mean (f k)) = (1-p)^(A \ H).card := by
    rw [prod_congr (rfl : A \ H = A \ H) (g := fun _ => 1-p) (fun k hk => by
      simp [q,FiniteLaw.mean,f,(mem_sdiff.mp hk).2]),prod_const]
  rw [ht,hu]
  have hb : 1/2 ≤ (1-p)^(A \ H).card := by
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) (A \ H).card
    rw [← sub_eq_add_neg] at h
    linarith only [h,hp,mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (show A \ H ⊆ A from sdiff_subset))) h0]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg p)]

end
end LocallyRamsey.Short
