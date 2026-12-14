module

public import LocallyRamsey.Short.Stability
public import LocallyRamsey.Short.Refresh

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V Z I : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I]
  {T : ℝ} (s : Signal V Z T)

def weights (A : Finset I) (z : I → Z) (x : V) := ∏ i ∈ A, s.w (z i) x

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem weight_bounds (A : Finset I) (z : I → Z) (x : V) :
    (T^A.card)⁻¹ ≤ s.weights A z x ∧ s.weights A z x ≤ T^A.card := by
  have ht := zero_lt_one.trans_le s.scale
  constructor
  · rw [← inv_pow, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => (inv_pos.mpr ht).le) fun i _ => (s.bounds (z i) x).1
  · rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => (s.positive (z i) x).le) fun i _ => (s.bounds (z i) x).2

omit [Fintype V] in
theorem weight_mean (A : Finset I) (x : V) :
    (iid I s.law).mean (fun z => s.weights A z x) = 1 := by
  unfold weights
  rw [iid_prod s.law A (fun _ z => s.w z x)]
  simp [s.balanced]

omit [Fintype V] [Fintype I] in
theorem update_weights {A : Finset I} {i : I} (hi : i ∉ A) (z : I → Z) (w : Z) (x : V) :
    s.weights A (Function.update z i w) x = s.weights A z x := by
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (by grind : j ≠ i)]

omit [Fintype I] [DecidableEq I] in
theorem weight_cap (P : FiniteLaw V) {D : ℕ} {A : Finset I} (hA : A.card ≤ D)
    (z : I → Z) (x : V) : s.weights A z x ≤ (T^D)^2 * P.mean (s.weights A z) := by
  have ht := zero_lt_one.trans_le s.scale
  have hp : 0 < T^D := by positivity
  have h := pow_le_pow_right₀ s.scale hA
  have hm := (mean_mass P (s.weight_bounds A z)).1
  have h1 := mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) h).trans hm) hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, (s.weight_bounds A z x).2, h]

theorem variation {P : FiniteLaw V} {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (hs : ∀ Q, Dominated Q P (((T^2)^D)^2) → s.energy Q ≤ s.energy P + ε^2)
    (A : Finset I) (hA : A.card ≤ D) :
    (iid I (s.shifted P).law).mean (fun z => |P.mean ((s.shifted P).weights A z) - 1|) ≤
      A.card * (3*ε) := by
  let g := s.shifted P
  induction A using Finset.induction_on with
  | empty =>
    have h (z : I → Z) : (s.shifted P).weights ∅ z = fun _ => 1 := by funext x; simp [weights]
    simp [h, FiniteLaw.mean_const]
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi] at hA ⊢
    have ha : A.card ≤ D := by omega
    have ht : 0 < T := zero_lt_one.trans_le s.scale
    have hm (z : I → Z) : 0 < P.mean (g.weights A z) :=
      lt_of_lt_of_le (by positivity : 0 < ((T^2)^A.card)⁻¹) (mean_mass P (g.weight_bounds A z)).1
    have hf (z : I → Z) (x : V) : 0 < g.weights A z x :=
      prod_pos fun j _ => g.positive (z j) x
    have hh := s.stable_step (iid I g.law) (g.weights A) hf hm (g.weight_mean A)
      (g.weight_cap P ha) he hs
    let M := fun z => P.mean (g.weights A z)
    have hd : (iid I g.law).mean (fun z => |P.mean (g.weights (insert i A) z) - M z|) ≤ 3*ε := by
      rw [refresh _ i]
      have h0 (z : I → Z) (w : Z) :
          g.weights (insert i A) (Function.update z i w) =
            fun x => g.weights A z x * g.w w x := by
        funext x
        unfold weights
        rw [prod_insert hi, Function.update_self, mul_comm]
        exact congrArg (fun a => a * g.w w x) (g.update_weights hi z w x)
      have h1 (z : I → Z) (w : Z) : M (Function.update z i w) = M z :=
        congrArg P.mean (funext (g.update_weights hi z w))
      simp_rw [h0,h1]
      exact hh
    push_cast
    rw [add_mul, one_mul, add_comm]
    apply le_trans _ (add_le_add hd (ih ha))
    rw [← FiniteLaw.mean_add]
    exact FiniteLaw.mean_mono _ fun z => abs_sub_le _ (M z) _

end Signal
end
end LocallyRamsey.Short
