module

public import LocallyRamsey.Short.Sampling

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {N k m r D : ℕ} {a d M T : ℝ}
  {G : SimpleGraph V} {R : FiniteLaw V} {S : Fin N → Finset (Fin D)}
  {s : Signal V Z T}

theorem pick_bound (s : Signal V Z T) (R : FiniteLaw V)
    (A : Finset (Fin D)) (z : Fin D → Z) (x : V) :
    (pick R (s.weights A z)).prob x ≤ (T^D)^2 * R.prob x := by
  have h (x : V) : 0 ≤ s.weights A z x := prod_nonneg fun i _ => (s.positive _ _).le
  have ht := zero_lt_one.trans_le s.scale
  have hm := (mean_mass R (s.weight_bounds A z)).1
  have hp : 0 < R.mean (s.weights A z) := lt_of_lt_of_le (by positivity) hm
  have ha : A.card ≤ D := by simpa using card_le_univ A
  rw [pick,positiveLaw,dite_eq_left ⟨h,hp⟩]
  change R.prob x * s.weights A z x / R.mean (s.weights A z) ≤ _
  rw [div_le_iff₀ hp,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.weight_cap R ha z x) (R.nonneg x)

theorem contradiction [DecidableEq V] [NeZero D]
    (c : Costs k (T^D) M d) (hden : s.dense G R M a) (hstable : Stable s R D)
    (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hG : LocalIndep G m r) (hk : k ≤ r) (hm : 2*m ≤ N) (hn : 0 < N)
    {b δ : ℝ}
    (hdesign : ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < b)
    (hcost : (N:ℝ)^k * (price k d k * exp (b * log T)) ≤ 1/4)
    (hδ : 0 < δ) (hR : ∀ x, R.prob x ≤ δ)
    (hcoll : (N:ℝ)^2 * ((T^D)^2 * δ) ≤ 1/4) : False := by
  have ht := s.scale
  have hpos := zero_lt_one.trans_le ht
  have cc : Costs k (T^Fintype.card (Fin D)) M d := by simpa
  have hh (A : Finset (Fin N)) (h : A.card = k) :
      s.experiment G R A S (fun _ _ => 1) ≤ price k d k * exp (b * log T) := by
    obtain ⟨hp,htoll⟩ := hdesign A h
    have hc := fixed_group (show Costs A.card (T^Fintype.card (Fin D)) M d by rw [h];exact cc)
      hden ha hda hp
    rw [h] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← exp_log (show 0 < T^(∑ j, toll A S j) by positivity),log_pow,exp_le_exp,Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right htoll.le (log_nonneg ht)
  obtain ⟨z,hz,hF⟩ := choose_labels hstable hn
    (show 0 ≤ price k d k * exp (b * log T) by unfold price; positivity) hcost hh
  exact draw_contradiction hG hk hm
    (fun _ _ => prod_nonneg fun _ _ => (s.positive _ _).le) hz hF
    (by positivity : 0 ≤ (T^D)^2 * δ)
    (fun i x => (pick_bound s R (S i) z x).trans
      (mul_le_mul_of_nonneg_left (hR x) (sq_nonneg _))) hcoll

end
end LocallyRamsey.Short
