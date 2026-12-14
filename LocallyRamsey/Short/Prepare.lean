module

public import LocallyRamsey.Short.Product

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z : Type} [Fintype V] [Fintype Z] {G : SimpleGraph V}
  {P : FiniteLaw V} {T L : ℝ}

/-- The expected mass lost to fluctuations is small for every choice of slots. -/
def Stable (s : Signal V Z T) (R : FiniteLaw V) (D : ℕ) :=
  ∀ A : Finset (Fin D), (iid (Fin D) s.law).mean (fun z =>
    |R.mean (s.weights A z) - 1|) ≤ 1/16

theorem prepare (s : Signal V Z T) (P : FiniteLaw V) (D J : ℕ) {ε : ℝ}
    (he : 0 < ε) (hj : log T ≤ J * ε^2) (hd : (D:ℝ) * (3*ε) ≤ 1/16) :
    ∃ R, Dominated R P ((((T^2)^D)^2)^J) ∧ Stable (s.shifted R) R D := by
  obtain ⟨R,hR,hs⟩ := s.stabilize P J (A := ((T^2)^D)^2)
    (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ s.scale))) hj
  refine ⟨R,hR,?_⟩
  intro A
  have ha : A.card ≤ D := by simpa using card_le_univ A
  exact (s.variation he hs A ha).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ha) (by positivity : 0 ≤ 3*ε)).trans hd)

/-- A counterexample produces the same signal for all subsequent positions,
with both stability and a uniform lower bound on the edge score. -/
theorem prepare_failure {t η B A M ε : ℝ} {D J : ℕ}
    (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1) (ha : 1 ≤ A)
    (ht : T = 1 + exp t) (hl : 2 ≤ T * L) (hb : T * L * A ≤ B)
    (hta : T ≤ η/4 * A) (heps : 0 < ε) (hj : log T ≤ J * ε^2)
    (hd : (D:ℝ) * (3*ε) ≤ 1/16) (hm : 0 ≤ M) (hM : M * (((T^2)^D)^2)^J ≤ L)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ (Z : Type) (_inst : Fintype Z) (s : Signal V Z (T^2)) (R : FiniteLaw V),
      Dominated R P (((((T^2)^D)^2)^J) * A) ∧ Stable s R D ∧ s.dense G R M (η/8) := by
  subst T
  obtain ⟨p,R,hR,hprop⟩ := hard_domain hB he he' ha hl hb hta fail
  have ht' : 1 ≤ 1 + exp t := le_add_of_nonneg_right (exp_pos _).le
  let s := signalOf p ht'
  obtain ⟨U,hU,hs⟩ := prepare s R D J heps hj hd
  refine ⟨p.Ω, p.finite, s.shifted U, U, hU.trans hR (by positivity),hs,?_⟩
  intro Q hq
  rw [s.shifted_score]
  exact signal_dense p ht' hprop Q ((hq.trans hU hm).mono hM)

end
end LocallyRamsey.Short
