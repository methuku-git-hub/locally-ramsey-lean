module

public import LocallyRamsey.Short.Distribution

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement

variable {V : Type} [Fintype V]

def Dominated (Q P : FiniteLaw V) (B : ℝ) := ∀ x, Q.prob x ≤ B * P.prob x

theorem Dominated.trans {Q P R : FiniteLaw V} {a b : ℝ}
    (h : Dominated Q P a) (g : Dominated P R b) (ha : 0 ≤ a) :
    Dominated Q R (a*b) := by
  intro x
  rw [mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (g x) ha)

theorem Dominated.mono {Q P : FiniteLaw V} {a b : ℝ}
    (h : Dominated Q P a) (he : a ≤ b) : Dominated Q P b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right he (P.nonneg x))

def Centered (p : RandomElement (FiniteLaw V)) (P : FiniteLaw V) :=
  ∀ x, p.avg (fun Q => Q.prob x) = P.prob x

def Within (p : RandomElement (FiniteLaw V)) (P : FiniteLaw V) (B : ℝ) :=
  ∀ i, Dominated (p.value i) P B

/-- If every decomposition of P has high average cost, one remainder
has nonnegative cost under every further bounded change of law. -/
theorem peel (P : FiniteLaw V) (F : FiniteLaw V → ℝ) {B L A c : ℝ}
    (hc : 0 < c) (ha : 1 ≤ A) (hl : 2 ≤ L) (hb : L*A ≤ B)
    (bd : ∀ Q, F Q ≤ c*A)
    (hard : ∀ p, Centered p P → Within p P B → c ≤ p.avg F) :
    ∃ R : FiniteLaw V, Dominated R P A ∧ ∀ Q : FiniteLaw V, Dominated Q R L → 0 ≤ F Q := by
  by_contra! hf
  have la : 0 < L := by linarith
  have aa : 0 < A := by linarith
  have ab : 2*A ≤ B := by linarith [mul_le_mul_of_nonneg_right hl aa.le]
  let e := L⁻¹
  have he : 0 < e := inv_pos.mpr la
  have he' : e ≤ 1/2 := by rw [show e = 1/L from (one_div L).symm]; gcongr
  have he1 : 0 < 1-e := by linarith
  let Good := fun (s : ℝ) (R : FiniteLaw V) =>
    0 < s ∧ (∀ x, s * R.prob x ≤ P.prob x) ∧ Dominated R P B ∧
    ∀ p, Centered p R → Within p P B → c ≤ s * p.avg F
  have low (s : ℝ) (R : FiniteLaw V) (h : Good s R) : 1 ≤ s*A := by
    have h' := h.2.2.2 (pureChoice R) (fun x => avg_pure R _) (fun _ => h.2.2.1)
    rw [avg_pure] at h'
    apply le_of_mul_le_mul_left _ hc
    linarith only [h', mul_le_mul_of_nonneg_left (bd R) h.1.le]
  have iter (j : ℕ) : ∃ s R, Good s R ∧ s*A ≤ A - j*e := by
    induction j with
    | zero =>
      refine ⟨1,P,⟨zero_lt_one, fun _ => by simp, fun x =>
        le_mul_of_one_le_left (P.nonneg x) (by linarith), ?_⟩, by simp⟩
      intro p hp hp'
      rw [one_mul]
      exact hard p hp hp'
    | succ j ih =>
      obtain ⟨s,R,g,h⟩ := ih
      have hs := g.1
      have hsA := low s R g
      have hr : Dominated R P A := by
        intro x
        apply le_of_mul_le_mul_left _ hs
        linarith only [g.2.1 x, mul_le_mul_of_nonneg_right hsA (P.nonneg x)]
      obtain ⟨Q,hq,hfQ⟩ := hf R hr
      have qle (x : V) : e * Q.prob x ≤ R.prob x := by
        rw [show e = L⁻¹ from rfl, inv_mul_le_iff₀ la]
        exact hq x
      let D : FiniteLaw V := {
        prob := fun x => (R.prob x - e * Q.prob x) / (1-e)
        nonneg := fun x => div_nonneg (sub_nonneg.mpr (qle x)) he1.le
        total := by
          rw [← sum_div, sum_sub_distrib, ← mul_sum, R.total, Q.total, mul_one, div_self he1.ne']
      }
      have hd (x : V) : (1-e)*D.prob x = R.prob x - e * Q.prob x :=
        mul_div_cancel₀ _ he1.ne'
      have hd' (x : V) : (1-e) * D.prob x ≤ R.prob x :=
        (hd x).le.trans (sub_le_self _ (mul_nonneg he.le (Q.nonneg x)))
      refine ⟨s*(1-e), D, ⟨mul_pos hs he1, ?_, ?_, ?_⟩, ?_⟩
      · intro x
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hd' x) hs.le).trans (g.2.1 x)
      · intro x
        linarith only [mul_le_mul_of_nonneg_right he' (D.nonneg x), hd' x, hr x,
          mul_le_mul_of_nonneg_right ab (P.nonneg x)]
      · intro p hp hp'
        let m := mix (pureChoice Q) p he.le he1.le (by ring)
        have hm : Centered m R := by
          intro x
          unfold m
          rw [avg_mix, avg_pure, hp x, hd x]
          ring
        have hw : Within m P B := by
          rintro (i|i)
          · exact (hq.trans hr la.le).mono hb
          · exact hp' i
        have h' := g.2.2.2 m hm hw
        unfold m at h'
        rw [avg_mix, avg_pure] at h'
        linarith only [h', mul_neg_of_pos_of_neg (mul_pos hs he) hfQ]
      · push_cast
        linarith only [h, mul_le_mul_of_nonneg_left hsA he.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (A/e)
  obtain ⟨s,R,g,h⟩ := iter j
  linarith only [low s R g, h, (div_lt_iff₀ he).mp hj]

end
end LocallyRamsey.Short
