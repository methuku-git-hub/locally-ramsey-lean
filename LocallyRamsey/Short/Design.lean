module

public import LocallyRamsey.Short.DesignMoment
public import LocallyRamsey.Short.Shared

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw Signal
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] {p : ℝ} {A : Finset I}
  {D N k : ℕ}

theorem union_bound {B : Type} [Fintype B] (q : FiniteLaw Z)
    (f : B → Z → Prop) (c : ℝ) (h : ∀ b, q.event (f b) ≤ c) :
    q.event (fun z => ∃ b, f b z) ≤ Fintype.card B * c :=
  (q.event_exists_le_sum f).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem union_two (q : FiniteLaw Z) (f g : Z → Prop) :
    q.event (fun z => f z ∨ g z) ≤ q.event f + q.event g := by
  simp only [← FiniteLaw.mean_indicator,← FiniteLaw.mean_add]
  apply q.mean_mono
  intro z
  split_ifs <;> first | norm_num; done | tauto

theorem miss (q : FiniteLaw Z) (f : Z → Prop) {a : ℝ} (ha : a ≤ q.event f) :
    (iid (Fin D) q).event (fun z => ∀ j, ¬ f (z j)) ≤ exp (D * -a) := by
  let g := fun z => if ¬ f z then (1:ℝ) else 0
  have he (z : Fin D → Z) :
      (if ∀ j, ¬f (z j) then (1:ℝ) else 0) = ∏ j, g (z j) := by
    split
    · rename_i h
      exact (prod_eq_one (fun j _ => ite_eq_left (h j))).symm
    · rename_i h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (by simp [g,hj])).symm
  rw [← FiniteLaw.mean_indicator]
  simp_rw [he,iid_prod q univ (fun _ => g),prod_const,card_univ,Fintype.card_fin]
  rw [exp_nat_mul]
  apply pow_le_pow_left₀ (q.mean_nonneg (fun z => by unfold g; split <;> norm_num))
  unfold g
  rw [q.mean_indicator,q.event_not]
  linarith [add_one_le_exp (-a)]

theorem mgf_tail (q : FiniteLaw Z) (f : Z → ℝ) {a : ℝ}
    (h : q.mean (fun z => exp (f z)) ≤ exp a) (b : ℝ) :
    (iid (Fin D) q).event (fun z => b ≤ ∑ j, f (z j)) ≤ exp (D*a-b) := by
  let g := fun z : Fin D → Z => ∏ j, exp (f (z j))
  have h1 : (iid (Fin D) q).mean g ≤ exp (D*a) := by
    unfold g
    rw [iid_prod q univ (fun _ z => exp (f z)),prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
    exact pow_le_pow_left₀ (q.mean_nonneg fun z => (exp_pos _).le) h D
  rw [exp_sub]
  apply le_trans _ (div_le_div_of_nonneg_right h1 (exp_pos b).le)
  apply le_trans _ ((iid (Fin D) q).event_ge_le (X := g)
    (fun z => prod_nonneg fun _ _ => (exp_pos _).le) (exp_pos b))
  apply event_mono
  intro z hz
  unfold g
  rw [← exp_sum, exp_le_exp]
  exact hz

def subsets (N k : ℕ) := (univ : Finset (Fin N)).powersetCard k

theorem count_subsets (N k : ℕ) : (Fintype.card ↥(subsets N k) : ℝ) ≤ (N:ℝ)^k := by
  exact_mod_cast (show Fintype.card ↥(subsets N k) ≤ N^k by
    simpa [subsets] using Nat.choose_le_pow N k)

def system (z : Fin D → I → Bool) (i : I) := univ.filter fun j => z j i = true

omit [Fintype I] [DecidableEq I] in
theorem system_hit (z : Fin D → I → Bool) (A : Finset I) (j : Fin D) :
    hits A (system z) j = chosen A (z j) := by
  ext i
  simp [system,hits,chosen]

theorem design {c b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hp : k*p ≤ 1/2) (hc : 3 ≤ c) (hk : k*(p*c) ≤ 1)
    (h : (N:ℝ)^k * (N^2 * exp (D * -(p^2/2)) + exp (D * (81/c^3)-b)) < 1) :
    ∃ S : Fin N → Finset (Fin D), ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < b := by
  let q := iid (Fin N) (bernoulli p h0 h1)
  let r := iid (Fin D) q
  let bad := fun (W : ↥(subsets N k)) (z : Fin D → Fin N → Bool) =>
    (¬coversPairs W.val (system z)) ∨ b ≤ ∑ j, (toll W.val (system z) j : ℝ)
  let B := (N:ℝ)^2 * exp (D * -(p^2/2)) + exp (D * (81/c^3)-b)
  have bound (W : ↥(subsets N k)) : r.event (bad W) ≤ B := by
    let A := W.val
    have ha : A.card = k := (mem_powersetCard.mp W.property).2
    let lost := fun (ij : Fin N × Fin N) (z : Fin D → Fin N → Bool) =>
      ij.1 ∈ A ∧ ij.2 ∈ A ∧ ij.1 ≠ ij.2 ∧ ∀ l, hits A (system z) l ≠ {ij.1,ij.2}
    have he (ij : Fin N × Fin N) : r.event (lost ij) ≤ exp (D * -(p^2/2)) := by
      by_cases hij : ij.1 ∈ A ∧ ij.2 ∈ A ∧ ij.1 ≠ ij.2
      · apply le_trans _ (miss q (fun x => chosen A x = {ij.1,ij.2})
          (hit_pair h0 h1 (by rw [ha];exact hp) hij.1 hij.2.1 hij.2.2))
        apply event_mono
        intro z hz j
        rw [← system_hit]
        exact hz.2.2.2 j
      · have eq (z : Fin D → Fin N → Bool) : ¬lost ij z := fun hz =>
          hij ⟨hz.1,hz.2.1,hz.2.2.1⟩
        rw [← r.mean_indicator]
        simp only [eq,ite_false,mean_const]
        exact (exp_pos _).le
    apply (union_two r _ _).trans
    apply add_le_add
    · have hv := union_bound r lost _ he
      rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at hv
      apply le_trans _ hv
      apply event_mono
      intro z hz
      unfold coversPairs at hz
      push Not at hz
      obtain ⟨i,hi,j,hj,hij,hz⟩ := hz
      exact ⟨(i,j),hi,hj,hij,hz⟩
    · have hm := mgf_tail (D := D) q (fun x => (overflow A x : ℝ))
        (control_overflow h0 h1 c hc (by rw [ha]; exact hk)) b
      simpa only [r,toll,overflow,system_hit] using hm
  have hv := (union_bound r bad B bound).trans_lt
    ((mul_le_mul_of_nonneg_right (count_subsets N k) (by unfold B; positivity)).trans_lt h)
  obtain ⟨z,hz⟩ := r.event_lt_one_exists_not hv
  refine ⟨system z,fun A ha => ?_⟩
  have hw := not_or.mp (fun hx => hz ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩,hx⟩)
  exact ⟨not_not.mp hw.1,not_le.mp hw.2⟩

end
end LocallyRamsey.Short
