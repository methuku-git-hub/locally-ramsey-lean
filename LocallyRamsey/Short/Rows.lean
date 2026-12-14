module

public import LocallyRamsey.Short.Price

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d M a : ℝ} {A : Finset I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V} {G : SimpleGraph V}
  {s : Signal V Z T} {n : ℕ}

theorem paired_step (c : Costs n (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hn : A.card ≤ n) (hlarge : (n:ℝ)/2 < A.card) (hp : paired A S)
    (prev : ∀ i ∈ A, ∀ g, allowed T (A.erase i) (fun j => S j \ S i) g →
      s.experiment G R (A.erase i) (fun j => S j \ S i) g ≤
        price n d (A.card-1) * mass R (A.erase i) g)
    (hf : allowed T A S f) :
    s.experiment G R A S f ≤ price n d A.card * mass R A f := by
  let L := T ^ Fintype.card J
  have ht : 1 ≤ L := one_le_pow₀ s.scale
  have hl : 0 < L := by linarith
  have hm := c.cap
  have hd := c.pos
  have aux (k : ℕ) : ∀ g : I → V → ℝ, allowed T A S g → rank A g = k →
      s.experiment G R A S g ≤ price n d A.card * mass R A g := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro g hg he
      by_cases hsmall : ∃ i ∈ A, R.mean (g i) ≤ L/M
      · obtain ⟨i,hi,htiny⟩ := hsmall
        exact s.tiny G R hi hg htiny (c.slack_le hn ht)
      push Not at hsmall
      have hnz (i : I) (hi : i ∈ A) : 0 < R.mean (g i) :=
        (div_pos hl hm).trans (hsmall i hi)
      let U := fun i => positiveLaw R (g i)
      have hu (i : I) (hi : i ∈ A) : Dominated (U i) R M := by
        intro x
        have h0 := hnz i hi
        unfold U positiveLaw
        rw [dite_eq_left ⟨hg.nonneg i hi, h0⟩]
        change R.prob x * g i x / R.mean (g i) ≤ M * R.prob x
        rw [div_le_iff₀ h0, mul_assoc, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (R.nonneg x)
        rw [mul_comm]
        exact (hg.le s.scale hi x).trans ((div_lt_iff₀ hm).mp (hsmall i hi)).le
      have hc : 1 ≤ (A.card:ℝ)*d := by
        linarith only [c.many,mul_lt_mul_of_pos_right hlarge hd]
      obtain ⟨i,hi,hs⟩ := s.choose_row G U hden hu hd ha hda hc
      have hc' : s.cheap G R A i g d := by
        unfold cheap
        have eq : ((A.erase i).card:ℝ)+1 = (A.card:ℝ) := by exact_mod_cast card_erase_add_one hi
        rw [eq]
        exact hs
      obtain ⟨b,hb⟩ := hp i hi
      obtain ⟨hlt,hbad⟩ := s.bad_mass G hi hg.nonneg hnz hd c.small hc'
      have hk : rank A (s.bad G R A i g d) < k := (s.rank_lt G hi hlt).trans_eq he
      have hbad' := ih _ hk _ (s.bad_allowed G hg hi d R) rfl
      have hv := s.eliminate G hb hi hg.nonneg hnz hd hc'
        (show 0 ≤ price n d (A.card-1) from (exp_pos _).le)
        (fun t x => prev i hi _ (allowed.next s G hg hb t x))
      have hk0 : 0 ≤ price n d A.card := (exp_pos _).le
      have h1 := hbad'.trans (mul_le_mul_of_nonneg_left hbad hk0)
      have h2 := mul_le_mul_of_nonneg_right (c.later hlarge) (mass_nonneg R A g)
      exact hv.trans ((add_le_add h1 h2).trans_eq (by ring))
  exact aux _ f hf rfl

theorem paired_bound (c : Costs n (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hn : A.card ≤ n) (hp : paired A S) (hf : allowed T A S f) :
    s.experiment G R A S f ≤ price n d A.card * mass R A f := by
  induction A using Finset.strongInductionOn generalizing S f with
  | _ A ih =>
    by_cases h : (A.card:ℝ) ≤ (n:ℝ)/2
    · exact (s.paired_base G R hf.nonneg hp).trans
        (mul_le_mul_of_nonneg_right (c.early h) (mass_nonneg _ _ _))
    apply paired_step c hden ha hda hn (lt_of_not_ge h) hp _ hf
    intro i hi g hg
    rw [← card_erase_of_mem hi]
    exact ih (A.erase i) (erase_ssubset hi)
      ((card_le_card (erase_subset _ _)).trans hn) (hp.erase hi) hg

/-- Probability bound for any specified group of positions, keeping the
penalty from observations involving three or more positions explicit. -/
theorem fixed_group [Nonempty J] (c : Costs A.card (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (h : coversPairs A S) :
    s.experiment G R A S (fun _ _ => 1) ≤
      price A.card d A.card * T^(∑ j, toll A S j) :=
  s.unreserved G R h (exp_pos _).le fun _ _ hp hf =>
    paired_bound c hden ha hda le_rfl hp hf

end Signal
end
end LocallyRamsey.Short
