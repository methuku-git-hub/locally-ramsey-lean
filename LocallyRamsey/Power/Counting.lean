module

public import LocallyRamsey.Power.Regular

public section

/-! # Counting the shapes of small width

Weight an entry of size `j` by `exp (-√j / 1300)`. The weights can be
bounded by consecutive differences of a rational function. This avoids
an infinite series estimate and works for every finite alphabet.
-/

namespace LocallyRamsey.Power
open Real Finset

private theorem weight_le (j : ℕ) :
    exp (-(√((j : ℝ) + 1) / 1300)) ≤
      27040000 ^ 2 / (27040000 + (j : ℝ)) -
      27040000 ^ 2 / (27040000 + ((j+1 : ℕ) : ℝ)) := by
  let x := √((j : ℝ) + 1) / 5200
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : (27040000 + (j : ℝ) + 1) / 27040000 = 1 + x^2 := by
    unfold x
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  have h : ((27040000 + (j : ℝ) + 1) / 27040000)^2 ≤ exp (√((j : ℝ) + 1) / 1300) := by
    rw [hs, show √((j : ℝ) + 1) / 1300 = (↑(4 : ℕ) : ℝ) * x by unfold x; norm_num; ring,
      exp_nat_mul]
    calc
      _ ≤ ((x+1)^2)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      _ = (x+1)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_one_le_exp x) 4
  rw [exp_neg, Nat.cast_add, Nat.cast_one]
  apply le_trans (one_div_le_one_div_of_le (by positivity) h |>.trans' (one_div _).symm.le)
  field_simp
  linarith

private theorem weight_sum (q : ℕ) :
    (∑ i : Fin q, exp (-(√((i.val : ℝ) + 1) / 1300))) < exp 18 := by
  let F : ℕ → ℝ := fun j => 27040000 ^ 2 / (27040000 + (j : ℝ))
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-(√((j : ℝ) + 1) / 1300)))]
  calc
    _ ≤ ∑ j ∈ range q, (F j - F (j+1)) := sum_le_sum fun j _ => weight_le j
    _ = F 0 - F q := sum_range_sub' F q
    _ ≤ 27040000 := by
      have h : 0 ≤ F q := by unfold F; positivity
      exact (sub_le_self _ h).trans (by norm_num [F])
    _ < (2.7 : ℝ)^18 := by norm_num
    _ ≤ exp 18 := by
      have h : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      simpa using pow_le_pow_left₀ (by norm_num) h 18 |>.trans (exp_nat_mul 1 18).symm.le

/-- Fewer than `exp (20*d)` shapes have width at most `2600*d`. -/
theorem few_narrow (q d : ℕ) (hd : 0 < d) :
    ((univ.filter fun t : Path q d => width t ≤ 2600 * d).card : ℝ) < exp (20*d) := by
  classical
  let w : Fin q → ℝ := fun j => exp (-(√((j.val : ℝ) + 1) / 1300))
  have hw : (∑ j, w j) < exp 18 := weight_sum q
  have hw0 : 0 ≤ ∑ j, w j := sum_nonneg fun _ _ => (exp_pos _).le
  rw [← sum_boole]
  calc
    _ ≤ ∑ t : Path q d, exp (2*d) * ∏ i, w (t i) := by
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · unfold w
        rw [← exp_sum, ← exp_add, one_le_exp_iff, sum_neg_distrib, ← sum_div]
        unfold width at h
        linarith
      · exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => (exp_pos _).le)
    _ = exp (2*d) * (∑ j, w j)^d := by
      rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin d => Fin q) (fun _ j => w j)]
      simp
    _ < exp (2*d) * (exp 18)^d :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw hw0 hd.ne') (exp_pos _)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

/-- Lemma 5 for a uniformly random outcome. In each outcome, take the
paths leading to one surviving clique. We find a single wide shape occurring
in at least a `1 / q^d` fraction of the outcomes. -/
theorem frequent_shape {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q d r : ℕ}
    (hd : 0 < d) (hr : exp (20*d) ≤ (r : ℝ))
    (A : Ω → Finset (Path q d)) (hA : ∀ ω, r ≤ (A ω).card) :
    ∃ t : Path q d, 2600 * (d : ℝ) < width t ∧
      Fintype.card Ω ≤ q^d * (univ.filter fun ω => t ∈ shapes (A ω)).card := by
  classical
  have hex (ω : Ω) : ∃ t ∈ shapes (A ω), 2600 * (d : ℝ) < width t := by
    have h : ((univ.filter fun t : Path q d => width t ≤ 2600*d).card : ℝ)
        < ((shapes (A ω)).card : ℝ) := by
      rw [card_shapes]
      exact (few_narrow q d hd).trans_le (hr.trans (by exact_mod_cast hA ω))
    obtain ⟨t, ht, hn⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp h)
    exact ⟨t, ht, by simpa using hn⟩
  choose f hf hwide using hex
  let S := (univ : Finset Ω).image f
  obtain ⟨t, ht, hmax⟩ := exists_max_image S
    (fun t => (univ.filter fun ω => f ω = t).card) (univ_nonempty.image f)
  obtain ⟨ω, _, hω⟩ := mem_image.mp ht
  refine ⟨t, hω ▸ hwide ω, ?_⟩
  have hc : S.card ≤ q^d := by simpa [Path, Fintype.card_fun] using S.card_le_univ
  have hsub : (univ.filter fun ω => f ω = t) ⊆ (univ.filter fun ω => t ∈ shapes (A ω)) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2 ▸ hf x⟩
  calc
    _ = ∑ i ∈ S, (univ.filter fun x => f x = i).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [S]
    _ ≤ ∑ _i ∈ S, (univ.filter fun x => f x = t).card := sum_le_sum hmax
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul hc (card_le_card hsub)

end LocallyRamsey.Power
