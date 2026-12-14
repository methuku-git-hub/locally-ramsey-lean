module

public import LocallyRamsey.Short.Draws
public import LocallyRamsey.Short.Prepare
public import LocallyRamsey.Short.Rows

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {N k m r D : ℕ} {a d M T : ℝ}
  {G : SimpleGraph V} {R : FiniteLaw V} {S : Fin N → Finset (Fin D)}
  {s : Signal V Z T}

def missed (R : FiniteLaw V) (f : Fin N → V → ℝ) := ∑ i, |R.mean (f i) - 1|

def allFree (G : SimpleGraph V) (R : FiniteLaw V) (k : ℕ) (f : Fin N → V → ℝ) :=
  ∑ A : ↥(subsets N k), integral G R A.val f

theorem integral_nonneg {f : Fin N → V → ℝ} (hf : ∀ i x, 0 ≤ f i x) (A : Finset (Fin N)) :
    0 ≤ integral G R A f := by
  apply FiniteLaw.mean_nonneg
  intro x
  split
  · exact prod_nonneg fun i _ => weight_nonneg R (hf i _)
  · exact le_rfl

theorem enough {f : Fin N → V → ℝ} (hm : 2*m ≤ N)
    (h : missed R f ≤ N/8) :
    m ≤ (univ.filter (fun i => 1/2 ≤ R.mean (f i))).card := by
  let U := univ.filter (fun i => 1/2 ≤ R.mean (f i))
  have hu : (N:ℝ) ≤ (U.card:ℝ) + 2 * missed R f := by
    have he : (U.card:ℝ) = ∑ i, if 1/2 ≤ R.mean (f i) then (1:ℝ) else 0 := by
      simp [U]
    rw [he,missed,mul_sum,← sum_add_distrib]
    apply le_trans (b := ∑ _i : Fin N, (1:ℝ)) (by simp)
    apply sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hi
      linarith [neg_le_abs (R.mean (f i)-1)]
  change m ≤ U.card
  have hm' : 2*(m:ℝ) ≤ N := by exact_mod_cast hm
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith)

theorem draw_contradiction [DecidableEq V] (hG : LocalIndep G m r)
    (hk : k ≤ r) (hm : 2*m ≤ N) {f : Fin N → V → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hmiss : missed R f ≤ N/8)
    (hz : allFree G R k f ≤ 1/2) (ha : 0 ≤ a)
    (hp : ∀ i x, (pick R (f i)).prob x ≤ a) (hc : (N:ℝ)^2*a ≤ 1/4) : False := by
  let q := product fun i => pick R (f i)
  let U := univ.filter (fun i => 1/2 ≤ R.mean (f i))
  let bad := fun A : ↥(subsets N k) => fun x => A.val ⊆ U ∧ Free G A.val x
  have hb (A : ↥(subsets N k)) : q.event (bad A) ≤ integral G R A.val f := by
    by_cases hA : A.val ⊆ U
    · rw [← integral_event G R f A.val (fun i _ => hf i) (fun i hi => (mem_filter.mp (hA hi)).2)]
      exact q.event_mono fun _ h => h.2
    · rw [← mean_indicator]
      simpa only [bad,hA,false_and,ite_false,FiniteLaw.mean_const] using
        (integral_nonneg (G := G) (R := R) hf A.val)
  have h1 : q.event (fun x => ∃ A, bad A x) ≤ 1/2 :=
    (q.event_exists_le_sum bad).trans ((sum_le_sum fun A _ => hb A).trans hz)
  have h2 : q.event (fun x => ¬Function.Injective x) ≤ 1/4 :=
    (repeated _ ha hp).trans hc
  obtain ⟨x,hx⟩ := q.event_lt_one_exists_not
    ((union_two q (fun x => ¬Function.Injective x) (fun x => ∃ A, bad A x)).trans_lt
      (by linarith only [h1,h2]))
  exact (not_or.mp hx).2 (positions hG hk U (enough hm hmiss) x (not_not.mp (not_or.mp hx).1))

theorem choose_labels (h : Stable s R D) (hn : 0 < N)
    {B : ℝ} (hB : 0 ≤ B) (hb : (N:ℝ)^k * B ≤ 1/4)
    (ht : ∀ A : Finset (Fin N), A.card = k →
      s.experiment G R A S (fun _ _ => 1) ≤ B) :
    ∃ z : Fin D → Z, missed R (fun i => s.weights (S i) z) ≤ N/8 ∧
      allFree G R k (fun i => s.weights (S i) z) ≤ 1/2 := by
  let f := fun z i => s.weights (S i) z
  let q := iid (Fin D) s.law
  have h1 : q.mean (fun z => missed R (f z)) ≤ N/16 := by
    unfold missed
    rw [q.mean_sum univ (fun i z => |R.mean (f z i)-1|)]
    apply (sum_le_sum (fun i _ => h (S i))).trans
    simp
    linarith
  have h2 : q.mean (fun z => allFree G R k (f z)) ≤ 1/4 := by
    unfold allFree
    rw [q.mean_sum univ (fun (A : ↥(subsets N k)) z => integral G R A.val (f z))]
    apply le_trans _ ((mul_le_mul_of_nonneg_right (count_subsets N k) hB).trans hb)
    apply le_trans (b := ∑ _A : ↥(subsets N k), B) _ (by simp)
    apply sum_le_sum
    intro A _
    have he (z : Fin D → Z) : s.fill S (fun _ _ => 1) z = f z := by
      funext i x; exact one_mul _
    have hh := ht A.val (mem_powersetCard.mp A.property).2
    unfold experiment at hh
    simp_rw [he] at hh
    exact hh
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨z,hz⟩ := some_le_mean q (fun z => 4 * missed R (f z) + N * allFree G R k (f z))
  rw [q.mean_add,q.mean_mul_const,q.mean_mul_const] at hz
  have hm : 0 ≤ missed R (f z) := sum_nonneg fun _ _ => abs_nonneg _
  have hf : 0 ≤ allFree G R k (f z) := sum_nonneg fun _ _ => integral_nonneg
    (fun i x => prod_nonneg fun j _ => (s.positive (z j) x).le) _
  refine ⟨z,?_,?_⟩
  · change missed R (f z) ≤ _
    linarith only [hz,h1,mul_le_mul_of_nonneg_left h2 hn'.le,mul_nonneg hn'.le hf]
  · change allFree G R k (f z) ≤ _
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hz,h1,mul_le_mul_of_nonneg_left h2 hn'.le,hm]

end
end LocallyRamsey.Short
