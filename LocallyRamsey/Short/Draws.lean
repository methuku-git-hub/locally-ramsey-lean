module

public import LocallyRamsey.Short.Design
public import LocallyRamsey.Short.Threshold
public import LocallyRamsey.Lower.DeferredDraws

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {N k m r : ℕ}

theorem repeated (p : Fin N → FiniteLaw V) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i x, (p i).prob x ≤ a) :
    (product p).event (fun x => ¬ Function.Injective x) ≤ (N:ℝ)^2*a := by
  let bad := fun (ij : Fin N × Fin N) (x : Fin N → V) => ij.1 ≠ ij.2 ∧ x ij.1 = x ij.2
  have hm (ij : Fin N × Fin N) : (product p).event (bad ij) ≤ a := by
    obtain ⟨i,j⟩ := ij
    by_cases hij : i = j
    · rw [← mean_indicator]; simpa [bad,hij,mean_const] using ha
    let j' : {k : Fin N // k ≠ i} := ⟨j,Ne.symm hij⟩
    let f := fun u : V × ({k : Fin N // k ≠ i} → V) => if u.2 j' = u.1 then (1:ℝ) else 0
    let q := product (fun k : {k : Fin N // k ≠ i} => p k.val)
    have aux := mean_split_at (S := fun _ : Fin N => V) p i f
    rw [staged_mean] at aux
    rw [← mean_indicator]
    refine le_trans (b := (p i).mean (fun x => q.mean (fun y => f (x,y)))) ?_ ?_
    · apply le_trans _ aux.le
      apply mean_mono
      intro x
      change (if i ≠ j ∧ x i = x j then (1:ℝ) else 0) ≤ if x j = x i then 1 else 0
      split_ifs <;> first | norm_num; done | grind
    · apply le_trans _ ((p i).mean_const a).le
      apply mean_mono
      intro x
      unfold f q
      dsimp only
      rw [mean_coordinate (S := fun _ => V) (fun k : {k : Fin N // k ≠ i} => p k.val) j' (fun z : V => if z = x then (1:ℝ) else 0)]
      simpa [mean,mul_ite,j'] using h j x
  have he := union_bound (product p) bad a hm
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at he
  apply le_trans _ he
  apply event_mono
  intro x h
  by_contra! hn
  exact h fun {i j} heq => Classical.byContradiction fun hne => hn (i,j) ⟨hne,heq⟩

/-- A test depending only on the coordinates of A has the same expectation
under either product law if they agree there. -/
theorem marginal (p q : I → FiniteLaw V) (A : Finset I) (he : ∀ i ∈ A, p i = q i)
    (F : (A → V) → ℝ) :
    (product p).mean (fun z => F (fun i => z i.val)) =
      (product q).mean (fun z => F (fun i => z i.val)) := by
  have aux (u : I → FiniteLaw V) : (product u).mean (fun z => F (fun i => z i.val)) =
      (product (fun i : A => u i.val)).mean F := by
    rw [mean_split_revealed (S := fun _ => V) u A (fun z => F z.1),staged_mean]
    simp only [mean_const]
  rw [aux,aux,show (fun i : A => p i.val) = (fun i : A => q i.val) from
    funext (fun i => he _ i.property)]

def pick (R : FiniteLaw V) (u : V → ℝ) : FiniteLaw V := positiveLaw R u

theorem integral_event (G : SimpleGraph V) (R : FiniteLaw V)
    (f : I → V → ℝ) (A : Finset I) (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x)
    (hm : ∀ i ∈ A, 1/2 ≤ R.mean (f i)) :
    (product (fun i => pick R (f i))).event (Free G A) = integral G R A f := by
  let q := fun i => if i ∈ A then pick R (f i) else R
  let F := fun z : A → V => if (∀ i j : A, i ≠ j → ¬ G.Adj (z j) (z i)) then (1:ℝ) else 0
  have he (x : I → V) : (if Free G A x then (1:ℝ) else 0) = F (fun i => x i.val) := by
    unfold F
    congr 1
    apply propext
    constructor
    · exact fun h i j hij => h i.val i.property j.val j.property
        (fun eq => hij (Subtype.ext eq))
    · exact fun h i hi j hj hij => h ⟨i,hi⟩ ⟨j,hj⟩ (fun eq => hij (congrArg Subtype.val eq))
  rw [← FiniteLaw.mean_indicator]
  simp_rw [he]
  rw [marginal _ q A (fun i hi => (ite_eq_left hi).symm)]
  unfold integral mean
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [← he x]
  split
  · rw [mul_one]
    have hp (i : I) : (q i).prob (x i) =
        R.prob (x i) * (if i ∈ A then weight R (f i) (x i) else 1) := by
      by_cases hi : i ∈ A
      · have h := hm i hi
        unfold q
        rw [ite_eq_left hi,ite_eq_left hi,pick,positiveLaw,
          dite_eq_left ⟨hf i hi, by linarith⟩,weight,normFactor,max_eq_right h,← mul_div_assoc]
      · simp [q,hi]
    change (∏ i, (q i).prob (x i)) = (∏ i, R.prob (x i)) * _
    simp_rw [hp,prod_mul_distrib,← prod_filter]
    simp
  · simp

omit [Fintype V] in
theorem positions [DecidableEq V] {G : SimpleGraph V} (hG : LocalIndep G m r)
    (hk : k ≤ r) (U : Finset (Fin N)) (hu : m ≤ U.card)
    (x : Fin N → V) (hx : Function.Injective x) :
    ∃ A : ↥(subsets N k), A.val ⊆ U ∧ Free G A.val x := by
  have h : m ≤ (U.image x).card := by rw [card_image_of_injective _ hx]; exact hu
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq h
  obtain ⟨L,hl,hL⟩ := hG W hc
  obtain ⟨K,hk',hK⟩ := exists_subset_card_eq (s := L) (hL.card_eq.symm ▸ hk)
  let A := K.preimage x hx.injOn
  have hkU : K ⊆ U.image x := (hk'.trans hl).trans hw
  have ha : A ⊆ U := by
    intro i hi
    obtain ⟨j,hj,he⟩ := mem_image.mp (hkU (mem_preimage.mp hi))
    exact hx he ▸ hj
  have heq : A.image x = K := by
    ext v
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_preimage.mp hi
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hkU hv)
      exact mem_image.mpr ⟨i,mem_preimage.mpr hv,rfl⟩
  have hc' : A.card = k := by rw [← card_image_of_injective A hx,heq,hK]
  refine ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc'⟩⟩,ha,?_⟩
  intro i hi j hj hij
  change j ∈ A at hj
  change i ∈ A at hi
  have h1 : x j ∈ L := hk' (mem_preimage.mp hj)
  have h2 : x i ∈ L := hk' (mem_preimage.mp hi)
  have had : Gᶜ.Adj (x j) (x i) := hL.isClique h1 h2 (hx.ne hij.symm)
  exact ((G.compl_adj _ _).mp had).2

end
end LocallyRamsey.Short
