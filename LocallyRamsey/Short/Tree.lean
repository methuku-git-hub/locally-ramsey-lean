module

public import LocallyRamsey.Short.Contraction
public import LocallyRamsey.Short.Size

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

/-- The polynomial counts patterns by their number of branching levels. -/
structure Patterns (h : ℕ) where
  ι : Type
  [fin : Fintype ι]
  count : ι → ℕ
  identity : ∀ y : ℝ, (∑ i, y ^ count i) = (1 + y)^h

attribute [instance] Patterns.fin

def Patterns.base : Patterns 0 where
  ι := Unit
  count := fun _ => 0
  identity := by simp

def Patterns.next {h} (A : Patterns h) : Patterns (h+1) where
  ι := A.ι × Bool
  count := fun j => if j.2 then A.count j.1 + 1 else A.count j.1
  identity := by
    intro y
    rw [Fintype.sum_prod_type, pow_succ, ← A.identity, sum_mul]
    apply sum_congr rfl
    intro i _
    simp [pow_succ]
    ring

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t δ : ℝ}

def Rules (G : SimpleGraph V) (B η t δ : ℝ) :=
  ∀ P : FiniteLaw V, (∀ x, P.prob x ≤ δ) → Nonempty (Rule G P B η t)

theorem no_gain (r : Rule G P B η t)
    (p : ChangeAt P B → RandomElement (Frame G I)) (i : I) (b : Bool)
    {K a d : ℝ} (h : ∀ Q, Controls (p Q) Q.val i K a d) :
    Controls (draw r.law (fun Q => twins (p Q))) P (i,b) (K*4) a d := by
  intro f hf
  rw [avg_draw]
  have h0 (Q : ChangeAt P B) : 0 ≤ (p Q).avg (fun L => L.score i f) :=
    (p Q).le_avg fun L => (L.unit i f hf).1
  calc
    _ ≤ r.law.avg (fun Q => 4 * (K * (a * Q.val.mean f + d))) := by
      apply r.law.avg_mono
      intro Q
      rw [twins_avg]
      have he (L R : Frame G I) : (join L R).score (i,b) f ≤ L.score i f + R.score i f := by
        have hl := le_add_of_nonneg_right (a := L.score i f) (R.unit i f hf).1
        cases b
        · exact max_le hl (le_add_of_nonneg_left (L.unit i f hf).1)
        · exact (min_le_left _ _).trans hl
      apply (p Q).avg_mono (f := fun L => (p Q).avg fun R => (join L R).score (i,b) f)
        (g := fun L => (p Q).avg fun R => L.score i f + R.score i f)
        (fun L => (p Q).avg_mono (he L)) |>.trans
      simp_rw [RandomElement.avg_add, RandomElement.avg_const]
      linarith only [h Q f hf, h0 Q]
    _ = _ := by
      rw [RandomElement.avg_mul, RandomElement.avg_mul, RandomElement.avg_add,
        RandomElement.avg_mul, r.avg_test, RandomElement.avg_const]
      ring

def leaves (G : SimpleGraph V) (P : FiniteLaw V) : RandomElement (Frame G Unit) where
  Ω := V
  law := P
  value := leaf G

theorem leaf_size (hδ : 0 ≤ δ) : Size (leaves G P) P 1 δ := by
  intro x
  have he : (leaves G P).avg (hit x) = P.prob x := by
    change (∑ y, P.prob y * hit x (leaf G y)) = _
    simp [hit, leaf, mul_ite]
  rw [he]
  constructor <;> linarith only [mul_nonneg hδ (P.nonneg x)]

theorem tree (h k : ℕ) (hB : 1 ≤ B) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (rules : Rules G B η t δ) :
    ∃ A : Patterns h, ∀ P : FiniteLaw V, (∀ x, B^h * P.prob x ≤ δ) →
      ∃ p : RandomElement (Frame G A.ι), Size p P (2^h) δ ∧
        (∀ z : p.Ω, (p.value z).vertices.card ≤ 2^h) ∧
        ∀ i, Controls p P i (4^h) (η ^ min (A.count i) k) (error t (min (A.count i) k)) := by
  induction h with
  | zero =>
    refine ⟨Patterns.base, fun P _ => ⟨leaves G P, ?_, ?_, ?_⟩⟩
    · rw [pow_zero]; exact leaf_size hδ
    · intro z; exact (card_singleton _).le
    intro i f _
    change P.mean f ≤ (4:ℝ)^0 * (η ^ min 0 k * P.mean f + error t (min 0 k))
    simp only [Nat.zero_min, pow_zero, one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  | succ h ih =>
    obtain ⟨A,ih⟩ := ih
    refine ⟨A.next, ?_⟩
    intro P hp
    have hb : 1 ≤ B^h := one_le_pow₀ hB
    obtain ⟨r⟩ := rules P fun x =>
      (le_mul_of_one_le_left (P.nonneg x) (one_le_pow₀ hB)).trans (hp x)
    have hQ (Q : ChangeAt P B) (x : V) : B^h * Q.val.prob x ≤ δ := by
      apply (mul_le_mul_of_nonneg_left (Q.property x) (by linarith : 0 ≤ B^h)).trans
      rw [← mul_assoc, ← pow_succ]
      exact hp x
    choose p hs hm hc using fun Q : ChangeAt P B => ih Q.val (hQ Q)
    refine ⟨draw r.law (fun Q => twins (p Q)), ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact size_step r p hs (fun Q x => (le_mul_of_one_le_left (Q.val.nonneg x) hb).trans (hQ Q x))
    · rintro ⟨z,l,u⟩
      let Q := r.law.value z
      rw [pow_succ, Nat.mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (hm Q l) (hm Q u))
    rintro ⟨i,b⟩
    rw [pow_succ]
    have hi := fun Q => hc Q i
    cases b
    · exact no_gain r p i false hi
    · change Controls _ _ _ _ (η ^ min (A.count i + 1) k) (error t (min (A.count i + 1) k))
      by_cases hl : A.count i < k
      · rw [min_eq_left (show A.count i + 1 ≤ k from hl)]
        simp only [min_eq_left hl.le] at hi
        exact branch r p i hi (one_le_pow₀ (by norm_num)) he he' ht
      · have eq : min (A.count i + 1) k = min (A.count i) k := by omega
        rw [eq]
        exact no_gain r p i true hi

end
end LocallyRamsey.Short
