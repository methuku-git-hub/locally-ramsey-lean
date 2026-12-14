module

public import LocallyRamsey.Short.Dual

@[expose] public section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : FiniteLaw V} {T B η t : ℝ}

def cost (G : SimpleGraph V) (p : RandomElement (Test P T)) (Q : FiniteLaw V) :=
  p.avg fun g => √(edge G Q g.val)

def bar (p : RandomElement (Test P T)) (x : V) := p.avg (fun g => g.val x)

theorem bar_bounds (p : RandomElement (Test P T)) (x : V) : 1 ≤ bar p x ∧ bar p x ≤ T :=
  ⟨p.le_avg fun g => g.property.1.1 x, p.avg_le fun g => g.property.1.2 x⟩

theorem bar_mean (p : RandomElement (Test P T)) : P.mean (bar p) ≤ 2 := by
  rw [show P.mean (bar p) = p.avg (fun g => P.mean g.val) from
    (avg_mean p P fun g => g.val).symm]
  exact p.avg_le fun g => g.property.2

theorem cost_bound (G : SimpleGraph V) (p : RandomElement (Test P T)) (Q : FiniteLaw V) :
    cost G p Q ≤ Q.mean (bar p) := by
  rw [show Q.mean (bar p) = p.avg (fun g => Q.mean g.val) from
    (avg_mean p Q fun g => g.val).symm]
  exact p.avg_mono fun g => edge_upper G Q fun x => zero_le_one.trans (g.property.1.1 x)

theorem centered_mean (p : RandomElement (FiniteLaw V)) (hp : Centered p P) (f : V → ℝ) :
    p.avg (fun Q => Q.mean f) = P.mean f := by
  simp only [RandomElement.avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← hp x]
  simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]

theorem dual_law (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ p : RandomElement (Test P (1+exp t)),
      ∀ q, Centered q P → Within q P B → η/2 ≤ q.avg (cost G p) := by
  let u : Action P B := ⟨P.prob, ⟨P.nonneg, fun x =>
    le_mul_of_one_le_left (P.nonneg x) hB⟩, P.total⟩
  have hn : ∃ p, RandomElement.Balanced (feature P B) p :=
    ⟨pureChoice u, (balanced_iff _).mpr (fun x => avg_pure u _)⟩
  rcases compact_game (feature P B) (reward G) (continuous_reward G P B (1+exp t)) hn
    (show -η < -(η/2) by linarith) with ⟨q,hq,h⟩|⟨p,hp⟩
  · exact (fail (rule_of_game he' q hq h)).elim
  refine ⟨p, ?_⟩
  intro q hq hq'
  let q' : RandomElement (Action P B) := {
    Ω := q.Ω
    law := q.law
    value := fun i => ⟨(q.value i).prob, ⟨(q.value i).nonneg,hq' i⟩,(q.value i).total⟩
  }
  have h := hp q' ((balanced_iff _).mpr hq)
  unfold reward at h
  simp_rw [avg_neg, neg_le_neg_iff] at h
  exact h

/-- A common domain on which the weighted edge score is large for
every distribution below the new density cap. -/
theorem hard_domain {L A : ℝ} (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1)
    (ha : 1 ≤ A) (hl : 2 ≤ L) (hb : L*A ≤ B) (hta : 1+exp t ≤ η/4 * A)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ (p : RandomElement (Test P (1+exp t))) (R : FiniteLaw V), Dominated R P A ∧
      ∀ Q : FiniteLaw V, Dominated Q R L → η/8 * Q.mean (bar p) ≤ cost G p Q := by
  obtain ⟨p,hp⟩ := dual_law hB he he' fail
  let F (Q : FiniteLaw V) := cost G p Q - η/8 * Q.mean (bar p)
  have bd (Q : FiniteLaw V) : F Q ≤ η/4 * A := by
    have hn : 0 ≤ Q.mean (bar p) :=
      Q.mean_nonneg fun x => zero_le_one.trans (bar_bounds p x).1
    have hu : Q.mean (bar p) ≤ 1 + exp t :=
      (Q.mean_mono (fun x => (bar_bounds p x).2)).trans_eq (Q.mean_const _)
    unfold F
    linarith only [cost_bound G p Q, hu, hta, mul_nonneg he.le hn]
  have hh (q : RandomElement (FiniteLaw V)) (hq : Centered q P) (h' : Within q P B) :
      η/4 ≤ q.avg F := by
    unfold F
    rw [avg_sub, avg_mul, centered_mean q hq]
    linarith only [hp q hq h', mul_le_mul_of_nonneg_left (bar_mean p) he.le]
  obtain ⟨R,hR,hr⟩ := peel P F (by positivity) ha hl hb bd hh
  exact ⟨p,R,hR,fun Q hQ => sub_nonneg.mp (hr Q hQ)⟩

end
end LocallyRamsey.Short
