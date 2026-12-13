module

public import LocallyRamsey.Power.Regular

@[expose] public section

/-! # The deterministic part of Lemma 4

A node is described by the sets of vertices lying below its children.
The two conditions at a node persist when these sets shrink. This lets
us skip levels without losing the conditions on the extracted trees.
-/

namespace LocallyRamsey.Power
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {a b d h k q : ℕ}

abbrev Rule (V : Type*) (q : ℕ) := (Fin q → Set V) → Prop

def Hereditary (P : Rule V q) : Prop :=
  ∀ {U W}, (∀ i, U i ⊆ W i) → P W → P U

def branch (f : Path q (d+1) → V) (i : Fin q) (x : Path q d) := f (Fin.cons i x)

def Good (P : Rule V q) : {d : ℕ} → (Path q d → V) → Prop
  | 0, _ => True
  | _d+1, f => P (fun i => Set.range (branch f i)) ∧ ∀ i, Good P (branch f i)

def HasTree (P : Rule V q) (d : ℕ) (U : Set V) : Prop :=
  ∃ f : Path q d ↪ V, Set.range f ⊆ U ∧ Good P f

/-- A successful first sampling stage can be described recursively.
At each node either all `b` children satisfy the first rule, or the
selected `q` children satisfy the second one. -/
inductive Mixed (P : Rule V b) (S : Rule V q) : ℕ → Set V → Prop
  | leaf {U : Set V} (hne : U.Nonempty) : Mixed P S 0 U
  | first {h : ℕ} {U : Set V} (hne : U.Nonempty) (W : Fin b → Set V)
      (sub : ∀ i, W i ⊆ U) (dis : Pairwise (Function.onFun Disjoint W)) (root : P W)
      (child : ∀ i, Mixed P S h (W i)) : Mixed P S (h+1) U
  | second {h : ℕ} {U : Set V} (hne : U.Nonempty) (W : Fin q → Set V)
      (sub : ∀ i, W i ⊆ U) (dis : Pairwise (Function.onFun Disjoint W)) (root : S W)
      (child : ∀ i, Mixed P S h (W i)) : Mixed P S (h+1) U

variable {U : Set V} {P : Rule V b} {S : Rule V q}

theorem height_zero (P : Rule V b) (hne : U.Nonempty) : HasTree P 0 U := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩, ?_, trivial⟩
  rintro _ ⟨_, rfl⟩
  exact hx

theorem HasTree.mono {W : Set V} (ht : HasTree P a W) (hs : W ⊆ U) : HasTree P a U := by
  obtain ⟨f, hf, hg⟩ := ht
  exact ⟨f, hf.trans hs, hg⟩

theorem join_trees (hp : Hereditary P) (W : Fin b → Set V)
    (sub : ∀ i, W i ⊆ U) (dis : Pairwise (Function.onFun Disjoint W)) (root : P W)
    (child : ∀ i, HasTree P a (W i)) : HasTree P (a+1) U := by
  choose f hf hg using child
  let g : Path b (a+1) → V := fun x => f (x 0) (Fin.tail x)
  have mem (x : Path b (a+1)) : g x ∈ W (x 0) := hf _ (Set.mem_range_self _)
  have inj : Function.Injective g := by
    intro x y he
    have h₀ : x 0 = y 0 := by
      by_contra hne
      exact Set.disjoint_left.mp (dis hne) (mem x) (he.symm ▸ mem y)
    have ht : Fin.tail x = Fin.tail y := by
      unfold g at he
      rw [h₀] at he
      exact (f _).injective he
    exact (Fin.cons_self_tail x).symm.trans (by rw [h₀, ht, Fin.cons_self_tail])
  refine ⟨⟨g, inj⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact sub _ (mem x)
  · change Good P g
    have e (i : Fin b) : branch g i = f i := by
      funext x
      simp [branch, g, Fin.tail_cons]
    rw [Good]
    simp only [e]
    exact ⟨hp hf root, hg⟩

/-- At a node of the first kind, a second tree in just one child suffices.
Otherwise we join the first trees in all children. The two cases are symmetric. -/
theorem extract_trees (hp : Hereditary P) (hs : Hereditary S)
    (tree : Mixed P S h U) (height : a+d ≤ h) : HasTree P a U ∨ HasTree S d U := by
  induction tree generalizing a d with
  | leaf hne =>
    have e : a = 0 := by omega
    exact Or.inl (e.symm ▸ height_zero P hne)
  | first hne W sub dis root _ ih =>
    cases a with
    | zero => exact Or.inl (height_zero P hne)
    | succ a =>
      apply or_iff_not_imp_right.mpr
      intro ht
      apply join_trees hp W sub dis root
      intro i
      exact (ih i (a := a) (d := d) (by omega)).resolve_right fun h => ht (h.mono (sub i))
  | second hne W sub dis root _ ih =>
    cases d with
    | zero => exact Or.inr (height_zero S hne)
    | succ d =>
      apply or_iff_not_imp_left.mpr
      intro ht
      apply join_trees hs W sub dis root
      intro i
      exact (ih i (a := a) (d := d) (by omega)).resolve_left fun h => ht (h.mono (sub i))

def meeting (W : Fin b → Set V) (I : Finset V) :=
  univ.filter fun i => ∃ v ∈ I, v ∈ W i

theorem mem_meeting {W : Fin b → Set V} {I : Finset V} {i : Fin b} :
    i ∈ meeting W I ↔ ∃ v ∈ I, v ∈ W i := by simp [meeting]

/-- No independent transversal of order `k`. Equivalently, an independent
set can meet fewer than `k` of the branches. -/
def dense (G : SimpleGraph V) (b k : ℕ) : Rule V b := fun W =>
  ∀ I : Finset V, Gᶜ.IsClique I →
    (meeting W I).card < k

theorem dense_hereditary (G : SimpleGraph V) : Hereditary (dense G b k) := by
  intro U W hw h I hI
  apply lt_of_le_of_lt (card_le_card ?_) (h I hI)
  intro i hi
  obtain ⟨v, hv, hx⟩ := mem_meeting.mp hi
  exact mem_meeting.mpr ⟨v, hv, hw i hx⟩

/-- Every independent set meets at most `k^a` leaves of a first tree. -/
theorem independent_le {G : SimpleGraph V} (I : Finset V) (hI : Gᶜ.IsClique I)
    {f : Path b a → V} (hf : Good (dense G b k) f) :
    (I.filter fun v => v ∈ Set.range f).card ≤ k ^ a := by
  induction a with
  | zero =>
    rw [pow_zero, card_le_one]
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (mem_filter.mp hx).2
    obtain ⟨j, rfl⟩ := (mem_filter.mp hy).2
    rw [Subsingleton.elim i j]
  | succ a ih =>
    rw [Good] at hf
    let S := meeting (fun i => Set.range (branch f i)) I
    let B := fun i => I.filter fun v => v ∈ Set.range (branch f i)
    have hS : S.card < k := hf.1 I hI
    have hsub : (I.filter fun v => v ∈ Set.range f) ⊆ S.biUnion B := by
      intro x hx
      obtain ⟨hv, y, rfl⟩ := mem_filter.mp hx
      have he : f y ∈ Set.range (branch f (y 0)) := ⟨Fin.tail y, by simp [branch]⟩
      exact mem_biUnion.mpr ⟨y 0, mem_meeting.mpr ⟨_, hv, he⟩, mem_filter.mpr ⟨hv, he⟩⟩
    calc
      _ ≤ ∑ i ∈ S, (B i).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _i ∈ S, k^a := sum_le_sum fun i _ => ih (hf.2 i)
      _ ≤ _ := by rw [sum_const, smul_eq_mul, pow_succ']; exact Nat.mul_le_mul_right _ hS.le

/-- A transversal has at most one vertex in each of the specified branches. -/
def Transversal (W : Fin q → Set V) (A : Finset V) : Prop :=
  ∃ label : V → Fin q, Set.InjOn label A ∧ ∀ v ∈ A, v ∈ W (label v)

/-- We count ordered adjacent pairs, so the right side is doubled. -/
def sparse (G : SimpleGraph V) (q : ℕ) (Q : ℝ) : Rule V q := fun W =>
  ∀ A : Finset V, Transversal W A →
    (((A ×ˢ A).filter fun e => G.Adj e.1 e.2).card : ℝ) ≤
      2 * (Real.exp (Q/50) * A.card + Real.exp (-Q/200) * (A.card : ℝ)^2)

theorem sparse_hereditary (G : SimpleGraph V) (Q : ℝ) : Hereditary (sparse G q Q) := by
  intro U W hw h A ha
  obtain ⟨label, hinj, hm⟩ := ha
  exact h A ⟨label, hinj, fun v hv => hw _ (hm v hv)⟩

end
end LocallyRamsey.Power
