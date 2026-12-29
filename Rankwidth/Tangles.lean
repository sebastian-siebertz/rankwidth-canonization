module

public import Rankwidth.Cuts

/-! The tangle argument for the first order of disagreement (Section 4).
A tangle here has order j+1. The predicate records its small sides. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Tangle (f : Finset V → ℕ) (j : ℕ) where
  small : Finset V → Prop
  low : ∀ X, small X → f X ≤ j
  orient : ∀ X, f X ≤ j → (small Xᶜ ↔ ¬ small X)
  single : ∀ v, f {v} ≤ j → small {v}
  three : ∀ X Y Z, small X → small Y → small Z → X ∪ Y ∪ Z ≠ univ

variable {f : Finset V → ℕ} {j : ℕ} {E F : Finset V}

theorem Tangle.cover (t : Tangle f j) {X Y Z : Finset V} (sx : t.small X)
    (sy : t.small Y) (hz : f Z ≤ j) (sub : Z ⊆ X ∪ Y) : t.small Z := by
  by_contra h
  apply t.three X Y Zᶜ sx sy ((t.orient Z hz).mpr h)
  ext x
  simp only [mem_union,mem_compl,mem_univ,iff_true]
  by_cases z : x ∈ Z
  · exact Or.inl (mem_union.mp (sub z))
  · exact Or.inr z

theorem Tangle.down (t : Tangle f j) (s : t.small E) (low : f F ≤ j) (sub : F ⊆ E) :
    t.small F := t.cover s s low (sub.trans subset_union_left)

def Distinguishes (f : Finset V → ℕ) (j : ℕ) (E : Finset V) :=
  (∃ t : Tangle f j, t.small E) ∧ (∃ t : Tangle f j, ¬ t.small E)

/-- Minimality among all distinguishing sides works also when we exclude
the passive atom, since every subset of an allowed side is allowed. -/
structure Chosen (f : Finset V → ℕ) (j : ℕ) (E : Finset V) : Prop where
  diff : Distinguishes f j E
  minimal : ∀ U, U ⊂ E → ¬ Distinguishes f j U

theorem Chosen.low (c : Chosen f j E) : f E ≤ j := by
  obtain ⟨t,h⟩ := c.diff.1
  exact t.low _ h

theorem Chosen.split (c : Chosen f j E) {L R : Finset V}
    (l : L ⊂ E) (r : R ⊂ E) (cover : E ⊆ L ∪ R) : j < f L ∨ j < f R := by
  by_contra! h
  obtain ⟨a,sa⟩ := c.diff.1
  obtain ⟨b,sb⟩ := c.diff.2
  have sm {U} (su : U ⊂ E) (lo : f U ≤ j) : b.small U := by
    by_contra no
    exact c.minimal U su ⟨⟨a,a.down sa lo su.1⟩,b,no⟩
  exact sb (b.cover (sm l h.1) (sm r h.2) c.low cover)

theorem Chosen.difference (c : Chosen f j E) (meet : ¬ Disjoint E F)
    (p : ∃ t : Tangle f j, ¬t.small E ∧ t.small F) : j < f (E \ F) := by
  obtain ⟨t,be,sf⟩ := p
  obtain ⟨a,sa⟩ := c.diff.1
  by_contra! l
  have sub : E \ F ⊂ E := by
    refine ⟨sdiff_subset, fun h => meet (disjoint_left.mpr ?_)⟩
    exact fun _ hx => (mem_sdiff.mp (h hx)).2
  apply c.minimal _ sub
  refine ⟨⟨a,a.down sa l sdiff_subset⟩,t,fun z => be (t.cover z sf c.low ?_)⟩
  intro x hx
  by_cases h : x ∈ F
  · exact mem_union_right _ h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)

theorem Tangle.inter_big (t : Tangle f j) (be : ¬t.small E) (bf : ¬t.small F)
    (le : f E ≤ j) (lf : f F ≤ j) : ¬t.small (E ∩ F) := by
  intro bad
  apply be (t.cover bad ((t.orient _ lf).mpr bf) le ?_)
  intro x hx
  simp [hx]
  tauto

theorem Chosen.disjoint (c : Chosen f j E) (d : Chosen f j F) (ne : E ≠ F)
    (h : Connectivity f) (first : ∀ U, Distinguishes f j U → j ≤ f U) : Disjoint E F := by
  by_contra meet
  have l := c.low
  have r := d.low
  have same : (∃ t : Tangle f j, t.small E ∧ t.small F) ∧
      (∃ t : Tangle f j, ¬t.small E ∧ ¬t.small F) := by
    by_contra no
    have cross : ∀ X Y, Chosen f j X → Chosen f j Y →
        ¬ ((∃ t : Tangle f j, t.small X ∧ t.small Y) ∧
          (∃ t : Tangle f j, ¬t.small X ∧ ¬t.small Y)) →
        ∃ t : Tangle f j, ¬t.small X ∧ t.small Y := by
      intro X Y a b hyp
      obtain ⟨s,sy⟩ := b.diff.1
      obtain ⟨t,bx⟩ := a.diff.2
      by_cases sh : s.small X
      · exact ⟨t,bx,by by_contra y; exact hyp ⟨⟨s,sh,sy⟩,t,bx,y⟩⟩
      · exact ⟨s,sh,sy⟩
    have q := c.difference meet (cross E F c d no)
    have z := d.difference (fun m => meet m.symm) (cross F E d c (by
      rintro ⟨⟨s,u,v⟩,⟨t,w,x⟩⟩; exact no ⟨⟨s,v,u⟩,t,x,w⟩))
    have := h.posi E F
    omega
  obtain ⟨⟨s,se,sf⟩,⟨t,te,tf⟩⟩ := same
  have proper : E ∩ F ⊂ E := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_left, fun eq => ?_⟩
    exact d.minimal _ (Finset.ssubset_iff_subset_ne.mpr ⟨inter_eq_left.mp eq,ne⟩) c.diff
  have big : j < f (E ∩ F) := by
    by_contra! sm
    exact c.minimal _ proper ⟨⟨s,s.down se sm inter_subset_left⟩,t,t.inter_big te tf l r⟩
  have := h.submod E F
  have tiny : f (E ∪ F) < j := by omega
  exact (not_le.mpr tiny) (first _ ⟨⟨s,s.cover se sf tiny.le (Subset.refl _)⟩,
    t,fun z => te (t.down z l subset_union_left)⟩)

end Rankwidth
