module

public import Rankwidth.Placement

/-! Place the marker by induction on a rooted tree. A branch either works without the marker or contains a set whose removal leaves too little order in the contracted side. Two disjoint branches cannot both have the second property. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

variable {w : ℕ}

def Forced (f : Finset V → ℕ) (B X : Finset V) :=
  ∃ U ⊆ X, f (B \ U) < f B

omit [Fintype V] in
theorem Forced.meets (g : Titanic f B) (force : Forced f B X) (sub : X ⊆ Y) :
    f B ≤ f (Y ∩ B) := by
  obtain ⟨U,u,l⟩ := force
  apply Or.resolve_left (g.two (sdiff_subset (s := B) (t := U)) inter_subset_right _)
    l.not_ge
  intro x m
  by_cases n : x ∈ U
  · exact mem_union_right _ (mem_inter.mpr ⟨sub (u n),m⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨m,n⟩)

omit [Fintype V] in
theorem Forced.not_both (g : Titanic f B) (l : Forced f B X) (r : Forced f B Y)
    (d : Disjoint X Y) : False := by
  obtain ⟨U,u,a⟩ := l
  obtain ⟨W,v,b⟩ := r
  have sub : B ⊆ (B \ U) ∪ (B \ W) := by
    intro x m
    by_cases n : x ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨m,fun y => disjoint_left.mp d (u n) (v y)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,n⟩)
  exact (g.two sdiff_subset sdiff_subset sub).elim a.not_ge b.not_ge

theorem drop_union (B X Y : Finset V) : drop B (X ∪ Y) = drop B X ∪ drop B Y := by
  ext z
  cases z <;> simp

theorem drop_disj (B : Finset V) (d : Disjoint X Y) : Disjoint (drop B X) (drop B Y) := by
  apply disjoint_left.mpr
  rintro (_|x) m n
  · exact none_drop _ _ m
  exact disjoint_left.mp d (some_drop.mp m) (some_drop.mp n)

theorem mark_join (B : Finset V) (d : Disjoint X Y)
    (l : Tree (contracted f B) w (mark B X)) (r : Tree (contracted f B) w (drop B Y))
    (low : contracted f B (mark B (X ∪ Y)) ≤ w) :
    Tree (contracted f B) w (mark B (X ∪ Y)) := by
  have eq : mark B (X ∪ Y) = mark B X ∪ drop B Y := by rw [mark,mark,drop_union,insert_union]
  rw [eq] at low ⊢
  exact .fork l r (disjoint_insert_left.mpr ⟨none_drop _ _,drop_disj B d⟩) low

theorem attach (h : Connectivity f) (l : Tree (contracted f B) w (drop B X))
    (bound : f B ≤ w) (mass : f B ≤ f (X ∩ B)) (low : f X ≤ w) :
    Tree (contracted f B) w (mark B X) := by
  have small : Tree (contracted f B) w {none} :=
    .leaf (by simp) (by change f (expand (collapse B) {none}) ≤ w; rwa [fiber_none])
  have hi := ((positive mass).order h).trans low
  rw [mark,← singleton_union] at hi ⊢
  exact .fork small l (disjoint_singleton_left.mpr (none_drop _ _)) hi

theorem at_split (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
    (l : Tree (contracted f B) w (drop B X)) (r : Tree (contracted f B) w (drop B Y))
    (d : Disjoint X Y) (low : f (X ∪ Y) ≤ w) (lx : f X ≤ w) (ly : f Y ≤ w)
    (expensive : w < f ((X ∪ Y) \ B)) :
    Tree (contracted f B) w (mark B (X ∪ Y)) ∧ Forced f B (X ∪ Y) := by
  have loss : f (B \ (X ∪ Y)) < f B := by have := h.posi (X ∪ Y) B; omega
  have force : Forced f B (X ∪ Y) := ⟨_,Subset.refl _,loss⟩
  have hi := ((positive (force.meets g (Subset.refl _))).order h).trans low
  have cap : f B ≤ w := by
    have one := l.order
    have two := r.order
    simp only [contracted,Function.comp_apply,expand_drop] at one two
    simp only [contracted,Function.comp_apply,expand_mark] at hi
    have cover : Bᶜ ⊆ (X \ B) ∪ (Y \ B) ∪ ((X ∪ Y) ∪ B)ᶜ := by
      intro x m; simp only [mem_sdiff,mem_compl,mem_union] at m ⊢; tauto
    have parts := a (X \ B) (by intro x m; exact mem_compl.mpr (mem_sdiff.mp m).2)
      (Y \ B) (by intro x m; exact mem_compl.mpr (mem_sdiff.mp m).2)
      _ (compl_subset_compl.mpr subset_union_right) cover
    rw [h.symm B,h.symm ((X ∪ Y) ∪ B)] at parts
    omega
  have cover : B ⊆ (X ∩ B) ∪ (Y ∩ B) ∪ (B \ (X ∪ Y)) := by
    intro x m; simp only [mem_inter,mem_union,mem_sdiff]; tauto
  refine ⟨?_,force⟩
  rcases g _ inter_subset_right _ inter_subset_right _ sdiff_subset cover with x|y|z
  · exact mark_join B d (attach h l cap x lx) r hi
  · rw [union_comm] at hi ⊢
    exact mark_join B d.symm (attach h r cap y ly) l hi
  exact False.elim (loss.not_ge z)

end Titanic

end Rankwidth
end
