module

public import Rankwidth.MarkerTree
public import Rankwidth.LiftTangle

/-! Project the branch tree to each contraction. The proof does not assume that the chosen cut has order at most the target width. This is important when testing a smaller width. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

variable {w : ℕ}

theorem branch (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ)
    (tree : Tree f w X) :
    Tree (contracted f B) w (drop B X) ∨
      Tree (contracted f B) w (mark B X) ∧ Forced f B X := by
  induction tree with
  | @leaf X size low =>
    left
    by_cases ne : X.Nonempty
    · obtain ⟨x,m⟩ := ne
      have ex : X = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by rwa [card_singleton]) |>.symm
      subst X
      apply Tree.leaf (drop_tiny _)
      change f (expand (collapse B) (drop B {x})) ≤ w
      rw [expand_drop]
      by_cases hit : x ∈ B
      · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hit),zero]
        exact Nat.zero_le _
      rwa [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hit)]
    rw [not_nonempty_iff_eq_empty.mp ne,show drop B ∅ = ∅ by ext z; cases z <;> simp]
    apply Tree.leaf (by simp)
    change f (expand (collapse B) ∅) ≤ w
    rw [show expand (collapse B) ∅ = ∅ by ext; simp [mem_expand],zero]
    exact Nat.zero_le _
  | @fork L R lt rt dis low l r =>
    rcases l with l|⟨l,u⟩ <;> rcases r with r|⟨r,v⟩
    · by_cases bd : f ((L ∪ R) \ B) ≤ w
      · left
        have cap : contracted f B (drop B (L ∪ R)) ≤ w := by
          simp only [contracted,Function.comp_apply,expand_drop,bd]
        rw [drop_union] at cap ⊢
        exact .fork l r (drop_disj B dis) cap
      exact .inr (at_split h g a l r dis low lt.order rt.order (by omega))
    · have move := ((positive (v.meets g (subset_union_right (s₁ := L)))).order h).trans low
      have force : Forced f B (L ∪ R) := by
        obtain ⟨U,sub,yes⟩ := v
        exact ⟨U,sub.trans subset_union_right,yes⟩
      refine .inr ⟨?_,force⟩
      rw [union_comm] at move ⊢
      exact mark_join B dis.symm r l move
    · have move := ((positive (u.meets g (subset_union_left (s₂ := R)))).order h).trans low
      obtain ⟨U,sub,yes⟩ := u
      exact .inr ⟨mark_join B dis l r move,U,sub.trans subset_union_left,yes⟩
    exact False.elim (u.not_both g v dis)

theorem transfer (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ)
    (tree : Tree f w univ) : Tree (contracted f B) w univ := by
  have full : mark B univ = univ := by ext z; cases z <;> simp [mark]
  rw [← full]
  rcases branch h zero g a tree with l|r
  · have cap := l.order
    simp only [contracted,Function.comp_apply,expand_drop,sdiff_eq_inter_compl,univ_inter,h.symm] at cap
    exact attach h l cap (by rw [univ_inter]) tree.order
  exact r.1

end Titanic

end Rankwidth
end
