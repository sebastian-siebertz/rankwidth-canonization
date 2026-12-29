module

public import Rankwidth.PatternCount
public import Rankwidth.TanglePlan

/-! To test a side for a cheaper three-set cover, use three cuts. An atom must have a nonempty pattern precisely when it belongs to the side. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open CutDP.Joint
variable {D : Type} [Fintype D] [DecidableEq D] {a : V → D}
  {M : Matrix V V Bit} {w : ℕ}

def coverPattern (B : Finset D) (x : D) (I : Finset (Fin 3)) := I.Nonempty ↔ x ∈ B

omit [Fintype D] in
theorem cover_iff (U : Fin 3 → Finset D) (x : D) :
    (pattern U x).Nonempty ↔ x ∈ U 0 ∪ U 1 ∪ U 2 := by
  constructor
  · rintro ⟨i,m⟩
    have := (mem_filter.mp m).2
    fin_cases i <;> simp_all [pattern]
  · intro m
    simp only [mem_union] at m
    rcases m with (l|l)|l
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,l⟩⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_univ _,l⟩⟩
    exact ⟨2,mem_filter.mpr ⟨mem_univ _,l⟩⟩

theorem test_cover (M : Matrix V V Bit) (a : V → D) (B : Finset D) :
    ¬ Titanic (cutRank M ∘ expand a) B ↔
      ∃ j : Fin 3 → ℕ, (∀ t, j t < cutRank M (expand a B)) ∧ 0 < tally M a j (coverPattern B) := by
  classical
  constructor
  · intro n
    unfold Titanic at n
    push Not at n
    obtain ⟨L,l,R,r,S,s,inc,x,y,z⟩ := n
    let U : Fin 3 → Finset D := ![L,R,S]
    have eq : U 0 ∪ U 1 ∪ U 2 = B := Subset.antisymm (union_subset (union_subset l r) s) inc
    refine ⟨fun t => cutRank M (expand a (U t)),?_,card_pos.mpr
      ⟨U,mem_filter.mpr ⟨mem_univ _,rfl,fun x => by rw [coverPattern,cover_iff,eq]⟩⟩⟩
    intro t
    fin_cases t
    · exact x
    · exact y
    exact z
  · rintro ⟨j,low,m⟩ g
    obtain ⟨U,u⟩ := card_pos.mp m
    obtain ⟨eq,h⟩ := (mem_filter.mp u).2
    have un : U 0 ∪ U 1 ∪ U 2 = B := by ext x; exact (cover_iff U x).symm.trans (h x)
    have bd (i) : (cutRank M ∘ expand a) (U i) < (cutRank M ∘ expand a) B :=
      (congrFun eq i).trans_lt (low i)
    rcases g (U 0) (subset_union_left.trans (subset_union_left.trans un.le))
      (U 1) (subset_union_right.trans (subset_union_left.trans un.le))
      (U 2) (subset_union_right.trans un.le) un.ge with l|r|s
    · exact (bd 0).not_ge l
    · exact (bd 1).not_ge r
    exact (bd 2).not_ge s

theorem cover_query (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M ∘ expand a) w univ) (B : Finset D) (bd : cutRank M (expand a B) ≤ w) :
    ∃ T, Run M a (indicator (coverPattern B)) w w univ T ∧
      (¬ Titanic (cutRank M ∘ expand a) B ↔
        ∃ j : Fin 3 → ℕ, (∀ t, j t < cutRank M (expand a B)) ∧ 0 < count T M (blank _ _) j) := by
  obtain ⟨T,run⟩ := run_exists sym (indicator (coverPattern B)) w tree
  refine ⟨T,run,?_⟩
  rw [test_cover]
  apply exists_congr
  intro j
  apply and_congr_right
  intro low
  rw [run.tally_eq sym (fun t => (low t).le.trans bd)]

end Titanic

end Rankwidth
end
