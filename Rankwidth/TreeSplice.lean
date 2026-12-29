module

public import Rankwidth.TreeTransfer

/-! Root a contracted tree at the marker edge and remove the marker. Expanding all other leaves then recovers a tree on one original side. Joining the two sides proves the converse width implication. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

variable {w : ℕ}

theorem Tree.reroot (h : Connectivity f) (zero : f ∅ = 0) (tree : Tree f w univ) (x : V) :
    Tree f w {x}ᶜ := by
  have move {L R : Finset V} (d : Disjoint L R) (bound : f L ≤ w)
      (t : Tree f w R) (outside : Tree f w (L ∪ R)ᶜ) : Tree f w Lᶜ := by
    have eq : R ∪ (L ∪ R)ᶜ = Lᶜ := by
      ext y
      have dis : y ∈ L → y ∉ R := fun m => disjoint_left.mp d m
      simp only [mem_union,mem_compl]
      tauto
    have dis : Disjoint R (L ∪ R)ᶜ :=
      disjoint_left.mpr fun _ m n => mem_compl.mp n (mem_union_right _ m)
    have result := Tree.fork t outside dis (by rwa [eq,h.symm])
    rwa [eq] at result
  have aux (S : Finset V) (run : Tree f w S) (m : x ∈ S) (o : Tree f w Sᶜ) : Tree f w {x}ᶜ := by
    induction run with
    | leaf size _ =>
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by rwa [card_singleton])
      rwa [eq]
    | fork l r d _ a b =>
      rcases mem_union.mp m with u|v
      · exact a u (move d l.order r o)
      exact b v (move d.symm r.order l (by rwa [union_comm]))
  exact aux _ tree (mem_univ _) (by rw [compl_univ]; exact .leaf (by simp) (by omega))

namespace Titanic
open Tangle

theorem expand_tree {X' : Finset (Ground B)} (t : Tree (contracted f B) w X') (out : none ∉ X') :
    Tree f w (expand (collapse B) X') := by
  induction t with
  | @leaf U size low =>
    refine .leaf ?_ low
    apply card_le_one.mpr
    intro x m y n
    have mx := mem_expand.mp m
    have my := mem_expand.mp n
    have equal := card_le_one.mp size _ mx _ my
    by_cases bx : x ∈ B
    · simp [collapse,bx,out] at mx
    by_cases by' : y ∈ B
    · simp [collapse,by',out] at my
    simpa [collapse,bx,by',Subtype.ext_iff] using equal
  | fork _ _ d low l r =>
    have eq := CutDP.Batch.spread_union (collapse B)
    simp only [contracted,Function.comp_apply,eq] at low ⊢
    exact .fork (l (fun m => out (mem_union_left _ m))) (r (fun m => out (mem_union_right _ m)))
      (CutDP.Batch.spread_disjoint _ d) low

theorem uncontract (h : Connectivity f) (zero : f ∅ = 0) (t : Tree (contracted f B) w univ) :
    Tree f w Bᶜ := by
  have z : contracted f B ∅ = 0 := by
    unfold contracted
    simp [expand,zero]
  have r := t.reroot (h.contract _) z none
  have p := expand_tree r (by simp)
  have eq : expand (collapse B) {none}ᶜ = Bᶜ := by
    have move : expand (collapse B) {none}ᶜ = (expand (collapse B) {none})ᶜ := by
      ext x; simp [mem_expand]
    rw [move,fiber_none]
  rwa [eq] at p

theorem width_iff (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ) :
    Tree f w univ ↔ Tree (contracted f B) w univ ∧ Tree (contracted f Bᶜ) w univ := by
  constructor
  · intro t
    exact ⟨transfer h zero g a t,transfer h zero a (by rwa [compl_compl]) t⟩
  rintro ⟨l,r⟩
  have one := uncontract h zero l
  have two := uncontract h zero r
  rw [compl_compl] at two
  have root := Tree.fork two one disjoint_compl_right (by
    rw [union_compl]
    simpa [zero] using (h.symm ∅).le.trans (zero.le.trans (Nat.zero_le w)))
  rwa [union_compl] at root

end Titanic

end Rankwidth
end
