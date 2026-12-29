module

public import Rankwidth.CutDP
public import Rankwidth.RootEvaluation

/-! Every instance in the hierarchy has the branch tree required for cut counting. Above order 3k take a lowering marker test. At lower orders split off any one atom. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem atom_branch (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (I : Instance (cutRank G.edge) k a X) :
    Tree (cutRank G.edge ∘ expand a) (4*k) univ := by
  let f := cutRank G.edge ∘ expand a
  have conn : Connectivity f := (cutRank_connectivity G.edge G.sym).contract a
  have fix := marker_repairs G.sym pos tree I.active
  have build (S : Finset D) (sub : S ⊆ X) (low : f S ≤ 4*k) : Tree f (4*k) S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases small : S.card ≤ 1
      · exact .leaf small low
      have split : ∃ U, S ∩ U ⊂ S ∧ S \ U ⊂ S ∧ f (S ∩ U) ≤ 4*k ∧ f (S \ U) ≤ 4*k := by
        by_cases high : 3*k < f S
        · obtain ⟨U,_,l,r⟩ := (fix S sub high).2
          exact ⟨U,⟨inter_subset_left,fun m => l.ne (congrArg f (Subset.antisymm inter_subset_left m))⟩,
            ⟨sdiff_subset,fun m => r.ne (congrArg f (Subset.antisymm sdiff_subset m))⟩,
            l.le.trans low,r.le.trans low⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
        have eq : S ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
        have le : f {x} ≤ k := I.low x
        have loss := conn.posi S {x}
        refine ⟨{x},?_,⟨sdiff_subset,fun m => (mem_sdiff.mp (m hx)).2 (mem_singleton_self _)⟩,
          by rw [eq]; omega,by omega⟩
        rw [eq]
        exact ⟨singleton_subset_iff.mpr hx,fun m => small ((card_le_card m).trans (card_singleton x).le)⟩
      obtain ⟨U,l,r,h,g⟩ := split
      have union : (S ∩ U) ∪ (S \ U) = S := by ext; simp
      have d : Disjoint (S ∩ U) (S \ U) :=
        disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 (mem_inter.mp m).2
      have node := Tree.fork (ih _ l (l.1.trans sub) h) (ih _ r (r.1.trans sub) g) d (by rwa [union])
      rwa [union] at node
  have start : f X ≤ k := I.initial_order
  have cap : f Xᶜ ≤ 4*k := by rw [conn.symm]; omega
  have top : f univ ≤ 4*k := by
    change cutRank G.edge (expand a univ) ≤ _
    rw [show expand a (univ : Finset D) = univ by ext; simp [mem_expand],root_rank]
    exact Nat.zero_le _
  have root := Tree.fork (build X (Subset.refl _) (by omega)) (.leaf I.passive cap)
    (disjoint_compl_right) (by rwa [union_compl])
  rwa [union_compl] at root

open CutDP.Batch in
theorem Instance.cut_queries (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (I : Instance (cutRank G.edge) k a X) (b : ℕ) :
    ∃ T, Run G.edge a b (4*k) univ T ∧ T.ids.card ≤ 2^(5*(b+4*k)^2) ∧
      ∀ j ≤ b, T.count G.edge ∅ ∅ j = (univ.filter fun A => cutRank G.edge (expand a A) = j).card := by
  obtain ⟨T,run⟩ := run_exists G.sym b (atom_branch tree pos I)
  exact ⟨T,run,run.size,fun _ hj => run.answer G.sym hj⟩

end Rankwidth
end
