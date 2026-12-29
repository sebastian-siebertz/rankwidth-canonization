module

public import Rankwidth.MarkerFamily

/-! A successful member of the family. We first minimize with the whole
exterior fixed, and only then restrict the graph to the chosen markers. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {a : V → D} {X Y : Finset D} {M : Matrix V V Bit}
  {H J A : Finset V} {k : ℕ}

theorem round_inside {f : Finset V → ℕ} (h : Connectivity f)
    (act : ∀ i ∈ X, Active f (expand a {i})) (S : Finset V) :
    ∃ B ⊆ X, f (expand a B ∪ (S ∩ (expand a X)ᶜ)) ≤ f S := by
  classical
  let H := expand a X
  obtain ⟨U,m,_⟩ := leastSide_exists h (inter_subset_right (s₁ := S) (s₂ := Hᶜ))
  let B := X.filter (fun i => ∃ v ∈ U, a v = i)
  have e : expand a B = U ∩ H := by
    ext x
    rw [mem_expand,mem_filter,mem_inter]
    constructor
    · rintro ⟨p,v,hv,q⟩
      have inc := expand_mono a X (singleton_subset_iff.mpr p)
      have whole := (act _ p).whole h m.toMinimum inc
      exact ⟨(whole v (mem_expand.mpr (mem_singleton.mpr q)) x
        (mem_expand.mpr (mem_singleton_self _))).mp hv,mem_expand.mpr p⟩
    · rintro ⟨u,z⟩
      exact ⟨mem_expand.mp z,x,u,rfl⟩
  refine ⟨B,filter_subset _ _,?_⟩
  have eq : expand a B ∪ (S ∩ Hᶜ) = U := by
    rw [e,← m.prescribed,← inter_union_distrib_left,sup_compl_eq_top,inf_top_eq]
  change f (expand a B ∪ (S ∩ Hᶜ)) ≤ _
  rw [eq]
  exact m.optimal S rfl

theorem restrict_markers (out : J ⊆ Hᶜ) (S : Finset V) :
    inducedOrder M (H ∪ J) (A ∪ (J ∩ S)) ≤ cutRank M (A ∪ (S ∩ Hᶜ)) := by
  apply rectangle_mono
  · intro i hi
    have d : i ∈ J → i ∉ H := fun m => mem_compl.mp (out m)
    simp only [mem_inter,mem_union,mem_compl] at *
    tauto
  · intro i hi
    simp only [mem_inter,mem_union,mem_compl] at *
    tauto

theorem successful (sym : ∀ i j, M i j = M j i)
    (pos : 1 ≤ k) (tree : Tree (cutRank M) k univ)
    (act : ∀ i ∈ X, Active (cutRank M) (expand a {i}))
    (big : 3*k < cutRank M (expand a X)) :
    let b := cutRank M (expand a X)
    ∃ Y ∈ markerFamily M a X, cutRank M (expand a (X ∩ Y)) ≤ 2*b/3+k ∧
      cutRank M (expand a (X \ Y)) ≤ 2*b/3+k := by
  let H := expand a X
  have swap : (rectangle M Hᶜ H).rank = cutRank M H := rectangle_swap M _ _ sym
  obtain ⟨J,out,card,basis⟩ := select_rows M Hᶜ H (cutRank M H) swap.ge
  change 3*k < cutRank M H at big
  obtain ⟨S,low,left,right⟩ := tree.balanced J (by omega)
  let A := J ∩ S
  have t : Markers M (expand a X) J A M :=
    ⟨out,card,basis,inter_subset_left,sym,fun _ _ _ => rfl⟩
  obtain ⟨Y,c,_⟩ := least_test_exists (costOf M a X J A) X (cost_submod sym a X J A)
  refine ⟨Y,member_marker.mpr ⟨J,A,M,t,c⟩,?_⟩
  let g := inducedOrder M (H ∪ J)
  let C := expand a Y ∪ A
  have sub : expand a Y ⊆ H := expand_mono a X c.sub
  have no : Disjoint H A := t.away (Subset.refl _)
  have small : g C ≤ k := by
    obtain ⟨B,inc,l⟩ := round_inside (cutRank_connectivity M sym) act S
    exact (c.opt B inc).trans ((restrict_markers out S).trans (l.trans low))
  have eq : g H = cutRank M H := t.agree sym (Subset.refl _)
  have lc : J ∩ (H ∪ C)ᶜ = J \ S := by
    ext i
    have d : i ∈ J → i ∉ H := fun m => mem_compl.mp (out m)
    have e : i ∈ expand a Y → i ∈ H := fun m => sub m
    simp only [C,A,mem_inter,mem_union,mem_compl,mem_sdiff]; tauto
  have ind := basis.trans card.symm
  have hg : Connectivity g := induced_connectivity M _ sym
  have l : (J \ S).card ≤ g (H ∪ C) := by
    rw [← lc,← hg.symm (H ∪ C)]
    exact marker_lower M ind (compl_subset_compl.mpr subset_union_left)
  have r : (J ∩ S).card ≤ g (C \ H) := by
    have eq' : C \ H = A := by
      unfold C
      rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr sub,empty_union,
        sdiff_eq_self_of_disjoint no.symm]
    rw [eq']
    simpa only [A,inter_eq_right.mpr (show J ∩ S ⊆ J from inter_subset_left)] using
      marker_lower M ind ((show J ∩ S ⊆ J from inter_subset_left).trans out)
  have a1 := hg.submod H C
  have a2 := hg.posi H C
  have e1 : H ∩ C = expand a (X ∩ Y) := by
    rw [expand_inter,show C = expand a Y ∪ A from rfl,inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp no,union_empty]
  have e2 : H \ C = expand a (X \ Y) := by
    rw [expand_diff]
    ext i
    have q : i ∈ H → i ∉ A := fun m => disjoint_left.mp no m
    change i ∈ H \ C ↔ i ∈ H \ expand a Y
    simp only [C,mem_sdiff,mem_union]; tauto
  rw [e1] at a1
  rw [e2] at a2
  have eq1 : g (expand a (X ∩ Y)) = cutRank M (expand a (X ∩ Y)) :=
    t.agree sym inter_subset_left
  have eq2 : g (expand a (X \ Y)) = cutRank M (expand a (X \ Y)) :=
    t.agree sym sdiff_subset
  change _ ≤ 2*cutRank M H/3+k ∧ _ ≤ 2*cutRank M H/3+k
  omega

theorem marker_repairs (sym : ∀ i j, M i j = M j i)
    (pos : 1 ≤ k) (tree : Tree (cutRank M) k univ)
    (act : ∀ i ∈ X, Active (cutRank M) (expand a {i})) :
    Repairs (cutRank M ∘ expand a) (3*k) X (markerFamily M a) := by
  intro S s big
  obtain ⟨Y,y,l,r⟩ := successful sym pos tree (fun i m => act i (s m))
    (X := S) big
  refine ⟨fun _ h => safe_family sym h,Y,y,?_⟩
  simp only [Function.comp_apply] at big ⊢
  omega

end Rankwidth
end
