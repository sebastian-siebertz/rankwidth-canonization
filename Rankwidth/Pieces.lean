module

public import Rankwidth.Components

/-! Cover the leaves of a binary decomposition by sets of order
at most twice its width and by marked singletons. A recursive call
carries an outer set U down each chain with only one marked child. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {X U J : Finset V} {k : ℕ}

def Pieces (f : Finset V → ℕ) (k : ℕ) (J U : Finset V) (T : Finset (Finset V)) :=
  (∀ W ∈ T, (Disjoint W J ∧ f W ≤ 2*k) ∨ W.card ≤ 1) ∧
  ∀ x ∈ U, ∃ W ∈ T, x ∈ W

theorem Tree.marked (t : Tree f k X) (h : Connectivity f)
    (hu : f U ≤ k) (sub : X ⊆ U) (live : (U ∩ J).Nonempty) (incl : U ∩ J ⊆ X) :
    ∃ T : Finset (Finset V), T.card + 1 ≤ 3*(U ∩ J).card ∧ Pieces f k J U T := by
  induction t generalizing U with
  | @leaf X one low =>
    have dj : Disjoint (U \ X) J := disjoint_left.mpr fun _ m n =>
      (mem_sdiff.mp m).2 (incl (mem_inter.mpr ⟨(mem_sdiff.mp m).1,n⟩))
    have := h.posi U X
    have := card_pos.mpr live
    refine ⟨{X,U \ X},?_,?_,?_⟩
    · have := card_insert_le X {U \ X}
      rw [card_singleton] at this
      omega
    · intro W hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact .inr one
      · exact .inl ⟨dj,by omega⟩
    · intro x hx
      by_cases m : x ∈ X
      · exact ⟨X,by simp,m⟩
      · exact ⟨U \ X,by simp,mem_sdiff.mpr ⟨hx,m⟩⟩
  | @fork L R tl tr dj low il ir =>
    by_cases left : U ∩ J ⊆ L
    · exact il hu (subset_union_left.trans sub) live left
    by_cases right : U ∩ J ⊆ R
    · exact ir hu (subset_union_right.trans sub) live right
    have l : (L ∩ (U ∩ J)).Nonempty := by
      obtain ⟨x,hx,n⟩ := not_subset.mp right
      exact ⟨x,mem_inter.mpr ⟨(mem_union.mp (incl hx)).resolve_right n,hx⟩⟩
    have r : (R ∩ (U ∩ J)).Nonempty := by
      obtain ⟨x,hx,n⟩ := not_subset.mp left
      exact ⟨x,mem_inter.mpr ⟨(mem_union.mp (incl hx)).resolve_left n,hx⟩⟩
    obtain ⟨A,ca,ga,qa⟩ := il tl.order (Subset.refl _)
      (l.mono (inter_subset_inter (Subset.refl _) inter_subset_right)) inter_subset_left
    obtain ⟨B,cb,gb,qb⟩ := ir tr.order (Subset.refl _)
      (r.mono (inter_subset_inter (Subset.refl _) inter_subset_right)) inter_subset_left
    let W := U \ (L ∪ R)
    refine ⟨insert W (A ∪ B),?_,?_,?_⟩
    · have eq : L ∩ J ∪ R ∩ J = U ∩ J := by
        ext x
        simp only [mem_union,mem_inter]
        have e : x ∈ U ∧ x ∈ J → x ∈ L ∨ x ∈ R :=
          fun m => mem_union.mp (incl (mem_inter.mpr m))
        have b : x ∈ L ∨ x ∈ R → x ∈ U := fun m => sub (mem_union.mpr m)
        tauto
      have hh := card_union_of_disjoint
        (show Disjoint (L ∩ J) (R ∩ J) from dj.mono inter_subset_left inter_subset_left)
      rw [eq] at hh
      have := card_union_le A B
      have := card_insert_le W (A ∪ B)
      omega
    · intro Y hy
      rcases mem_insert.mp hy with rfl | m
      · have := h.posi U (L ∪ R)
        exact .inl ⟨disjoint_left.mpr fun _ m n =>
          (mem_sdiff.mp m).2 (incl (mem_inter.mpr ⟨(mem_sdiff.mp m).1,n⟩)),by unfold W; omega⟩
      · exact (mem_union.mp m).elim (ga Y) (gb Y)
    · intro x hx
      by_cases m : x ∈ L ∪ R
      · rcases mem_union.mp m with a | b
        · obtain ⟨Y,y,s⟩ := qa x a
          exact ⟨Y,mem_insert_of_mem (mem_union_left _ y),s⟩
        · obtain ⟨Y,y,s⟩ := qb x b
          exact ⟨Y,mem_insert_of_mem (mem_union_right _ y),s⟩
      · exact ⟨W,mem_insert_self _ _,mem_sdiff.mpr ⟨hx,m⟩⟩

theorem Tree.pieces (t : Tree f k univ) (h : Connectivity f) (J : Finset V) :
    ∃ T : Finset (Finset V), T.card ≤ 3*J.card+1 ∧ Pieces f k J univ T := by
  rcases eq_empty_or_nonempty J with e | live
  · subst J
    exact ⟨{univ},by simp,by simp [Pieces,show f univ ≤ 2*k by have := t.order; omega]⟩
  obtain ⟨T,bd,p⟩ := t.marked h t.order (Subset.refl _) (J := J) (by simpa using live) inter_subset_left
  rw [univ_inter] at bd
  exact ⟨T,by omega,p⟩

end Rankwidth
