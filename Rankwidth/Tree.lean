module

public import Rankwidth.Markers

/-! A rooted, binary presentation of a rank decomposition. The root
is inserted on an edge. All orders refer to the ambient vertex set. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] {f : Finset V → ℕ} {k : ℕ}

inductive Tree (f : Finset V → ℕ) (k : ℕ) : Finset V → Prop
  | leaf {X} : X.card ≤ 1 → f X ≤ k → Tree f k X
  | fork {L R} : Tree f k L → Tree f k R → Disjoint L R →
      f (L ∪ R) ≤ k → Tree f k (L ∪ R)

theorem Tree.order {X : Finset V} (t : Tree f k X) : f X ≤ k := by
  cases t <;> assumption

theorem Tree.heavy {X : Finset V} (t : Tree f k X) (J : Finset V) (size : 2 ≤ J.card)
    (many : 2 * J.card < 3 * (J ∩ X).card) :
    ∃ D, f D ≤ k ∧ J.card ≤ 3 * (J ∩ D).card ∧ 3 * (J ∩ D).card ≤ 2 * J.card := by
  induction t with
  | @leaf A one _ =>
    have := card_le_card (inter_subset_right (s₁ := J) (s₂ := A))
    omega
  | @fork L R tl tr _ _ il ir =>
    by_cases l : 2 * J.card < 3 * (J ∩ L).card
    · exact il l
    by_cases r : 2 * J.card < 3 * (J ∩ R).card
    · exact ir r
    rw [inter_union_distrib_left] at many
    have := card_union_le (J ∩ L) (J ∩ R)
    by_cases h : J.card ≤ 3 * (J ∩ L).card
    · exact ⟨L,tl.order,h,by omega⟩
    · exact ⟨R,tr.order,by omega,by omega⟩

variable [Fintype V]

theorem Tree.balanced (t : Tree f k univ) (J : Finset V) (size : 2 ≤ J.card) :
    ∃ D, f D ≤ k ∧ J.card ≤ 3 * (J ∩ D).card ∧ J.card ≤ 3 * (J \ D).card := by
  obtain ⟨D,l,a,b⟩ := t.heavy J size (by rw [inter_univ]; omega)
  have := card_sdiff_add_card_inter J D
  exact ⟨D,l,a,by omega⟩

variable (M : Matrix V V Bit)

/-- The successful marker test for a piece of singleton atoms. The graph on
the markers is the one induced by the chosen exterior basis. The minimizer
is defined by the marker positions alone. Unused vertices have order zero. -/
theorem marker_repair (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (Y : Finset V) (big : 3*k < cutRank M Y) :
    ∃ J A C : Finset V, J ⊆ Yᶜ ∧ J.card = cutRank M Y ∧
      (rectangle M J Y).rank = J.card ∧
      LeastSide (inducedOrder M (Y ∪ J)) Yᶜ A C ∧
      Safe (cutRank M) Y C ∧
      cutRank M (Y ∩ C) ≤ 2 * cutRank M Y / 3 + k ∧
      cutRank M (Y \ C) ≤ 2 * cutRank M Y / 3 + k ∧
      2 * cutRank M Y / 3 + k < cutRank M Y := by
  have swap : (rectangle M Yᶜ Y).rank = cutRank M Y := rectangle_swap M _ _ sym
  obtain ⟨J,out,card,basis⟩ := select_rows M Yᶜ Y (cutRank M Y) swap.ge
  by_cases small : J.card < 2
  · have one : J.card = 1 := by omega
    have ky : 0 < k := by
      by_contra! h
      have kz : k = 0 := by omega
      obtain ⟨v,hv⟩ := card_eq_one.mp one
      have leaf : ∀ X, Tree (cutRank M) k X → v ∈ X → cutRank M {v} ≤ k := by
        intro X t
        induction t with
        | @leaf A ha low =>
          intro vin
          have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr vin)
            (show A.card ≤ ({v} : Finset V).card by simpa using ha)
          exact e.symm ▸ low
        | fork _ _ _ _ il ir =>
          intro vin
          exact (mem_union.mp vin).elim il ir
      have lo := leaf univ tree (mem_univ v)
      have le := rectangle_mono M (Subset.refl J) (show Y ⊆ Jᶜ from
        fun x hx => mem_compl.mpr (fun hm => mem_compl.mp (out hm) hx))
      change (rectangle M J Y).rank ≤ cutRank M J at le
      rw [← hv] at lo
      omega
    omega
  obtain ⟨D,low,left,right⟩ := tree.balanced J (by omega)
  let A := D ∩ Yᶜ
  let g := inducedOrder M (Y ∪ J)
  have hg : Connectivity g := induced_connectivity M _ sym
  have agree : ∀ S ⊆ Y, g S = cutRank M S := fun _ h => marker_agreement M sym out basis h
  have sub : A ⊆ Yᶜ := inter_subset_right
  obtain ⟨C,c,_⟩ := leastSide_exists hg sub
  have safe : Safe (cutRank M) Y C :=
    marker_safe hg c.toMinimum (by simp) (by simpa using agree)
  have ind := basis.trans card.symm
  have lb : cutRank M Y ≤ 3 * g A := by
    have e : J ∩ A = J ∩ D := by
      ext x
      have : x ∈ J → x ∈ Yᶜ := fun h => out h
      simp only [A,mem_inter]; tauto
    have l : (J ∩ A).card ≤ g A := marker_lower M ind sub
    rw [e] at l
    omega
  have rb : cutRank M Y ≤ 3 * g (Yᶜ \ A) := by
    have e : J ∩ (Yᶜ \ A) = J \ D := by
      ext x
      have : x ∈ J → x ∈ Yᶜ := fun h => out h
      simp only [A,mem_inter,mem_sdiff]; tauto
    have l : (J ∩ (Yᶜ \ A)).card ≤ g (Yᶜ \ A) := marker_lower M ind sdiff_subset
    rw [e] at l
    omega
  have eq : g (Yᶜ)ᶜ = cutRank M Y := by rw [compl_compl, agree _ (Subset.refl _)]
  have step := c.toMinimum.drop (k := k) hg (eq.symm ▸ big)
    (D := D) rfl ((induced_le M _ D).trans low) (eq.trans_le lb) (eq.trans_le rb)
  rw [compl_compl, agree _ inter_subset_left, agree _ sdiff_subset,
    agree _ (Subset.refl _)] at step
  exact ⟨J,A,C,out,card,ind,c,safe,step⟩

end Rankwidth
