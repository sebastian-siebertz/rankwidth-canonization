module

public import Rankwidth.Tangles

/-! Section 7.2. The comparison set is used only in the proof. Neither
the algorithm nor the family of alternatives uses its arbitrary choices. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Tangle
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ} {j : ℕ}
  (t : Tangle f j)

def MinBound (A : Finset V) (l : ℕ) :=
  ∀ S, t.small S → A ⊆ S → l ≤ f S

variable (h : Connectivity f)
include h

theorem maximal_container {A : Finset V} (container : ∃ U, t.small U ∧ A ⊆ U) :
    ∃ B, t.small B ∧ A ⊆ B ∧ ∀ x ∉ B, t.MinBound (insert x A) (f B + 1) := by
  classical
  let F := univ.filter (fun S => t.small S ∧ A ⊆ S)
  have mem (S) : S ∈ F ↔ t.small S ∧ A ⊆ S := by simp [F]
  obtain ⟨U,u⟩ := container
  obtain ⟨Y,y,lo⟩ := F.exists_min_image f ⟨U,(mem _).mpr u⟩
  let P := F.filter fun S => f S = f Y
  obtain ⟨B,b,hi⟩ := P.exists_max_image card ⟨Y,mem_filter.mpr ⟨y,rfl⟩⟩
  obtain ⟨m,e⟩ := mem_filter.mp b
  obtain ⟨s,a⟩ := (mem B).mp m
  refine ⟨B,s,a,?_⟩
  intro x out S sm sub
  by_contra! lower
  have inside := (subset_insert x A).trans sub
  have l := t.low _ s
  have cap : f Y ≤ f (B ∩ S) := by
    by_cases small : f (B ∩ S) ≤ j
    · exact lo _ ((mem _).mpr ⟨t.down s small inter_subset_left,subset_inter a inside⟩)
    · omega
  have := h.submod B S
  have ok := (mem (B ∪ S)).mpr ⟨t.cover s sm (by omega) (Subset.refl _),a.trans subset_union_left⟩
  have := lo _ ok
  have best := hi _ (mem_filter.mpr ⟨ok,by omega⟩)
  have eq := eq_of_subset_of_card_le subset_union_left best
  exact out (union_eq_left.mp eq.symm (sub (mem_insert_self ..)))

theorem comparison_tree (X : Finset V) (miss : ∀ S T, t.small S → t.small T → ¬ X ⊆ S ∪ T)
    (d : ℕ) (A B : Finset V) (i l : ℕ) (left : t.MinBound A i) (right : t.MinBound B l)
    (fuel : 2*j+1 ≤ i+l+d) :
    ∃ H ⊆ X, H.card + 1 ≤ 2^d ∧
      ∀ S T, t.small S → t.small T → A ⊆ S → B ⊆ T → ¬ H ⊆ S ∪ T := by
  induction d generalizing A B i l with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    intro S T s u a b
    have := left S s a
    have := right T u b
    have := t.low S s
    have := t.low T u
    omega
  | succ d ih =>
    by_cases a : ∃ S, t.small S ∧ A ⊆ S
    · by_cases b : ∃ T, t.small T ∧ B ⊆ T
      · obtain ⟨S,s,sa,up⟩ := t.maximal_container h a
        obtain ⟨T,u,tb,vp⟩ := t.maximal_container h b
        obtain ⟨x,hx,out⟩ := not_subset.mp (miss S T s u)
        have := left S s sa
        have := right T u tb
        obtain ⟨H,m,hc,hl⟩ := ih _ _ _ _ (up x (fun z => out (mem_union_left _ z))) right
          (by omega)
        obtain ⟨K,n,kc,kr⟩ := ih _ _ _ _ left (vp x (fun z => out (mem_union_right _ z)))
          (by omega)
        refine ⟨insert x (H ∪ K),insert_subset hx (union_subset m n),?_,?_⟩
        · rw [pow_succ]
          have := card_union_le H K
          have := card_insert_le x (H ∪ K)
          omega
        · intro U W hu hw l' r' cover
          rcases mem_union.mp (cover (mem_insert_self ..)) with a' | b'
          · exact hl U W hu hw (insert_subset a' l') r' (fun _ z =>
              cover (mem_insert_of_mem (mem_union_left _ z)))
          · exact kr U W hu hw l' (insert_subset b' r') (fun _ z =>
              cover (mem_insert_of_mem (mem_union_right _ z)))
      · exact ⟨∅,empty_subset _,by simp; exact Nat.one_le_pow _ _ (by decide),
          fun _ T _ u _ e => False.elim (b ⟨T,u,e⟩)⟩
    · exact ⟨∅,empty_subset _,by simp; exact Nat.one_le_pow _ _ (by decide),
        fun S _ s _ e => False.elim (a ⟨S,s,e⟩)⟩

theorem comparison (X : Finset V) (miss : ∀ S T, t.small S → t.small T → ¬ X ⊆ S ∪ T) :
    ∃ H ⊆ X, H.card ≤ 4^(j+1) ∧ ∀ S T, t.small S → t.small T → ¬ H ⊆ S ∪ T := by
  have z : t.MinBound ∅ 0 := fun _ _ _ => Nat.zero_le _
  obtain ⟨H,m,size,ok⟩ := t.comparison_tree h X miss (2*(j+1)) ∅ ∅ 0 0 z z (by omega)
  rw [pow_mul] at size
  exact ⟨H,m,(Nat.le_succ _).trans size,fun S T s u => ok S T s u (empty_subset _) (empty_subset _)⟩

end Rankwidth.Tangle
end
