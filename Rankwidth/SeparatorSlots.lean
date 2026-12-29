module

public import Rankwidth.TangleDual
public import Rankwidth.TangleNumber

/-! Every low cut minimizes the order subject to two short lists of prescribed atoms. The minimum separators for one pair form a lattice. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

theorem Connectivity.support (h : Connectivity f) (X : Finset V) (n : ℕ) (bd : n ≤ f X) :
    ∃ P ⊆ X, P.card ≤ n ∧ ∀ S, P ⊆ S → S ⊆ X → n ≤ f S := by
  classical
  induction n with
  | zero => exact ⟨∅,empty_subset _,le_rfl,fun _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨P,p,c,old⟩ := ih (by omega)
    let L := univ.filter fun S => P ⊆ S ∧ S ⊆ X ∧ f S = n
    by_cases ne : L.Nonempty
    swap
    · refine ⟨P,p,c.trans (Nat.le_succ _),?_⟩
      intro S q sub
      have := old _ q sub
      by_contra! less
      exact ne ⟨S,mem_filter.mpr ⟨mem_univ _,q,sub,by omega⟩⟩
    have top : ∃ T, P ⊆ T ∧ T ⊂ X ∧ ∀ S ∈ L, S ⊆ T := by
      · obtain ⟨T,m,maxi⟩ := exists_max_image L card ne
        obtain ⟨a,b,t⟩ := (mem_filter.mp m).2
        refine ⟨T,a,⟨b,fun y => (by have := Subset.antisymm b y; subst T; omega)⟩,?_⟩
        intro S s
        obtain ⟨i,o,e⟩ := (mem_filter.mp s).2
        have u := union_subset b o
        have l := a.trans (subset_union_left (s₂ := S))
        have := h.submod T S
        have := old _ (subset_inter a i) (inter_subset_left.trans b)
        have := old _ l u
        have le := maxi _ (mem_filter.mpr ⟨mem_univ _,l,u,by omega⟩)
        exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left le).ge
    obtain ⟨T,s,proper,all⟩ := top
    obtain ⟨x,m,out⟩ := not_subset.mp proper.2
    refine ⟨insert x P,insert_subset m p,(card_insert_le x P).trans (Nat.succ_le_succ c),?_⟩
    intro S inc sub
    obtain ⟨hit,q⟩ := insert_subset_iff.mp inc
    have := old _ q sub
    by_contra! less
    exact out (all S (mem_filter.mpr ⟨mem_univ _,q,sub,by omega⟩) hit)


theorem Connectivity.slot (h : Connectivity f) (X : Finset V) :
    ∃ P Q : Finset V, P.card ≤ f X ∧ Q.card ≤ f X ∧ Minimum f (P ∪ Q) P X := by
  obtain ⟨P,p,lp,left⟩ := h.support X _ le_rfl
  obtain ⟨Q,q,lq,right⟩ := h.support Xᶜ (f X) (h.symm X).ge
  refine ⟨P,Q,lp,lq,⟨?_,?_⟩⟩
  · ext x
    have := @p x
    have out := @q x
    simp only [mem_inter,mem_union,mem_compl] at out ⊢
    tauto
  intro Y e
  have one : P ⊆ X ∩ Y := subset_inter p (by exact e ▸ (show Y ∩ (P ∪ Q) ⊆ Y from inter_subset_left))
  have two : Q ⊆ (X ∪ Y)ᶜ := by
    intro x m
    have n := mem_compl.mp (q m)
    have z : x ∉ Y := fun v => n (p (e ▸ (mem_inter.mpr ⟨v,mem_union_right P m⟩ :
      x ∈ Y ∩ (P ∪ Q))))
    simp [n,z]
  have := left _ one inter_subset_left
  have ge := right _ two (compl_subset_compl.mpr subset_union_left)
  rw [h.symm] at ge
  have := h.submod X Y
  omega

theorem Minimum.join {J : Finset V} (h : Connectivity f) (l : Minimum f J A X)
    (r : Minimum f J A Y) : Minimum f J A (X ∪ Y) := by
  refine ⟨by rw [union_inter_distrib_right,l.prescribed,r.prescribed,union_self],?_⟩
  intro T ok
  have := (l.meet h r).optimal X l.prescribed
  have := l.optimal _ (l.meet h r).prescribed
  have := r.optimal T ok
  have := h.submod X Y
  omega

end Rankwidth
end
