module

public import Rankwidth.Pinned
public import Rankwidth.SlotSteps

/-! Find the greatest candidate for an update by taking the complement of a least side. Its order must also equal the unrestricted optimum. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open SFM
variable {J L : Finset V} {n : ℕ}

theorem flip (s : A ⊆ J) (t : A ⊆ L) (X : Finset V) :
    Xᶜ ∩ (J ∪ Lᶜ) = (J ∪ Lᶜ) \ A ↔ X ∩ J = A ∧ X ⊆ L := by
  constructor
  · intro eq
    have test (v : V) := Finset.ext_iff.mp eq v
    simp only [mem_sdiff,mem_inter,mem_union,mem_compl] at test
    constructor
    · ext v
      rw [mem_inter]
      specialize test v
      have := @s v
      tauto
    intro v m
    specialize test v
    have := @t v
    tauto
  rintro ⟨eq,inc⟩
  subst A
  ext i
  have := @inc i
  simp only [mem_inter,mem_sdiff,mem_union,mem_compl]
  tauto

theorem greatest_search {i : Key V j} (h : Connectivity f) (bd : ∀ S, f S ≤ n)
    (sub : i.val.1 ⊆ L) (run : Search f (i.val.1 ∪ i.val.2) i.val.1 n X)
    (neg : Search f ((i.val.1 ∪ i.val.2) ∪ Lᶜ) (((i.val.1 ∪ i.val.2) ∪ Lᶜ) \ i.val.1) n Y) :
    ((∃ Z, Member f i Z ∧ Z ⊆ L) ↔ f Y = f X ∧ f X ≤ j) ∧
      (f Y = f X → f X ≤ j → Greatest f i L Yᶜ) := by
  have best := run.least h bd subset_union_left
  have top := neg.least h bd sdiff_subset
  have eq := (flip (J := i.val.1 ∪ i.val.2) subset_union_left sub Yᶜ).mp
    (by rw [compl_compl]; exact top.prescribed)
  have lower := best.optimal _ eq.1
  rw [h.symm] at lower
  have get (Z : Finset V) (m : Member f i Z) (inc : Z ⊆ L) :
      Minimum f ((i.val.1 ∪ i.val.2) ∪ Lᶜ) (((i.val.1 ∪ i.val.2) ∪ Lᶜ) \ i.val.1) Zᶜ := by
    refine ⟨(flip subset_union_left sub Z).mpr ⟨m.1.prescribed,inc⟩,?_⟩
    intro T ok
    rw [h.symm]
    exact (m.1.optimal _ eq.1).trans ((h.symm _).le.trans (top.optimal T ok))
  have win (e : f Y = f X) (low : f X ≤ j) : Greatest f i L Yᶜ := by
    refine ⟨⟨⟨eq.1,?_⟩,?_⟩,eq.2,?_⟩
    · intro Z ok
      rw [h.symm,e]
      exact best.optimal _ ok
    · rwa [h.symm,e]
    intro Z m inc
    exact (compl_subset_compl.mp (by rw [compl_compl]; exact top.least _ (get Z m inc)))
  refine ⟨⟨?_,fun u => ⟨_,(win u.1 u.2).1,(win u.1 u.2).2.1⟩⟩,win⟩
  rintro ⟨Z,m,inc⟩
  have le := top.optimal _ (get Z m inc).prescribed
  rw [h.symm] at le
  have := m.1.optimal _ best.prescribed
  have := m.2
  omega

end Slots

end Rankwidth
end
