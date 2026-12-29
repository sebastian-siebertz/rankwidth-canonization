module

public import Rankwidth.JointGroup

/-! Child coefficients multiply because the choices on the two disjoint sets of atoms are independent once the child states have been fixed. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {T U W Z : Bag I V K} {j : I → ℕ}

def join (T U : Bag I V K) : Bag I V K where
  Index := T.Index × U.Index
  ids := T.ids ×ˢ U.ids
  states z := glue (T.states z.1) (U.states z.2)
  weight z := T.weight z.1 * U.weight z.2

omit [Fintype V] [Fintype I] [CommSemiring K] in
theorem Fits.glue {p q : State I V} (l : Fits X p) (r : Fits Y q) : Fits (X ∪ Y) (glue p q) :=
  fun i => ⟨union_subset_union (l i).1 (r i).1,union_subset_union (l i).2 (r i).2⟩

omit [Fintype V] [Fintype I] in
theorem Within.join (left : Within T X) (right : Within U Y) : Within (join T U) (X ∪ Y) := by
  rintro ⟨i,j⟩ h
  obtain ⟨l,r⟩ := mem_product.mp h
  exact (left i l).glue (right j r)

omit [Fintype V] [Fintype I] in
theorem join_size (T U : Bag I V K) : (join T U).ids.card = T.ids.card * U.ids.card := card_product ..

omit [Fintype V] [Fintype I] in
theorem glue_comm (p q : State I V) : glue p q = glue q p := by
  funext t
  exact Prod.ext (union_comm ..) (union_comm ..)

omit [Fintype V] [Fintype I] in
theorem glue_assoc (p q r : State I V) : glue (glue p q) r = glue p (glue q r) := by
  funext t
  exact Prod.ext (union_assoc ..) (union_assoc ..)

omit [Fintype V] in
theorem count_join (T U : Bag I V K) (M : Matrix V V Bit) (r : State I V) (j : I → ℕ) :
    count (join T U) M r j =
      ∑ i ∈ T.ids, T.weight i * count U M (glue (T.states i) r) j := by
  simp only [count,join,sum_product,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  rw [test,test,glue_comm (T.states i) (U.states y),glue_assoc,mul_ite,mul_zero]

omit [Fintype V] in
theorem count_comm (T U : Bag I V K) (M : Matrix V V Bit) (r : State I V) (j : I → ℕ) :
    count (join T U) M r j = count (join U T) M r j := by
  simp only [count,join,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  rw [mul_comm (T.weight i),glue_comm (T.states i)]

theorem Agrees.right (d : Disjoint X Y) (l : Within T X) (h : Agrees M Y b U W) :
    Agrees M (X ∪ Y) b (join T U) (join T W) := by
  intro r s j bd
  rw [count_join,count_join]
  apply sum_congr rfl
  intro i m
  have far : X ⊆ Yᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp d h)
  have out : (X ∪ Y)ᶜ ⊆ Yᶜ := fun _ h =>
    mem_compl.mpr (fun f => mem_compl.mp h (mem_union_right X f))
  have ok : Fits Yᶜ (glue (T.states i) r) := fun t =>
    ⟨union_subset ((l i m t).1.trans far) ((s t).1.trans out),
      union_subset ((l i m t).2.trans far) ((s t).2.trans out)⟩
  rw [h _ ok j bd]

theorem Agrees.join (d : Disjoint X Y) (l : Within T X) (r : Within Z Y)
    (a : Agrees M X b T U) (g : Agrees M Y b W Z) :
    Agrees M (X ∪ Y) b (join T W) (join U Z) := by
  apply (g.right d l).trans
  rw [union_comm]
  intro R h j bd
  rw [count_comm T Z,count_comm U Z]
  exact a.right d.symm r R h j bd

end Joint

end Rankwidth.CutDP
end
