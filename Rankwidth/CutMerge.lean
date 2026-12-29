module

public import Rankwidth.CutGroup

/-! Products of the child counts count all combinations. Apply correctness in the left child with the right child fixed, and then reverse their roles. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Batch
variable {T U W Z : Batch V} {Y : Finset V}

def join (T U : Batch V) : Batch V where
  Index := T.Index × U.Index
  ids := T.ids ×ˢ U.ids
  showPair z := ((T.showPair z.1).1 ∪ (U.showPair z.2).1,(T.showPair z.1).2 ∪ (U.showPair z.2).2)
  weight z := T.weight z.1 * U.weight z.2

omit [Fintype V] in
theorem Within.join (left : T.Within X) (right : U.Within Y) : (T.join U).Within (X ∪ Y) := by
  rintro ⟨i,j⟩ h
  obtain ⟨l,r⟩ := mem_product.mp h
  exact ⟨union_subset_union (left i l).1 (right j r).1,
    union_subset_union (left i l).2 (right j r).2⟩

omit [Fintype V] in
theorem join_size (T U : Batch V) :
    (T.join U).ids.card = T.ids.card * U.ids.card := card_product ..

omit [Fintype V] in
theorem count_join (T U : Batch V) (M : Matrix V V Bit) (R S : Finset V) (j : ℕ) :
    (T.join U).count M R S j =
      ∑ i ∈ T.ids, T.weight i * U.count M ((T.showPair i).1 ∪ R) ((T.showPair i).2 ∪ S) j := by
  unfold count
  simp only [join,sum_product,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  unfold score
  rw [union_comm (T.showPair i).1 (U.showPair y).1,union_comm (T.showPair i).2 (U.showPair y).2,
    union_assoc,union_assoc]

omit [Fintype V] in
theorem count_comm (T U : Batch V) (M : Matrix V V Bit) (R S : Finset V) (j : ℕ) :
    (T.join U).count M R S j = (U.join T).count M R S j := by
  simp only [count,join,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  rw [mul_comm (T.weight i),union_comm (T.showPair i).1,union_comm (T.showPair i).2]

theorem Agrees.right (d : Disjoint X Y) (l : T.Within X) (h : Agrees M Y b U W) :
    Agrees M (X ∪ Y) b (T.join U) (T.join W) := by
  intro R r S s j bd
  rw [count_join,count_join]
  apply sum_congr rfl
  intro i m
  have far : X ⊆ Yᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp d h)
  have out : (X ∪ Y)ᶜ ⊆ Yᶜ := fun _ h =>
    mem_compl.mpr (fun f => mem_compl.mp h (mem_union_right X f))
  rw [h _ (union_subset ((l i m).1.trans far) (r.trans out)) _
    (union_subset ((l i m).2.trans far) (s.trans out)) j bd]

theorem Agrees.join (d : Disjoint X Y) (l : T.Within X) (r : Z.Within Y)
    (a : Agrees M X b T U) (g : Agrees M Y b W Z) :
    Agrees M (X ∪ Y) b (T.join W) (U.join Z) := by
  apply (g.right d l).trans
  rw [union_comm]
  intro R h S m j bd
  rw [count_comm T Z,count_comm U Z]
  exact a.right d.symm r R h S m j bd

end Batch

end Rankwidth.CutDP
end
