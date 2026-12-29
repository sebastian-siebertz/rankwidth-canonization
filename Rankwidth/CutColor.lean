module

public import Rankwidth.CutMerge
public import Rankwidth.Tree

/-! An uncompressed node counts every coloring of its atoms once. On disjoint atom sets these colorings are in bijection with pairs of child colorings. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Batch
variable {D : Type} [DecidableEq D] {a : V → D} {L H : Finset D}

def raw (a : V → D) (L : Finset D) : Batch V where
  Index := Finset D
  ids := L.powerset
  showPair U := (expand a U,expand a (L \ U))
  weight _ := 1

omit [DecidableEq V] in
theorem raw_within (a : V → D) (L : Finset D) : (raw a L).Within (expand a L) := by
  intro i m
  change Finset D at i
  have sub : i ⊆ L := mem_powerset.mp m
  exact ⟨fun _ h => mem_expand.mpr (sub (mem_expand.mp h)),
    fun _ h => mem_expand.mpr (mem_sdiff.mp (mem_expand.mp h)).1⟩

omit [DecidableEq V] in
theorem raw_size (a : V → D) (small : L.card ≤ 1) : (raw a L).ids.card ≤ 2 := by
  change L.powerset.card ≤ 2
  rw [card_powerset]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (by decide)

theorem spread_union (a : V → D) (L H : Finset D) :
    expand a (L ∪ H) = expand a L ∪ expand a H := by ext; simp [mem_expand]

omit [DecidableEq V] in
theorem spread_disjoint (a : V → D) (d : Disjoint L H) :
    Disjoint (expand a L) (expand a H) :=
  disjoint_left.mpr fun _ l r => disjoint_left.mp d (mem_expand.mp l) (mem_expand.mp r)

theorem raw_join (M : Matrix V V Bit) (a : V → D) (d : Disjoint L H) (b : ℕ) :
    Agrees M (expand a (L ∪ H)) b ((raw a L).join (raw a H)) (raw a (L ∪ H)) := by
  intro R _ S _ j _
  simp only [count,join,raw]
  have back (U W : Finset D) (u : U ⊆ L) (v : W ⊆ H) :
      ((U ∪ W) ∩ L,(U ∪ W) ∩ H) = (U,W) := by
    have l := disjoint_left.mp d
    congr 1 <;> ext x <;> simp only [mem_union,mem_inter] <;> grind
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · intro z h
    obtain ⟨u,v⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp u) (mem_powerset.mp v))
  · rintro ⟨U,W⟩ m ⟨P,Q⟩ n eq
    obtain ⟨u,v⟩ := mem_product.mp m
    obtain ⟨p,q⟩ := mem_product.mp n
    change U ∪ W = P ∪ Q at eq
    rw [← back U W (mem_powerset.mp u) (mem_powerset.mp v),eq,
      back P Q (mem_powerset.mp p) (mem_powerset.mp q)]
  · intro U h
    refine ⟨(U ∩ L,U ∩ H),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr (mem_powerset.mp h))
  · rintro ⟨U,W⟩ m
    obtain ⟨u,v⟩ := mem_product.mp m
    have low := mem_powerset.mp u
    have high := mem_powerset.mp v
    have diff : (L ∪ H) \ (U ∪ W) = (L \ U) ∪ (H \ W) := by
      have l := disjoint_left.mp d
      ext x
      simp only [mem_union,mem_sdiff]
      grind
    simp only [diff,spread_union,one_mul]

end Batch

end Rankwidth.CutDP
end
