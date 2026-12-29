module

public import Rankwidth.JointMerge

/-! One membership pattern at an atom is the set of cuts that contain it. Multiplying the local coefficients lets us impose arbitrary restrictions on these patterns. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {D : Type} [DecidableEq D] [DecidableEq I] {a : V → D} {L H : Finset D}
  {cost : D → Finset I → K}

def pattern (U : I → Finset D) (x : D) : Finset I := univ.filter fun t => x ∈ U t

def choices (I : Type) [Fintype I] [DecidableEq I] (L : Finset D) :=
  Fintype.piFinset (fun _ : I => L.powerset)

omit [DecidableEq D] in
theorem choice_iff {U : I → Finset D} : U ∈ choices I L ↔ ∀ t, U t ⊆ L := by
  simp [choices]

def raw (a : V → D) (cost : D → Finset I → K) (L : Finset D) : Bag I V K where
  Index := I → Finset D
  ids := choices I L
  states U t := (expand a (U t),expand a (L \ U t))
  weight U := ∏ x ∈ L, cost x (pattern U x)

omit [DecidableEq V] in
theorem raw_within (a : V → D) (cost : D → Finset I → K) (L : Finset D) :
    Within (raw a cost L) (expand a L) := by
  intro i m t
  change I → Finset D at i
  have sub : i t ⊆ L := choice_iff.mp m t
  exact ⟨fun _ h => mem_expand.mpr (sub (mem_expand.mp h)),
    fun _ h => mem_expand.mpr (mem_sdiff.mp (mem_expand.mp h)).1⟩

omit [DecidableEq V] in
theorem raw_size (a : V → D) (cost : D → Finset I → K) (small : L.card ≤ 1) :
    (raw a cost L).ids.card ≤ 2^Fintype.card I := by
  simp only [raw,choices,Fintype.card_piFinset,card_powerset,prod_const,card_univ]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (by decide)) _

omit [DecidableEq I] in
theorem combine_one (a : V → D) (d : Disjoint L H) {P Q : Finset D} (p : P ⊆ L) (q : Q ⊆ H) :
    (expand a P ∪ expand a Q,expand a (L \ P) ∪ expand a (H \ Q)) =
    (expand a (P ∪ Q),expand a ((L ∪ H) \ (P ∪ Q))) := by
  have l := disjoint_left.mp d
  have diff : (L ∪ H) \ (P ∪ Q) = (L \ P) ∪ (H \ Q) := by
    ext x
    simp only [mem_union,mem_sdiff]
    grind
  rw [diff,Batch.spread_union,Batch.spread_union]

omit [Fintype I] [DecidableEq I] in
theorem recover (d : Disjoint L H) {P Q : I → Finset D}
    (p : ∀ t, P t ⊆ L) (q : ∀ t, Q t ⊆ H) :
    ((fun t => (P t ∪ Q t) ∩ L),(fun t => (P t ∪ Q t) ∩ H)) = (P,Q) := by
  have l := disjoint_left.mp d
  congr 1 <;> funext t <;> ext x <;> simp only [mem_union,mem_inter] <;> grind

omit [DecidableEq I] in
theorem glue_weight (cost : D → Finset I → K) (d : Disjoint L H) {P Q : I → Finset D}
    (p : ∀ t, P t ⊆ L) (q : ∀ t, Q t ⊆ H) :
    (∏ x ∈ L, cost x (pattern P x)) * (∏ x ∈ H, cost x (pattern Q x)) =
    ∏ x ∈ L ∪ H, cost x (pattern (fun t => P t ∪ Q t) x) := by
  have l := disjoint_left.mp d
  rw [prod_union d]
  congr 1 <;> apply prod_congr rfl <;> intro x h <;> apply congrArg (cost x) <;>
    ext t <;> simp [pattern] <;> grind

theorem raw_join (M : Matrix V V Bit) (a : V → D) (cost : D → Finset I → K)
    (d : Disjoint L H) (b : ℕ) :
    Agrees M (expand a (L ∪ H)) b (join (raw a cost L) (raw a cost H)) (raw a cost (L ∪ H)) := by
  intro r _ j _
  simp only [count,join,raw]
  apply sum_bij (fun z _ t => z.1 t ∪ z.2 t)
  · intro z h
    obtain ⟨u,v⟩ := mem_product.mp h
    exact choice_iff.mpr fun t => union_subset_union (choice_iff.mp u t) (choice_iff.mp v t)
  · rintro ⟨U,W⟩ m ⟨P,Q⟩ n eq
    obtain ⟨u,v⟩ := mem_product.mp m
    obtain ⟨p,q⟩ := mem_product.mp n
    let split (Z : I → Finset D) := (fun t => Z t ∩ L,fun t => Z t ∩ H)
    exact (recover d (choice_iff.mp u) (choice_iff.mp v)).symm.trans
      ((congrArg split eq).trans (recover d (choice_iff.mp p) (choice_iff.mp q)))
  · intro U h
    refine ⟨(fun t => U t ∩ L,fun t => U t ∩ H),mem_product.mpr ⟨choice_iff.mpr
      (fun _ => inter_subset_right),choice_iff.mpr (fun _ => inter_subset_right)⟩,?_⟩
    funext t
    exact (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr (choice_iff.mp h t))
  · rintro ⟨U,W⟩ m
    obtain ⟨u,v⟩ := mem_product.mp m
    have low := choice_iff.mp u
    have high := choice_iff.mp v
    exact congrArg₂ (fun p c => test M p r j c) (funext fun t => combine_one a d (low t) (high t))
      (glue_weight cost d low high)

end Joint

end Rankwidth.CutDP
end
