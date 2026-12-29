module

public import Rankwidth.Pinned
public import Rankwidth.MarkerList

/-! Minimize an arbitrary submodular order on subsets of a specified ground set. Keeping cardinality in the objective picks the least optimum even when the order is asymmetric. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace SFM
variable {f : Finset D → ℕ} {n : ℕ}

def limited (f : Finset D → ℕ) (X Y : Finset D) : ℤ :=
  score f (X ∩ Y)

theorem limited_sub (X : Finset D) (sub : ∀ S U, f (S ∩ U) + f (S ∪ U) ≤ f S + f U) :
    Submodular (limited f X) := by
  intro S U
  have e : X ∩ (S ∩ U) = (X ∩ S) ∩ (X ∩ U) := by ext; simp; tauto
  unfold limited score
  rw [e,inter_union_distrib_left,← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  have ord := Nat.mul_le_mul_left (Fintype.card D+1) (sub (X ∩ S) (X ∩ U))
  rw [mul_add,mul_add] at ord
  have := card_union_add_card_inter (X ∩ S) (X ∩ U)
  omega

theorem limited_bound (X : Finset D) (bd : ∀ S, f S ≤ n) :
    Bounded (limited f X) (cap D n) := by
  intro S
  have := Nat.mul_le_mul_left (Fintype.card D+1) (bd (X ∩ S))
  have := card_le_univ (X ∩ S)
  unfold limited score cap
  rw [mul_add _ n 1,mul_one]
  omega

def LocalSearch (f : Finset D → ℕ) (X : Finset D) (n : ℕ) (Y : Finset D) :=
  ∃ L Z, Rounds (limited f X) (scale D (cap D n)) (budget D (cap D n)) 0 L ∧
    Z ∈ L ∧ (∀ U ∈ L, limited f X Z ≤ limited f X U) ∧ Y = X ∩ Z

theorem local_search (X : Finset D) (sub : ∀ S U, f (S ∩ U) + f (S ∪ U) ≤ f S + f U)
    (bd : ∀ S, f S ≤ n) : ∃ Y, LocalSearch f X n Y ∧ LeastTest f X Y := by
  obtain ⟨L,Z,run,_,m,best,h⟩ := minimize (limited_sub X sub) (limited_bound X bd)
    (by unfold cap; positivity)
  have cmp (U) (u : U ⊆ X) : score f (X ∩ Z) ≤ score f U := by
    simpa only [limited,inter_eq_right.mpr u,Nat.cast_le] using h U
  have opt (U) (u : U ⊆ X) := score_order (cmp U u)
  refine ⟨X ∩ Z,⟨L,Z,run,m,best,rfl⟩,inter_subset_left,opt,?_⟩
  intro U u le
  have v := sub (X ∩ Z) U
  have t := opt _ (union_subset (inter_subset_left (s₂ := Z)) u)
  have b : X ∩ Z ∩ U ⊆ X := inter_subset_left.trans inter_subset_left
  have p := cmp _ b
  have eq : f (X ∩ Z ∩ U) = f (X ∩ Z) := by have := opt _ b; omega
  unfold score at p
  rw [eq] at p
  exact (eq_of_subset_of_card_le inter_subset_left (Nat.le_of_add_le_add_left p)).ge.trans
    inter_subset_right

end SFM

namespace MarkerOrder
variable {q : ℕ}

theorem search (i : Index G (expand a X) q) (w : Code q) :
    ∃ Y, SFM.LocalSearch (cost i w) X (Fintype.card V + q) Y ∧ LeastTest (cost i w) X Y := by
  apply SFM.local_search
  · intro S U
    have e : region a X w (S ∩ U) = region a X w S ∩ region a X w U := by
      ext z; cases z <;> simp [region]
    have d : region a X w (S ∪ U) = region a X w S ∪ region a X w U := by
      ext z; cases z <;> simp [region]
    unfold cost
    rw [e,d]
    exact cutRank_submod ..
  intro S
  unfold cost cutRank
  apply (rectangle _ _ _).rank_le_card_height.trans
  rw [Fintype.card_coe]
  apply (card_le_univ _).trans
  simp only [Domain,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  exact Nat.add_le_add_right (card_le_univ _) _

end MarkerOrder

end Rankwidth
end
