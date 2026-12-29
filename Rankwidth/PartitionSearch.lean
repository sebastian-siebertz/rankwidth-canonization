module

public import Rankwidth.OptimalWalk

/-! Local operations for a common partition. Count each basis and each word for the hyperplanes, and prefix queries when maximum proper sides are needed. A marker search uses one minimization per code at a basis. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open Bank MarkerOrder

theorem rank_cap {i : ℕ} (u : i ≤ 7272000*k^2)
    (h : scale k n ≤ b) : 2^i ≤ b :=
  ((Nat.pow_le_pow_right (by decide) u).trans
    (Nat.le_mul_of_pos_right _ (show 0 < (n+1)^2 by positivity))).trans h

def MarkerBudget (G : Graph V C) (a : V → D) (k b : ℕ) :=
  ∀ S : Finset D, let q := cutRank G.edge (expand a S)
    q ≤ 550*k →
    Nat.card (Index G (expand a S) q) * 2^(2*q^2+q) ≤ b ∧
    ∀ i : Index G (expand a S) q, ∃ B : Code q → Finset D,
      (∀ w, SFM.LocalSearch (cost i w) S (Fintype.card V+q) (B w)) ∧
      generated i B = markerFamily G.edge a S ∧
      readList i B = sequence i ∧ Fintype.card (Code q) = 2^(2*q^2+q)

theorem markers (G : Graph V C) (a : V → D)
    (h : scale k (Fintype.card V) ≤ b) : MarkerBudget G a k b := by
  intro S q low
  refine ⟨?_,fun i => MarkerOrder.build rfl i⟩
  apply (Nat.mul_le_mul_right _ (index_bound _ _)).trans
  rw [← pow_add]
  apply rank_cap _ h
  change q^2 + (2*q^2+q) ≤ _
  nlinarith [Nat.pow_le_pow_left low 2,Nat.le_mul_self k]

def NodeSearch (G : Graph V C) (a : V → D) (S : Finset D) (k b : ℕ) :=
  let q := cutRank G.edge (expand a S)
  q ≤ 3*k →
    Nat.card (Index G (expand a S) q) * 2^q ≤ b ∧
    (flatTests G.edge a S = ∅ →
      ∃ r, Enumerate (fun A x => x ∈ A) (largestSides (cutRank G.edge ∘ expand a) S) r ∧ r ≤ b^5) ∧
    (¬ useCover G a S → (testOrders G a S).card ≤ orderCount k ∧
      ∀ P ∈ testOrders G a S, P.length ≤ testsPer k)

theorem node_search (s : Fits k (Fintype.card V) b)
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {T : Terminal (cutRank G.edge ∘ expand a) k j} (ok : T.Suitable X)
    (big : 6*k ≤ X.card) : NodeSearch G a X k b := by
  unfold NodeSearch
  intro q low
  refine ⟨?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (index_bound _ _)).trans
    rw [← pow_add]
    apply s.exp
    change q^2 + q ≤ _
    nlinarith [Nat.pow_le_pow_left low 2,Nat.le_mul_self k]
  · intro empty
    have sz := Fintype.card_le_of_surjective a surj
    apply side_walk s sz
    apply le_trans _ ((card_le_univ X).trans (sz.trans (Nat.le_of_succ_le s.size)))
    rcases suitable_step T tree surj moves live s.pos big ok low with h|h
    · exact h.2.bounded
    have few := le_of_not_gt (fun z => h.1 ⟨empty,z⟩)
    have := s.pos
    omega
  · intro no
    obtain ⟨v,u,_⟩ := order_budget tree surj moves live s.pos big ok low no
    exact ⟨v,u⟩

end High

end Rankwidth
end
