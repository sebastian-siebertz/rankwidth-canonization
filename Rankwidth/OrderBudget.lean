module

public import Rankwidth.SeriesCost

/-! Uniform bounds for the ordinary sweeps. Small inputs permit all permutations. Larger inputs use bases or the at most six tied tests. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

def orderCount (k : ℕ) := 2^(36*k^2)
def testsPer (k : ℕ) := 2^(6*k)
def markerSteps (b : ℕ) := overhead (2^(b^2)) (2^(2*b^2+b))
def sweepSteps (k n : ℕ) :=
  1+orderCount k*(1+n*(orderCount k*(testsPer k*(1+550*k*markerSteps (550*k)))))

omit [Fintype D] in
theorem short_orders (le : J.card ≤ 6*k) :
    (allOrders J).card ≤ orderCount k ∧ ∀ P ∈ allOrders J, P.length ≤ testsPer k := by
  constructor
  · apply (List.toFinset_card_le _).trans
    rw [List.length_permutations,length_toList]
    apply (Nat.factorial_le le).trans
    apply (Nat.factorial_le_pow _).trans
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := 6*k)).le _).trans
    rw [← pow_mul,orderCount,show 6*k*(6*k) = 36*k^2 by ring]
  intro P m
  obtain ⟨nd,full⟩ := mem_allOrders.mp m
  rw [← List.toFinset_card_of_nodup nd,full]
  exact le.trans Nat.lt_two_pow_self.le

theorem order_budget {T : Terminal (cutRank G.edge ∘ expand a) k j}
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (pos : 1 ≤ k) (size : 6*k ≤ X.card) (ok : T.Suitable X)
    (low : cutRank G.edge (expand a X) ≤ 3*k) (no : ¬ useCover G a X) :
    (testOrders G a X).card ≤ orderCount k ∧
      (∀ P ∈ testOrders G a X, P.length ≤ testsPer k) ∧
      ∀ P ∈ testsOf G a X, 3*k + cutRank G.edge (expand a P) ≤ 550*k := by
  classical
  have rounded := Weight.uniform_cut tree (cutRank_connectivity G.edge G.sym) surj
    moves live pos size
  have div := division G.edge a G.sym T pos size ok rounded
  unfold testsOf testOrders
  rcases div with flat | ⟨none,_⟩
  · rw [ite_eq_left flat.many,ite_eq_left flat.many]
    refine ⟨(flatOrders_bound rfl).trans ?_,?_,?_⟩
    · exact Nat.pow_le_pow_right (by decide)
        ((Nat.pow_le_pow_left low 2).trans (by nlinarith))
    · intro P m
      obtain ⟨i,rfl⟩ := (mem_flatOrders _).mp m
      unfold flatOrder
      apply (List.length_filter_le ..).trans
      rw [List.length_map,length_toList]
      apply (card_le_card (erase_subset ..)).trans
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro P m
    have le := (flat.proper P m).2.2
    simp only [Function.comp_apply] at le
    omega
  have ne : ¬ (flatTests G.edge a X).Nonempty := by simp [none]
  rw [ite_eq_right ne,ite_eq_right ne]
  have few : (largestSides (cutRank G.edge ∘ expand a) X).card ≤ 6 :=
    le_of_not_gt (fun z => no ⟨none,z⟩)
  have pair := short_orders (k := k) (few.trans (by omega))
  refine ⟨pair.1,pair.2,?_⟩
  intro P m
  have le := ((mem_largest P).mp m).2.1
  simp only [Function.comp_apply] at le
  omega

end Bank

end Rankwidth
end
