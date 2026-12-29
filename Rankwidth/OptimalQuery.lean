module

public import Rankwidth.WeightQuery

public import Mathlib.Algebra.Tropical.Basic

/-! Use min-plus arithmetic for the coefficients of the weight table. A finite threshold is attained exactly when a pattern-respecting tuple with the specified orders and total mass attains it. -/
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

variable [Fintype D] {j : I → ℕ}
open Classical

open MinTropical

variable {R : Type} [LinearOrderedAddCommMonoidWithTop R] {E : Type} [AddCommMonoid E]

theorem min_sum {J : Type} (L : Finset J) (c : J → MinTropical R) (r : R) (good : r < ⊤) :
    untrop (∑ i ∈ L, c i) ≤ r ↔ ∃ i ∈ L, untrop (c i) ≤ r := by
  induction L using Finset.induction_on with
  | empty => simp [good.not_ge]
  | insert x L m ih => rw [sum_insert m,untrop_add,min_le_iff,ih]; simp

def price (P : D → Finset I → Prop) (cost : D → Finset I → R) (x : D) (s : Finset I) :
    MinTropical R := if P x s then trop (cost x s) else 0

omit [DecidableEq I] in
theorem price_product (P : D → Finset I → Prop) (cost : D → Finset I → R)
    (U : I → Finset D) :
    untrop (∏ x, price P cost x (pattern U x)) =
      if ∀ x, P x (pattern U x) then ∑ x, cost x (pattern U x) else ⊤ := by
  split
  next ok =>
    suffices ∀ S : Finset D, untrop (∏ x ∈ S, price P cost x (pattern U x)) =
        ∑ x ∈ S, cost x (pattern U x) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S m ih => rw [prod_insert m,sum_insert m,untrop_mul,ih,price,ite_eq_left (ok x),untrop_trop]
  next bad =>
    push Not at bad
    obtain ⟨x,n⟩ := bad
    rw [prod_eq_zero (mem_univ x) (show price P cost x (pattern U x) = 0 from ite_eq_right n),untrop_zero]

theorem Run.optimizes {P : D → Finset I → Prop} {mass : D → Finset I → E}
    {cost : D → Finset I → R} {T : Bag I V (AddMonoidAlgebra (MinTropical R) E)}
    (sym : ∀ i j, M i j = M j i)
    (run : Run M a (tracked mass (price P cost)) b w univ T) (hj : ∀ t, j t ≤ b)
    (e : E) (r : R) (good : r < ⊤) :
    untrop ((count T M (blank I V) j).coeff e) ≤ r ↔
      ∃ U, accepts M a j P U ∧ totalMass mass U = e ∧ totalMass cost U ≤ r := by
  rw [run.answer_eq sym hj,tracked_answer,min_sum _ _ r good]
  apply exists_congr
  intro U
  simp only [mem_univ,true_and,accepts]
  unfold ordersOf
  split
  next v =>
    rw [price_product]
    split
    next ok => exact ⟨fun l => ⟨⟨v.1,ok⟩,v.2,l⟩,fun p => p.2.2⟩
    next bad => exact iff_of_false good.not_ge fun p => bad p.1.2
  next n =>
    rw [untrop_zero]
    exact iff_of_false good.not_ge fun z => n ⟨z.1.1,z.2.1⟩

end Joint

end Rankwidth.CutDP
end
