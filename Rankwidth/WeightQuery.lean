module

public import Rankwidth.PatternCount

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Store the partial sums of the prescribed integer weights as exponents. A coefficient of the answer gives exactly the aggregate for the requested totals. -/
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

open AddMonoidAlgebra
variable {E : Type} [AddCommMonoid E]

def tracked (mass : D → Finset I → E) (cost : D → Finset I → K) (x : D) (p : Finset I) :=
  single (mass x p) (cost x p)

def totalMass (mass : D → Finset I → E) (U : I → Finset D) :=
  ∑ x, mass x (pattern U x)

def ordersOf (M : Matrix V V Bit) (a : V → D) (U : I → Finset D) (t : I) :=
  cutRank M (expand a (U t))

theorem tracked_answer (mass : D → Finset I → E) (cost : D → Finset I → K)
    (M : Matrix V V Bit) (a : V → D) (j : I → ℕ) (e : E) :
    (answer M a (tracked mass cost) j).coeff e =
      ∑ U : I → Finset D, if ordersOf M a U = j ∧ totalMass mass U = e then
        ∏ x, cost x (pattern U x) else 0 := by
  unfold answer tracked
  rw [coeff_sum,sum_apply]
  apply sum_congr rfl
  intro U _
  unfold ordersOf totalMass
  rw [prod_single]
  split <;> simp_all [Finsupp.single_apply,eq_comm]

theorem Run.mass_count {P : D → Finset I → Prop} {mass : D → Finset I → E}
    {T : Bag I V (AddMonoidAlgebra ℕ E)} (sym : ∀ i j, M i j = M j i)
    (run : Run M a (tracked mass (indicator P)) b w univ T) (hj : ∀ t, j t ≤ b) (e : E) :
    (count T M (blank I V) j).coeff e =
      (univ.filter fun U => accepts M a j P U ∧ totalMass mass U = e).card := by
  rw [run.answer_eq sym hj,tracked_answer]
  have eq : (univ.filter fun U => accepts M a j P U ∧ totalMass mass U = e).card =
      ∑ U, if accepts M a j P U ∧ totalMass mass U = e then 1 else 0 := by simp
  rw [eq]
  apply sum_congr rfl
  intro U _
  rw [indicator_prod,accepts]
  unfold ordersOf
  split_ifs <;> tauto

end Joint

end Rankwidth.CutDP
end
