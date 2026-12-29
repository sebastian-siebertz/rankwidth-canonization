module

public import Rankwidth.Marginals

/-! Count a coordinate once for each level below it. A missed optimum therefore gives a large scalar product, even if some levels coincide. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace SFM
variable {F : Finset V → ℤ} {x : V → ℕ} {g : V → ℤ} {U : Finset V} {B d : ℕ}

def level (x : V → ℕ) (j : ℕ) := univ.filter (fun v => j < x v)

def goal (A : Finset V) (d : ℕ) (v : V) : ℤ := if v ∈ A then d else 0

omit [DecidableEq V] in
theorem layers (bd : ∀ i, x i ≤ d) (g : V → ℤ) :
    ∑ j ∈ range d, ∑ i ∈ SFM.level x j, g i = ∑ i, (x i : ℤ) * g i := by
  simp only [level,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e : (range d).filter (fun j => j < x i) = range (x i) := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (bd i)
  rw [← sum_filter,e]
  simp

theorem goal_dot (A : Finset V) (d : ℕ) (g : V → ℤ) :
    ∑ i, goal A d i * g i = (d : ℤ) * ∑ i ∈ A, g i := by
  rw [← show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ A <;> simp [goal,m]

theorem Chain.gap (ch : Chain F x g ∅ univ) (sub : Submodular F) (bd : ∀ i, x i ≤ d)
    (miss : ∀ j < d, F A < F (SFM.level x j)) :
    (d : ℤ) ≤ ∑ i, ((x i : ℤ) - goal A d i) * g i := by
  have lower := ch.lower sub (subset_univ A)
  rw [empty_union] at lower
  have per (j : ℕ) (h : j ∈ range d) :
      (1 : ℤ) ≤ (∑ i ∈ SFM.level x j, g i) - ∑ i ∈ A, g i := by
    have := miss j (mem_range.mp h)
    have eq := ch.level j
    rw [empty_union] at eq
    unfold SFM.level at *
    omega
  have le := sum_le_sum per
  rw [sum_sub_distrib,layers bd,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at le
  simp only [sub_mul,sum_sub_distrib,goal_dot]
  exact le

end SFM

end Rankwidth
end
