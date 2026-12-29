module

public import Rankwidth.LevelSum

/-! Clipping an integer coordinate can only improve its distance to a point of the interval. Summing this inequality gives the progress estimate. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace SFM
variable {F : Finset V → ℤ} {x : V → ℕ} {g : V → ℤ} {U : Finset V} {B d : ℕ}

def move (d : ℕ) (x : V → ℕ) (g : V → ℤ) (i : V) :=
  min d ((x i : ℤ) - g i).toNat

def energy (d : ℕ) (A : Finset V) (x : V → ℕ) : ℤ :=
  ∑ i, ((x i : ℤ) - goal A d i)^2

theorem clip (z y : ℤ) (lo : 0 ≤ y) (hi : y ≤ d) :
    (((min d z.toNat : ℕ) : ℤ) - y)^2 ≤ (z - y)^2 := by
  by_cases n : z < 0
  · rw [Int.toNat_of_nonpos n.le,Nat.min_zero,Nat.cast_zero]
    nlinarith
  by_cases u : z ≤ d
  · rw [min_eq_right (by omega),Int.toNat_of_nonneg (by omega)]
  rw [min_eq_left (by omega)]
  nlinarith

theorem energy_move (d : ℕ) (A : Finset V) (x : V → ℕ) (g : V → ℤ) :
    energy d A (move d x g) ≤ energy d A x -
      2 * ∑ i, ((x i : ℤ) - goal A d i) * g i + ∑ i, (g i)^2 := by
  unfold energy
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ok : 0 ≤ goal A d i ∧ goal A d i ≤ d := by unfold goal; split <;> omega
  apply (clip ((x i : ℤ) - g i) _ ok.1 ok.2).trans
  exact le_of_eq (by ring)

def scale (V : Type) [Fintype V] (B : ℕ) := 4 * Fintype.card V * B^2

theorem Chain.drop (ch : Chain F x g ∅ univ) (sub : Submodular F) (bound : Bounded F B)
    (eq : d = scale V B) (bd : ∀ i, x i ≤ d)
    (miss : ∀ j < d, F A < F (SFM.level x j)) :
    energy d A (move d x g) + d ≤ energy d A x := by
  have gap := ch.gap sub bd miss
  have norm : (∑ i, (g i)^2) ≤ (d : ℤ) := by
    calc
      _ ≤ ∑ _i : V, 4 * (B : ℤ)^2 := by
        apply sum_le_sum
        intro i m
        obtain ⟨l,r⟩ := ch.size bound i m
        nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,eq,scale]
        push_cast
        ring
  have := energy_move d A x g
  omega

theorem energy_start (d : ℕ) (A : Finset V) :
    energy d A 0 ≤ (Fintype.card V : ℤ) * d^2 := by
  have eq : (Fintype.card V : ℤ) * d^2 = ∑ _ : V, (d : ℤ)^2 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [eq]
  apply sum_le_sum
  intro i _
  simp only [goal,Pi.zero_apply,Nat.cast_zero,zero_sub,neg_sq]
  split <;> simp

end SFM

end Rankwidth
end
