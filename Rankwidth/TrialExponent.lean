module

public import Rankwidth.TrialCount

/-! An explicit singly exponential bound in the square of the width for the terminal alternatives. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial

theorem limit_bound (pos : 0 < k) : limit k + 1 ≤ 2^(2050*k) := by
  let d := types k
  have up : d + 1 ≤ 2^(1025*k) := by
    have one : 1 ≤ d := Nat.one_le_pow _ 2 (by decide)
    apply (Nat.add_le_add_left one d).trans
    unfold d types
    rw [← two_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le : limit k + 1 ≤ (d+1)*(d+1) := by change d*(d+1)+1 ≤ _; nlinarith
  apply le.trans (Nat.mul_le_mul up up |>.trans _)
  rw [← pow_add,show 1025*k+1025*k=2050*k by ring]

theorem scale_bound (pos : 0 < k) (bd : j ≤ k) : scale k j ≤ 2^(10260*k) := by
  have lim : limit k ≤ 2^(2050*k) := (Nat.le_succ _).trans (limit_bound pos)
  have c : k ≤ 2^k := Nat.lt_two_pow_self.le
  have four : 4 = 2^2 := by decide
  unfold scale
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 5)) c).trans
  rw [four,show 8 = 2^3 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem position_exp (pos : 0 < k) (bd : j ≤ k) : positions k j ≤ 2^(10261*k^2) := by
  have jj : j+1 ≤ 2^k := (Nat.succ_le_succ bd).trans Nat.lt_two_pow_self
  apply (Nat.mul_le_mul jj (Nat.pow_le_pow_left (scale_bound pos bd) j)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left k bd,Nat.le_mul_self k]

theorem budget_bound (pos : 0 < k) (bd : j ≤ k) (n : ℕ) :
    budget k j n ≤ 2^(30785*k^2)*(n+1)^2 := by
  let a := 2^(10261*k^2)
  let m := (n+1)^2
  have row : (limit k + 1)^(2*k) ≤ a := by
    apply (Nat.pow_le_pow_left (limit_bound pos) _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have cap : positions k j ≤ a := position_exp pos bd
  have high : 1 ≤ a := Nat.one_le_pow _ 2 (by decide)
  have large : 1 ≤ m := Nat.one_le_pow _ (n+1) (by omega)
  have sub : positions k j + n + n*n + (limit k + 1)^(2*k) ≤ 4*a*m := by
    have s : n + n*n ≤ m := by unfold m; nlinarith
    nlinarith [Nat.mul_le_mul_left a large,Nat.mul_le_mul_right m high]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left cap 2) sub).trans
  calc a^2 * (4*a*m)
    _ = (2^2*a^3)*m := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      unfold a
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.le_mul_self k])

end Trial

end Rankwidth
end
