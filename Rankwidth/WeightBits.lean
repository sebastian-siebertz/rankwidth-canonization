module

public import Rankwidth.Distribution

/-! Before rounding, work with integer votes. Every update multiplies a weight by at most nine times the size of the winning family. This bounds all intermediate bit lengths even if the run uses its entire fuel. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Weight
variable {k B : ℕ} (t : Tangle f j)

def bitsPer (k : ℕ) := 26 * k^2

theorem vote_cap (pos : 0 < k) (bd : j ≤ k) :
    9 * ((j+1)*(32*4^(j+1)*(k+1))^j)^2 ≤ 2^bitsPer k := by
  have x : k + 1 ≤ 2^k := Nat.lt_two_pow_self
  have y : j + 1 ≤ 2^k := (Nat.succ_le_succ bd).trans x
  have z : 32*4^(j+1)*(k+1) ≤ 2^(10*k) := by
    apply (Nat.mul_le_mul_left _ x).trans
    rw [show 32 = 2^5 by decide,show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul (by decide : 9 ≤ 2^4)
    (Nat.pow_le_pow_left (Nat.mul_le_mul y (Nat.pow_le_pow_left z j)) 2)).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bitsPer
  nlinarith [Nat.mul_le_mul_left k bd,Nat.le_mul_self k]

theorem iterate_bound (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty)
    (pos : 0 < k) (bd : j ≤ k) (s : ℕ) (w : V → ℕ) (good : Positive X w) (x : V) :
    iterate t k (4^(j+1)) X s w x ≤ w x * 2^(bitsPer k * s) := by
  classical
  induction s generalizing w with
  | zero => simp [iterate]
  | succ s ih =>
    let F := best t k (4^(j+1)) X w
    have cap : 9*F.card ≤ 2^bitsPer k :=
      (Nat.mul_le_mul_left 9 (best_bound t h (good.total_pos ne) (by positivity) good.2)).trans
        (vote_cap pos bd)
    have step : update F w x ≤ w x * 2^bitsPer k := by
      apply Nat.mul_le_mul_left
      have low : votes F x ≤ F.card := card_filter_le _ _
      omega
    rw [iterate]
    dsimp only
    split
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    apply (ih (update F w) (good.step (best_live t small X w k _))).trans
    apply (Nat.mul_le_mul_right _ step).trans
    rw [Nat.mul_succ,add_comm,pow_add,mul_assoc]

theorem intermediate (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty)
    (pos : 0 < k) (bd : j ≤ k) (s : ℕ) (le : s ≤ fuel X (4^(j+1))) (x : V) :
    iterate t k (4^(j+1)) X s (ones X) x < 2^(bitsPer k * fuel X (4^(j+1)) + 1) := by
  have good : Positive X (ones X) := by constructor <;> intro i hi <;> simp [ones,hi]
  apply lt_of_le_of_lt (iterate_bound t h small ne pos bd s _ good x)
  have one : ones X x ≤ 1 := by unfold ones; split <;> decide
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ one)
  rw [one_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ le))

omit [Fintype V] [DecidableEq V] in
theorem bits_bound (pos : 0 < k) (bd : j ≤ k) (X : Finset V) :
    bitsPer k * fuel X (4^(j+1)) + 1 ≤ 2^(19*k) * (X.card+1) := by
  have le : 4^(j+1) ≤ 2^(4*k) := by
    rw [show 4 = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap : bitsPer k + 1 ≤ 2^(7*k) := by
    have m := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 2
    have a : bitsPer k + 1 ≤ 2^5 * (2^k)^2 := by unfold bitsPer; nlinarith
    apply a.trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have stop : fuel X (4^(j+1)) ≤ 2^(11*k) * (X.card+1) := by
    have m : 128 * 4^(j+1) ≤ 2^(11*k) := by
      apply (Nat.mul_le_mul_left _ le).trans
      rw [show 128 = 2^7 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [fuel,mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ m) (Nat.one_le_pow _ 2 (by decide))
  have one : 1 ≤ fuel X (4^(j+1)) := Nat.succ_pos _
  apply le_trans _ ((Nat.mul_le_mul cap stop).trans _)
  · rw [add_mul,one_mul]; omega
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Weight

end Rankwidth
end
