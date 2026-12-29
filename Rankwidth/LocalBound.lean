module

public import Rankwidth.SharedCircuit

/-! Collect the factors in the local budget. The constants are loose so that one bound covers all three branches and the small inputs. -/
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

theorem overhead_bound {h : ℕ} (big : 2 ≤ h) (s : ℕ) (u : 1 ≤ s) :
    1+h*s ≤ h^2*s := by
  have := Nat.mul_le_mul_right s (show h+1 ≤ h^2 by nlinarith)
  rw [add_mul,one_mul] at this
  omega

theorem local_bound (pos : 1 ≤ k) (n : ℕ) :
    localSteps k n ≤ 2^(7272000*k^2)*(n+1) := by
  let h := 2^(606000*k^2)
  have kp := Nat.le_mul_self k
  have pow {x : ℕ} (le : x ≤ 606000*k^2) : 2^x ≤ h := Nat.pow_le_pow_right (by decide) le
  have big : 2 ≤ h := by simpa using pow (x := 1) (by nlinarith)
  have hp : 0 < h := by omega
  have unit (i : ℕ) : 1 ≤ h^i := Nat.one_le_pow _ _ hp
  have x : 550*k ≤ h := Nat.lt_two_pow_self.le.trans (pow (by nlinarith))
  have o : orderCount k ≤ h := pow (by nlinarith)
  have t : testsPer k ≤ h := pow (by nlinarith)
  have m : markerSteps (550*k) ≤ h^4 := by
    have a : 2^((550*k)^2) ≤ h := pow (by nlinarith)
    have c : 2^(2*(550*k)^2+550*k) ≤ h := pow (by nlinarith)
    calc
      _ ≤ 1+h*(1+h) := Nat.add_le_add_left (Nat.mul_le_mul a (Nat.add_le_add_left c 1)) 1
      _ ≤ h^2*(1+h) := overhead_bound big _ (by omega)
      _ ≤ h^2*h^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  have s : 1+550*k*markerSteps (550*k) ≤ h^6 := by
    apply (Nat.add_le_add_left (Nat.mul_le_mul x m) 1).trans
    apply (overhead_bound big _ (unit 4)).trans
    exact le_of_eq (by ring)
  have inner : orderCount k*(testsPer k*(1+550*k*markerSteps (550*k))) ≤ h^8 :=
    (Nat.mul_le_mul o (Nat.mul_le_mul t s)).trans (le_of_eq (by ring))
  have mid : 1+n*(orderCount k*(testsPer k*(1+550*k*markerSteps (550*k)))) ≤ (n+1)*h^8 := by
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left n inner) 1).trans
    rw [add_mul,one_mul]
    have := unit 8
    omega
  have fst : sweepSteps k n ≤ h^10*(n+1) := by
    apply (Nat.add_le_add_left (Nat.mul_le_mul o mid) 1).trans
    apply (overhead_bound big _ (Nat.mul_pos (show 0 < n+1 from Nat.succ_pos n) (unit 8))).trans
    exact le_of_eq (by ring)
  have snd : n*markerSteps (550*k) ≤ h^10*(n+1) := by
    rw [mul_comm n]
    exact Nat.mul_le_mul (m.trans (Nat.pow_le_pow_right hp (by decide))) (Nat.le_succ _)
  apply (Nat.add_le_add fst snd).trans
  rw [← two_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ (show 2 ≤ h^2 by nlinarith)).trans
  rw [← pow_add]
  unfold h
  rw [← pow_mul,show 606000*k^2*(2+10)=7272000*k^2 by ring]

end Bank

end Rankwidth
end
