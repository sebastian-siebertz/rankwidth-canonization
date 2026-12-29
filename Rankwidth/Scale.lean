module

public import Rankwidth.TableBound
public import Rankwidth.WidthStart
public import Rankwidth.WeightBits
public import Rankwidth.CutListing

/-! Use a common upper bound for the sizes of local families. The exponent is deliberately generous. Keeping b abstract avoids large numerals in subsequent estimates. -/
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

def scale (k n : ℕ) := 2^(7272000*k^2)*(n+1)^2

structure Fits (k n b : ℕ) : Prop where
  pos : 0 < k
  four : 4 ≤ b
  size : n+1 ≤ b
  width : k+1 ≤ b
  power : 2^(30785*k^2) ≤ b
  rounds : 2^(19*k)*(n+1) ≤ b
  trials : Trial.trials k n ≤ b
  tables : Bank.localSteps k n ≤ b

theorem fits (p : 0 < k) (n : ℕ) : Fits k n (scale k n) := by
  have kk := Nat.le_mul_self k
  have step {x y : ℕ} (u : x ≤ 7272000*k^2) (v : y ≤ (n+1)^2) :
      2^x*y ≤ scale k n :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) u) v
  have exp {x : ℕ} (u : x ≤ 7272000*k^2) : 2^x ≤ scale k n := by
    simpa using step u (Nat.one_le_pow 2 (n+1) (by omega))
  have lin : n+1 ≤ (n+1)^2 := by nlinarith
  exact ⟨p,exp (x := 2) (by nlinarith),by simpa using step (Nat.zero_le _) lin,
    (show k+1 ≤ 2^k from Nat.lt_two_pow_self).trans (exp (by nlinarith)),
    exp (by nlinarith),step (by nlinarith) lin,step (by nlinarith) le_rfl,
    (Bank.local_bound p n).trans (step le_rfl lin)⟩

namespace Fits

theorem large (s : Fits k n b) : 1 ≤ b := (by decide : 1 ≤ 4).trans s.four

theorem exp (s : Fits k n b) {i : ℕ} (u : i ≤ 30785*k^2) : 2^i ≤ b :=
  (Nat.pow_le_pow_right (by decide) u).trans s.power

theorem witnesses (s : Fits k n b) (le : j ≤ k) : 4^(j+1) ≤ b := by
  rw [show 4 = 2^2 by decide,← pow_mul]
  exact s.exp (by nlinarith [s.pos,Nat.le_mul_self k])

theorem positions (s : Fits k n b) (le : j ≤ k) : Trial.positions k j ≤ b :=
  (Trial.position_exp s.pos le).trans (s.exp (by nlinarith))

theorem pairs (s : Fits k n b) (le : j ≤ k) : Trial.positions k j ^ 2 ≤ b := by
  apply (Nat.pow_le_pow_left (Trial.position_exp s.pos le) 2).trans
  rw [← pow_mul]
  exact s.exp (by nlinarith)

theorem up (s : Fits k n b) {i d x : ℕ} (h : x ≤ b^i) (le : i ≤ d) : x ≤ b^d :=
  h.trans (Nat.pow_le_pow_right s.large le)

theorem line (s : Fits k n b) {x i : ℕ} (h : x ≤ b) (hi : 1 ≤ i := by decide) : x ≤ b^i :=
  s.up (i := 1) (by simpa using h) hi

theorem plus (s : Fits k n b) {i x y : ℕ} (u : x ≤ b^i) (v : y ≤ b^i) : x+y ≤ b^(i+1) := by
  rw [pow_succ]
  apply (Nat.add_le_add u v).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ ((by decide : 2 ≤ 4).trans s.four)

theorem times {i d x y : ℕ} (u : x ≤ b^i) (v : y ≤ b^d) : x*y ≤ b^(i+d) := by
  rw [pow_add]
  exact Nat.mul_le_mul u v

theorem sum {α : Type} {L : Finset α} {f : α → ℕ} {d : ℕ} (u : L.card ≤ b)
    (v : ∀ i ∈ L, f i ≤ b^d) : ∑ i ∈ L, f i ≤ b^(d+1) := by
  apply (sum_le_sum v).trans
  rw [sum_const,smul_eq_mul,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ u

end Fits

end High

end Rankwidth
end
