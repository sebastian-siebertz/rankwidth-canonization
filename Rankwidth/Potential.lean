module

public import Rankwidth.Updates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! Termination of the integer updates. The logarithm is used in the
proof only. We sum over the comparison set instead of taking its average. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset Real
variable {V : Type} [DecidableEq V] {X H : Finset V} {w : V → ℕ}
  {F : Finset (Pair V)} {B k : ℕ}

def potential (X H : Finset V) (w : V → ℕ) :=
  ∑ x ∈ H, (log (w x) - log (total X w))

omit [DecidableEq V] in
theorem potential_le (sub : H ⊆ X) (pos : ∀ x ∈ X, 0 < w x) :
    potential X H w ≤ 0 := by
  apply sum_nonpos
  intro x hx
  apply sub_nonpos.mpr
  apply log_le_log (by exact_mod_cast pos _ (sub hx))
  exact_mod_cast (single_le_sum (f := w) (fun i _ => Nat.zero_le _) (sub hx))

private theorem gain {v j : ℝ} (pos : 0 < j) (lo : 0 ≤ v) (hi : v ≤ j) :
    (15/128)*(v/j) ≤ log (1+v/(8*j)) := by
  have bound : v/j ≤ 1 := (div_le_one pos).mpr hi
  have r : 0 ≤ v/j := by positivity
  rw [show v/(8*j) = (v/j)/8 by ring]
  apply le_trans _ (le_log_one_add_of_nonneg (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left bound r]

theorem progress (sub : H ⊆ X) (pos : ∀ x ∈ X, 0 < w x)
    (live : 0 < total X w) (n : 0 < F.card) (small : H.card ≤ B)
    (miss : ∀ z ∈ F, ¬ H ⊆ covered z) (go : ¬ Stop B X w F) :
    potential X H w + 1/128 ≤ potential X H (update F w) := by
  let J := (F.card : ℝ)
  let W := (total X w : ℝ)
  let u := (uncovered X w F : ℝ)
  have pj : 0 < J := by unfold J; exact_mod_cast n
  have pw : 0 < W := by unfold W; exact_mod_cast live
  have pu : 0 ≤ u := by unfold u; positivity
  let inc := u / (W * (8*J))
  have pi : 0 ≤ inc := by unfold inc; positivity
  have small' : (H.card : ℝ) ≤ B := by exact_mod_cast small
  have avg : (H.card : ℝ) * inc ≤ 7/64 := by
    apply (mul_le_mul_of_nonneg_right small' pi).trans
    unfold inc
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have c : 8*(B : ℝ)*u < 7*J*W := by
      unfold u J W
      exact_mod_cast (lt_of_not_ge go : 8*B*uncovered X w F < 7*F.card*total X w)
    linarith
  have up : log (total X (update F w)) ≤ log W + log (8*J) + inc := by
    have eq : (total X (update F w) : ℝ) = W * (8*J) * (1+inc) := by
      rw [update_total,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      change W * (8*J) + u = _
      rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : W*(8*J) ≠ 0)]
    rw [eq,log_mul (by positivity) (by positivity),log_mul pw.ne' (by positivity)]
    exact add_le_add_right (log_one_add_le_self (by linarith)) _
  have each (x) (hx : x ∈ H) :
      log (w x) - log W + (15/128) * ((votes F x : ℝ)/J) - inc ≤
        log (update F w x) - log (total X (update F w)) := by
    have px : (0:ℝ) < w x := by exact_mod_cast pos _ (sub hx)
    have cap : (votes F x : ℝ) ≤ J := by unfold J votes; exact_mod_cast card_filter_le F (fun z => x ∉ covered z)
    have step := gain pj (by positivity) cap
    have eq : (update F w x : ℝ) = (w x : ℝ) * (8*J) * (1+(votes F x : ℝ)/(8*J)) := by
      unfold update
      push_cast
      rw [mul_assoc,mul_add (8*J),mul_one,mul_div_cancel₀ _ (by positivity : 8*J ≠ 0)]
    rw [eq,log_mul (by positivity) (by positivity),log_mul px.ne' (by positivity)]
    linarith
  have sum := sum_le_sum each
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at sum
  have lower : (1:ℝ) ≤ ∑ x ∈ H, (votes F x : ℝ)/J := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (one_le_div pj).mpr (by unfold J; exact_mod_cast vote_lower miss)
  change potential X H w + _ - _ ≤ potential X H (update F w) at sum
  linarith

end Rankwidth.Weight
end
