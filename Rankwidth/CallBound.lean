module

public import Rankwidth.LabelSum

/-! An explicit bound on the number of counted calls for the full output. The cost of the local work at a node is a separate question. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace LabelCost
open Finset Equiv Rankwidth.Metric
variable {n : ℕ} {C : Type} {t : Test (Fin n)}

theorem per_trial (n : ℕ) : Trial.perTrial n ≤ 9 * (n+1)^2 := by
  unfold Trial.perTrial
  nlinarith

theorem root_bound (k n : ℕ) :
    rootLimit k n ≤ 23 * 2^(30785*k^2) * (n+1)^5 := by
  let a := 2^(30785*k^2)
  let m := n+1
  have large : 1 ≤ a * m^4 := by unfold a m; exact Nat.succ_le_of_lt (by positivity)
  have lower : 1 ≤ a * m^5 := by unfold a m; exact Nat.succ_le_of_lt (by positivity)
  have h : 1 + Trial.allowance k n ≤ 11 * a * m^4 := by
    calc
      _ ≤ 1 + (1 + (a * m^2) * (9 * m^2)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (per_trial _)) _) _
      _ = 2 + 9 * (a*m^4) := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ 1 + 2*m*(11 * a * m^4) := Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ n)) h) _
    _ = 1 + 22 * (a*m^5) := by ring
    _ ≤ 23 * a * m^5 := by linarith

theorem bound (k n : ℕ) : limit k n ≤ 2^(30785*k^2+8) * (n+1)^9 := by
  have h : 1 + 4*n^2 + 2*n^4 ≤ 7 * (n+1)^4 := by
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]
  calc
    _ = (1 + 4*n^2 + 2*n^4) * rootLimit k n := by unfold limit; ring
    _ ≤ 7 * (n+1)^4 * (23 * 2^(30785*k^2) * (n+1)^5) := Nat.mul_le_mul h (root_bound k n)
    _ = 2^(30785*k^2) * 161 * (n+1)^9 := by ring
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

end LabelCost


theorem counted_canonization {n : ℕ} (rules : ∀ i, Metric.FarRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    ∃ H π S r, LabelCost.OutputRun rules enc tag G H π S r ∧
      r ≤ 2^(30785 * (width G)^2 + 8) * (n+1)^9 ∧
      (∀ K, H = (hierarchy rules enc).family.numbered enc K ↔ ∃ e, Iso G K e) ∧
      Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), a.trans π = d := by
  obtain ⟨r,h,u⟩ := LabelCost.output rules enc tag G
  exact ⟨_,_,_,r,h,u.trans (LabelCost.bound ..),canonization rules enc tag G⟩

end Rankwidth
end
