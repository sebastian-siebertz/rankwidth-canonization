module

public import Rankwidth.CallBound
public import Rankwidth.QueryBound
public import Rankwidth.DistanceRule

/-! Output correctness and budgets. Every counted unit has an allowance for the table operations inside suitable sets. This does not price the primitives or the search for the schedules. -/
@[expose] public section
noncomputable section
namespace Rankwidth

theorem table_canonization {n : ℕ} (rules : ∀ i, Metric.DistanceRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let family := fun i => (rules i).rule
    ∃ H π S r, LabelCost.OutputRun family enc tag G H π S r ∧
      r ≤ 2^(30785 * (width G)^2 + 8) * (n+1)^9 ∧
      r * Bank.localSteps (width G) n ≤ 2^(7302785 * (width G)^2 + 8) * (n+1)^10 ∧
      (∀ K, H = (hierarchy family enc).family.numbered enc K ↔ ∃ e, Iso G K e) ∧
      Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), a.trans π = d := by
  intro family
  obtain ⟨H,π,S,r,run,le,rest⟩ := counted_canonization family enc tag G
  refine ⟨H,π,S,r,run,le,?_,rest⟩
  apply (Nat.mul_le_mul le (Bank.local_bound (width_spec G).1 n)).trans
  rw [mul_mul_mul_comm,← pow_add,show 30785 * (width G)^2 + 8 + 7272000 * (width G)^2 =
    7302785 * (width G)^2 + 8 by ring,← pow_succ]

end Rankwidth
end
