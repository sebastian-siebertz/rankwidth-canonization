module

public import Rankwidth.OutputWork

/-! High-level operation count for the complete output. The elementary operations of this model include table joins and optimization queries. This theorem does not assign a bit complexity to them. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem high_level_canonization {n : ℕ} (rules : ∀ i, DistanceRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let family := fun i => (rules i).rule
    ∃ H π S r, High.Calculation rules enc tag G H π S r ∧
      r ≤ 2^(189072000 * (width G)^2) * (n+1)^52 ∧
      (∀ K, H = (hierarchy family enc).family.numbered enc K ↔ ∃ e, Iso G K e) ∧
      Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), a.trans π = d := by
  intro family
  obtain ⟨r,h,u⟩ := High.output rules enc tag G
  refine ⟨_,_,_,r,h,u.trans ?_,canonization family enc tag G⟩
  rw [High.scale,mul_pow,← pow_mul,← pow_mul,
    show 7272000 * (width G)^2 * 26 = 189072000 * (width G)^2 by ring]

end Rankwidth
end
