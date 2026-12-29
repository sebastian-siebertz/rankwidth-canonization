module

public import Rankwidth.RootEvaluation

/-! Canonization by the full hierarchy, including all marked calls. The only structural input is the invariant prediction guarantee. This theorem concerns the output, not the cost of computing it. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem canonization {n : ℕ} (rules : ∀ i, FarRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let A := hierarchy rules enc
    let B := hierarchy rules tag
    let H := A.family.numbered enc G
    let D := B.family.canonizer tag
    let π := witness (isoTest D G H) ∅ 1
    let S := generators (isoTest D G G)
    (∀ K, H = A.family.numbered enc K ↔ ∃ e, Iso G K e) ∧
    Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), a.trans π = d :=
  (hierarchy rules enc).canonization (hierarchy rules tag) enc tag G

end Rankwidth
end
