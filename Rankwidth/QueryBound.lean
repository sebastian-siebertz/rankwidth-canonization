module

public import Rankwidth.QueryDegree
public import Rankwidth.DistanceRule

/-! At a metric call a weighted table uses a linear number of mass positions. Bound all coefficients and the number of row comparisons in computing the count. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace Metric
open Finset Weight CutDP.Joint Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M : Matrix V V Bit} {a : V → D} {X : Finset D} {w : D → ℕ} {k b : ℕ}
  {P : D → Finset Unit → Prop}


theorem row_bound (pos : 0 < k) :
    scanRows (rows Unit k (4*k)) ≤ 2^(502*k^2 + 2) := by
  let r := rows Unit k (4*k)
  have small : r ≤ 2^(251*k^2) := by
    unfold r rows
    apply Nat.pow_le_pow_right (by decide)
    rw [Fintype.card_unit,mul_one]
    nlinarith [Nat.le_mul_self k]
  have one : 1 ≤ r := by unfold r rows; exact Nat.succ_le_of_lt (by positivity)
  have cap : scanRows r ≤ 2^2*r^2 := by unfold scanRows; nlinarith
  apply cap.trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun i : ℕ => 2^i) (by ring))

theorem restricted_query {C : Type} {G : Graph V C} {S : Finset D}
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (inst : Instance (cutRank G.edge) k a S) (X : Finset D) (w : D → ℕ)
    (P : D → Finset Unit → Prop) (low : total X w ≤ 5*Fintype.card V) :
    ∃ T : Counter V, ∃ s,
      Work G.edge a (tracked (mass X w) (indicator P)) k (4*k) univ T s ∧
      queryValue T G.edge k (total X w) = (restricted G.edge a X w k P).card ∧
      s ≤ (2*Fintype.card V + 1)*2^(502*k^2+2) ∧
      ∀ i ∈ T.ids, (T.weight i).coeff.support.card ≤ 5*Fintype.card V + 1 ∧
        ∀ x, (T.weight i).coeff x ≤ 2^Fintype.card V := by
  have size := Fintype.card_le_of_surjective a inst.onto
  obtain ⟨T,s,h,l⟩ := work_exists G.sym (tracked (mass X w) (indicator P)) k
    (atom_branch tree pos inst)
  refine ⟨T,s,h,fair_count G.sym h.run,l.trans (Nat.mul_le_mul ?_ (row_bound pos)),?_⟩
  · rw [card_univ]
    split <;> omega
  intro i m
  refine ⟨(h.run.sample_size i m).trans (Nat.add_le_add_right low 1),?_⟩
  intro x
  apply (h.run.coefficient_bound i m x).trans
  rw [Fintype.card_unit,mul_one,card_univ]
  exact Nat.pow_le_pow_right (by decide) size

end Metric

end Rankwidth
end
