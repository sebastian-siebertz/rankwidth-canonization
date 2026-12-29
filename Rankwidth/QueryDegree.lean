module

public import Rankwidth.QueryBits
public import Rankwidth.FairQuery

/-! At each node, all exponents lie below the sum of the local weight bounds. The argument works with counting and optimization coefficients. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {D : Type} [DecidableEq D] [DecidableEq I] {a : V → D} {L H : Finset D}
  {cost : D → Finset I → K}

open AddMonoidAlgebra Classical
variable {T U : Bag I V (AddMonoidAlgebra K ℕ)} {mass : D → Finset I → ℕ} {u : D → ℕ}

def Capped (T : Bag I V (AddMonoidAlgebra K ℕ)) (n : ℕ) :=
  ∀ i ∈ T.ids, ∀ e, n < e → (T.weight i).coeff e = 0

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem Capped.join {p q : ℕ} (l : Capped T p) (r : Capped U q) :
    Capped (Joint.join T U) (p+q) := by
  rintro ⟨i,j⟩ h e ge
  obtain ⟨x,y⟩ := mem_product.mp h
  change (T.weight i * U.weight j).coeff e = 0
  rw [coeff_mul,Finsupp.sum]
  apply sum_eq_zero
  intro a m
  rw [Finsupp.sum]
  apply sum_eq_zero
  intro b n
  apply ite_eq_right
  have ha : a ≤ p := le_of_not_gt (fun z => Finsupp.mem_support_iff.mp m (l i x a z))
  have hb : b ≤ q := le_of_not_gt (fun z => Finsupp.mem_support_iff.mp n (r j y b z))
  omega

omit [DecidableEq I] in
theorem Capped.group {p : ℕ} (h : Capped T p) (z : Encode M X b w T) : Capped z.group p := by
  intro i _ e ge
  simp only [Encode.group,coeff_sum,sum_apply]
  apply sum_eq_zero
  intro j m
  have sub {α : Type} {p : α → Prop} {dp : DecidablePred p} {s : Finset α} :
      @Finset.filter _ p dp s ⊆ s := @filter_subset _ p dp s
  exact h j (sub (sub m)) _ ge

omit [DecidableEq V] in
theorem capped_raw (a : V → D) (L : Finset D) (cost : D → Finset I → K)
    (bd : ∀ i s, mass i s ≤ u i) :
    Capped (raw a (tracked mass cost) L) (∑ i ∈ L, u i) := by
  intro U _ e ge
  change I → Finset D at U
  have le : ∑ i ∈ L, mass i (pattern U i) < e := lt_of_le_of_lt (sum_le_sum
    (fun i _ => bd i (pattern U i))) ge
  simp only [raw,tracked,prod_single,coeff_single]
  exact Finsupp.single_eq_of_ne le.ne'

theorem Run.degree (run : Run M a (tracked mass cost) b w L T)
    (bd : ∀ i s, mass i s ≤ u i) : Capped T (∑ i ∈ L, u i) := by
  induction run with
  | leaf _ _ e => exact (capped_raw _ _ _ bd).group e
  | node _ _ d _ e l r => rw [sum_union d]; exact (l.join r).group e

theorem Run.support_size (run : Run M a (tracked mass cost) b w L T)
    (bd : ∀ i s, mass i s ≤ u i) (i : T.Index) (m : i ∈ T.ids) :
    (T.weight i).coeff.support.card ≤ (∑ x ∈ L, u x) + 1 := by
  rw [← card_range ((∑ x ∈ L, u x) + 1)]
  apply card_le_card
  intro e z
  exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun g =>
    Finsupp.mem_support_iff.mp z (run.degree bd i m e g))))

variable [Fintype D]
theorem Run.sample_size {fee : D → Finset Unit → K} {T : Bag Unit V (AddMonoidAlgebra K ℕ)} {X : Finset D} {wgt : D → ℕ}
    (run : Run M a (tracked (Metric.mass X wgt) fee) b w L T)
    (i : T.Index) (m : i ∈ T.ids) :
    (T.weight i).coeff.support.card ≤ Weight.total X wgt + 1 := by
  let z := fun x => if x ∈ X then wgt x else 0
  have bd (x s) : Metric.mass X wgt x s ≤ z x := by
    unfold Metric.mass z
    split_ifs <;> grind
  apply (run.support_size bd i m).trans
  have e : ∑ x, z x = Weight.total X wgt := by unfold z; rw [← sum_filter]; simp [Weight.total]
  rw [← e]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ L)) _

end Joint

end Rankwidth.CutDP
end
