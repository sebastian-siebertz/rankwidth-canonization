module

public import Rankwidth.QueryWork
public import Rankwidth.WeightQuery

/-! Replace each indeterminate by one. The total of all coefficients can only fall when high orders are removed. A join multiplies the totals. -/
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

variable {T U : Bag I V K}
open Classical

def volume (φ : K →+* ℕ) (T : Bag I V K) := ∑ i ∈ T.ids, φ (T.weight i)

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem join_volume (φ : K →+* ℕ) (T U : Bag I V K) :
    volume φ (join T U) = volume φ T * volume φ U := by
  simp only [volume,join,sum_product,map_mul,sum_mul_sum]

omit [DecidableEq I] in
theorem Encode.volume_le (φ : K →+* ℕ) (e : Encode M X b w T) :
    volume φ e.group ≤ volume φ T := by
  have maps (i) (m : i ∈ low T M b) : e.val i ∈ e.occupied := mem_image_of_mem _ m
  have h := sum_fiberwise_of_maps_to maps (fun i => φ (T.weight i))
  simp only [volume,Encode.group,map_sum]
  rw [h]
  exact sum_le_sum_of_subset (filter_subset _ _)

omit [DecidableEq V] in
theorem raw_volume (φ : K →+* ℕ) (a : V → D) (L : Finset D)
    (tiny : ∀ x s, φ (cost x s) ≤ 1) :
    volume φ (raw a cost L) ≤ 2^(L.card * Fintype.card I) := by
  calc
    _ ≤ ∑ _ ∈ choices I L, 1 := by
      apply sum_le_sum
      intro U _
      simp only [raw,map_prod]
      exact prod_le_one (fun x _ => tiny x _)
    _ = _ := by simp [choices,Fintype.card_piFinset,pow_mul]

theorem Run.volume_bound (φ : K →+* ℕ) (tiny : ∀ x s, φ (cost x s) ≤ 1)
    (run : Run M a cost b w L T) : volume φ T ≤ 2^(L.card * Fintype.card I) := by
  induction run with
  | leaf _ _ e => exact (e.volume_le φ).trans (raw_volume φ _ _ tiny)
  | node _ _ d _ e l r =>
    apply (e.volume_le φ).trans
    rw [join_volume,card_union_of_disjoint d,add_mul,pow_add]
    exact Nat.mul_le_mul l r

variable {E : Type} [AddCommMonoid E]

def forgetMass (E : Type) [AddCommMonoid E] : AddMonoidAlgebra ℕ E →+* ℕ :=
  (AddMonoidAlgebra.lift ℕ ℕ E 1).toRingHom

theorem coeff_le (u : AddMonoidAlgebra ℕ E) (x : E) : u.coeff x ≤ forgetMass E u := by
  have eq : forgetMass E u = ∑ i ∈ u.coeff.support, u.coeff i := by
    simp [forgetMass,AddMonoidAlgebra.lift_apply,Finsupp.sum]
  rw [eq]
  by_cases h : u.coeff x = 0
  · simp [h]
  exact single_le_sum (f := u.coeff) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)

variable {P : D → Finset I → Prop} {mass : D → Finset I → E}
  {W : Bag I V (AddMonoidAlgebra ℕ E)}

theorem Run.coefficient_bound (run : Run M a (tracked mass (indicator P)) b w L W)
    (i : W.Index) (m : i ∈ W.ids) (x : E) :
    (W.weight i).coeff x ≤ 2^(L.card * Fintype.card I) := by
  have tiny (y s) : forgetMass E (tracked mass (indicator P) y s) ≤ 1 := by
    simp [forgetMass,tracked,AddMonoidAlgebra.lift_single,indicator]
    split <;> decide
  apply (coeff_le _ _).trans
  apply le_trans _ (run.volume_bound (forgetMass E) tiny)
  exact single_le_sum (f := fun z => forgetMass E (W.weight z)) (fun _ _ => Nat.zero_le _) m

end Joint

end Rankwidth.CutDP
end
