module

public import Rankwidth.WeightQuery
public import Rankwidth.SampleMap

/-! The coefficient at a given cut rank and mass counts exactly the cuts in that fiber. Summing over the allowed pairs computes a restricted sample size. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace Metric
open Finset Weight CutDP.Joint Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M : Matrix V V Bit} {a : V → D} {X : Finset D} {w : D → ℕ} {k b : ℕ}
  {P : D → Finset Unit → Prop}


def mass (X : Finset D) (w : D → ℕ) (x : D) (s : Finset Unit) :=
  if x ∈ X ∧ () ∈ s then w x else 0

def allowed (P : D → Finset Unit → Prop) (S : Finset D) :=
  ∀ x, P x (pattern (fun _ => S) x)

def fairGrid (k W : ℕ) :=
  (range (k+1) ×ˢ range (W+1)).filter fun t => W ≤ 6*t.2 ∧ W ≤ 6*(W-t.2)

abbrev Counter (V : Type) := Bag Unit V (AddMonoidAlgebra ℕ ℕ)

def queryValue (T : Counter V) (M : Matrix V V Bit) (k W : ℕ) :=
  ∑ t ∈ fairGrid k W, (count T M (blank Unit V) (fun _ => t.1)).coeff t.2

def restricted (M : Matrix V V Bit) (a : V → D) (X : Finset D) (w : D → ℕ) (k : ℕ)
    (P : D → Finset Unit → Prop) :=
  (sample M a X w k).toFinset.filter (allowed P)

theorem mass_eq (X : Finset D) (w : D → ℕ) (U : Unit → Finset D) :
    totalMass (mass X w) U = total (X ∩ U ()) w := by
  have eq : univ.filter (fun x => x ∈ X ∧ x ∈ U ()) = X ∩ U () := by ext; simp
  simp only [totalMass,mass,pattern,mem_filter,mem_univ,true_and,total]
  rw [← sum_filter,eq]

omit [Fintype D] in
theorem grid_iff (S : Finset D) (u : ℕ) :
    (u,total (X ∩ S) w) ∈ fairGrid k (total X w) ↔ u ≤ k ∧ Fair X w S := by
  have e : total (X ∩ S) w + total (X \ S) w = total X w := sum_inter_add_sum_sdiff ..
  simp only [fairGrid,mem_filter,mem_product,mem_range,Fair]
  omega

variable {T : Counter V}

private theorem inFilter {α : Type} {p : α → Prop} {dp : DecidablePred p}
    {B : Finset α} {x : α} : x ∈ @Finset.filter _ p dp B ↔ x ∈ B ∧ p x :=
  @Finset.mem_filter _ p dp B x

theorem one_fiber (sym : ∀ i j, M i j = M j i)
    (run : Run M a (tracked (mass X w) (indicator P)) k b univ T)
    {t : ℕ × ℕ} (m : t ∈ fairGrid k (total X w)) :
    (count T M (blank Unit V) (fun _ => t.1)).coeff t.2 =
      ((restricted M a X w k P).filter fun S =>
        (cutRank M (expand a S),total (X ∩ S) w) = t).card := by
  have le : t.1 ≤ k := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp m).1).1)
  rw [run.mass_count sym (fun _ => le)]
  have ok (S : Finset D) (eq : (cutRank M (expand a S),total (X ∩ S) w) = t) :
      cutRank M (expand a S) ≤ k ∧ Fair X w S := grid_iff _ _ |>.mp (eq.symm ▸ m)
  apply card_bij (fun U _ => U ())
  · intro U u
    rw [inFilter] at u
    obtain ⟨⟨o,q⟩,e⟩ := u.2
    rw [mass_eq] at e
    have same : (fun _ : Unit => U ()) = U := by funext i; cases i; rfl
    have eq : (cutRank M (expand a (U ())),total (X ∩ U ()) w) = t := Prod.ext (congrFun o ()) e
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,eq⟩
    · simpa [sample] using ok (U ()) eq
    unfold allowed
    rwa [same]
  · intro U _ Z _ eq
    funext i
    cases i
    exact eq
  · intro S u
    obtain ⟨z,e⟩ := mem_filter.mp u
    refine ⟨fun _ => S,?_,rfl⟩
    rw [inFilter]
    refine ⟨mem_univ _,⟨?_,(mem_filter.mp z).2⟩,?_⟩
    · funext i
      exact congrArg Prod.fst e
    rw [mass_eq]
    exact congrArg Prod.snd e

theorem fair_count (sym : ∀ i j, M i j = M j i)
    (run : Run M a (tracked (mass X w) (indicator P)) k b univ T) :
    queryValue T M k (total X w) = (restricted M a X w k P).card := by
  let F (S : Finset D) := (cutRank M (expand a S),total (X ∩ S) w)
  have maps : Set.MapsTo F (↑(restricted M a X w k P)) (↑(fairGrid k (total X w))) := by
    intro S m
    apply (grid_iff S _).mpr
    simpa [sample] using (mem_filter.mp m).1
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl fun _ m => one_fiber sym run m

end Metric

end Rankwidth
end
