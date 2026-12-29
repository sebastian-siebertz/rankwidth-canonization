module

public import Rankwidth.FairQuery

/-! Two opposite prescriptions give disjoint counts of the cuts separating a pair. This works also when the two atoms coincide. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace Metric
open Finset Weight CutDP.Joint Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M : Matrix V V Bit} {a : V → D} {X : Finset D} {w : D → ℕ} {k b : ℕ}
  {P : D → Finset Unit → Prop}


def apart (x y z : D) (s : Finset Unit) :=
  (z = x → () ∈ s) ∧ (z = y → () ∉ s)

omit [Fintype D] in
theorem apart_iff (x y : D) (S : Finset D) :
    allowed (apart x y) S ↔ x ∈ S ∧ y ∉ S := by
  simp only [allowed,apart,forall_and,forall_eq,pattern,mem_filter,mem_univ,true_and]

theorem separated (M : Matrix V V Bit) (a : V → D) (X : Finset D) (w : D → ℕ)
    (k : ℕ) (x y : D) :
    distance (sample M a X w k) x y =
      (restricted M a X w k (apart x y)).card + (restricted M a X w k (apart y x)).card := by
  have nd : (sample M a X w k).Nodup := nodup_toList _
  have dis : Disjoint (restricted M a X w k (apart x y)) (restricted M a X w k (apart y x)) := by
    refine disjoint_left.mpr ?_
    intro S m n
    exact ((apart_iff _ _ S).mp (mem_filter.mp m).2).2
      ((apart_iff _ _ S).mp (mem_filter.mp n).2).1
  rw [← card_union_of_disjoint dis,distance_counts,← List.toFinset_card_of_nodup (nd.filter _),
    List.toFinset_filter]
  apply congrArg Finset.card
  ext S
  simp only [restricted,mem_union,mem_filter,decide_eq_true_eq,apart_iff]
  tauto

theorem distances (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M ∘ expand a) b univ) (X : Finset D) (w : D → ℕ) (k : ℕ) :
    ∃ (T : Counter V) (R : D → D → Counter V),
      Run M a (tracked (mass X w) (indicator fun _ _ => True)) k b univ T ∧
      (∀ x y, Run M a (tracked (mass X w) (indicator (apart x y))) k b univ (R x y)) ∧
      (sample M a X w k).length = queryValue T M k (total X w) ∧
      ∀ x y, distance (sample M a X w k) x y =
        queryValue (R x y) M k (total X w) + queryValue (R y x) M k (total X w) := by
  obtain ⟨T,run⟩ := run_exists sym (tracked (mass X w)
    (indicator (I := Unit) fun _ _ => True)) k tree
  choose R ok using fun x y =>
    run_exists sym (tracked (mass X w) (indicator (apart x y))) k tree
  refine ⟨T,R,run,ok,?_,?_⟩
  · have nd : (sample M a X w k).Nodup := nodup_toList _
    rw [fair_count sym run,← List.toFinset_card_of_nodup nd]
    unfold restricted
    rw [filter_true_of_mem (by intro S _ z; trivial)]
  intro x y
  rw [fair_count sym (ok x y),fair_count sym (ok y x),separated]

end Metric

end Rankwidth
end
