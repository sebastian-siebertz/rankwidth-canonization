module

public import Rankwidth.OptimalQuery
public import Rankwidth.InstanceQueries

/-! An orientation requirement becomes a local pattern test after choosing a witness. For several requirements enumerate tuples of witnesses. Different tuples can certify the same solution, so this reduction is used for feasibility and optimization. -/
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

variable {H : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {p : H → ℕ} {t : ∀ i, Tangle (cutRank M ∘ expand a) (p i)}
  {W : H → Finset (Finset D)} {j : I → ℕ}

def agrees (t : ∀ i, Tangle (cutRank M ∘ expand a) (p i)) (slot : H → I)
    (big : H → Prop) (U : I → Finset D) :=
  ∀ i, big i ↔ ¬ (t i).small (U (slot i))

def require (P : D → Finset I → Prop) (slot : H → I) (big : H → Prop)
    (w : H → Finset D) (x : D) (s : Finset I) :=
  P x s ∧ ∀ i, x ∈ w i → (slot i ∈ s ↔ big i)

omit [Fintype D] [DecidableEq D] in
theorem tuple_bound {k : ℕ} (size : ∀ i, (W i).card ≤ 4^(k+1)) :
    (Fintype.piFinset W).card ≤ 4^((k+1)*Fintype.card H) := by
  rw [Fintype.card_piFinset,pow_mul]
  simpa using (prod_le_prod (s := univ) (f := fun i => (W i).card)
    (g := fun _ => 4^(k+1)) (fun i _ => size i))

omit [DecidableEq I] in
theorem oriented (sym : ∀ i j, M i j = M j i)
    (ok : ∀ i, Witnesses (t i) (W i)) (slot : H → I) (big : H → Prop)
    (low : ∀ i, j (slot i) ≤ p i) (U : I → Finset D) (P : D → Finset I → Prop) :
    accepts M a j P U ∧ agrees t slot big U ↔
      ∃ w ∈ Fintype.piFinset W, accepts M a j (require P slot big w) U := by
  classical
  have conn := (cutRank_connectivity M sym).contract a
  have step (i : H) (bd : cutRank M (expand a (U (slot i))) ≤ p i) :
      (big i ↔ ¬ (t i).small (U (slot i))) ↔
      ∃ A ∈ W i, ∀ x ∈ A, (slot i ∈ pattern U x ↔ big i) := by
    let S := U (slot i)
    have side : (t i).small S ↔ ∃ A ∈ W i, A ⊆ Sᶜ := by
      rw [← ok i _ ((conn.symm S).le.trans bd),(t i).orient S bd,not_not]
    simp only [pattern,mem_filter,mem_univ,true_and]
    by_cases b : big i
    · simp only [b,true_iff,iff_true]
      exact ok i _ bd
    simp only [b,false_iff,not_not,iff_false]
    simpa only [Finset.subset_iff,mem_compl,S] using side
  constructor
  · rintro ⟨⟨eq,allow⟩,ori⟩
    subst j
    choose w member pass using fun i => (step i (low i)).mp (ori i)
    exact ⟨w,Fintype.mem_piFinset.mpr member,rfl,fun x => ⟨allow x,fun i => pass i x⟩⟩
  rintro ⟨w,member,eq,allow⟩
  subst j
  exact ⟨⟨rfl,fun x => (allow x).1⟩,fun i => (step i (low i)).mpr
    ⟨w i,Fintype.mem_piFinset.mp member i,fun x => (allow x).2 i⟩⟩

end Joint

end Rankwidth.CutDP
end
