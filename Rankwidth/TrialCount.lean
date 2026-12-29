module

public import Rankwidth.Shortlist

/-! Count all tied first and second choices, the third cuts, metric balls and representative row sets before the final validity test. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ} {z : Pair D}

def scale (k j : ℕ) := 8*4^(j+1)*(limit k)^5*k
def positions (k j : ℕ) := (j+1)*(scale k j)^j
def budget (k j n : ℕ) :=
  positions k j ^ 2 * (positions k j + n + n*n + (limit k + 1)^(2*k))

omit [DecidableEq D] in
theorem scales (h : Positive X w) (pos : 0 < k) :
    total X w ≤ ∑ x, scaled k j w x ∧ ∑ x, scaled k j w x ≤ scale k j * total X w := by
  have eq : ∑ x, scaled k j w x = scale k j * total X w := by
    unfold scaled rescale
    rw [← mul_sum,← sum_subset (subset_univ X) (fun x _ hx => h.2 x hx)]
    rfl
  have high := (Metric.sizes k).1
  have low : 0 < limit k := by omega
  rw [eq]
  exact ⟨Nat.le_mul_of_pos_left _ (by unfold scale; positivity),le_rfl⟩

theorem cuts_bound (t : Tangle (cutRank G.edge ∘ expand a) j)
    (h : Positive X w) (pos : 0 < k) (ne : X.Nonempty) (Y : Finset D) (z : Pair D) :
    (cuts t k X Y w z).card ≤ positions k j + Fintype.card D + Fintype.card D * Fintype.card D := by
  classical
  let opt := univ.filter (Optimal t X (scaled k j w) (total X w) (covered z))
  let L := sample G.edge a Y w k
  let balls := univ.image (fun xy : D × D => ball L xy.1 (distance L xy.1 xy.2))
  have sub : cuts t k X Y w z ⊆ opt ∪ singles Y ∪ balls := by
    intro U m
    rcases (mem_filter.mp m).2 with good | ⟨x,h,rfl⟩ | ⟨x,y,h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,good⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,h,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_univ _,h.symm⟩)
  have bd : opt.card ≤ positions k j :=
    position_bound (t := t) (X := X) ((cutRank_connectivity G.edge G.sym).contract a)
      (h.total_pos ne) (scales (j := j) h pos).1 (scales h pos).2 opt
      (fun U m => ⟨_,(mem_filter.mp m).2⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add bd (by
    rw [singles_size]; exact card_le_univ _)))
  exact card_image_le.trans (by simp)

theorem list_bound (F : FarRule V k) (t : Tangle (cutRank G.edge ∘ expand a) j)
    (h : Positive X w) (pos : 0 < k) (ne : X.Nonempty) :
    (listAll F t X w).card ≤ budget k j (Fintype.card D) := by
  let Z := winners t X (scaled k j w) (total X w)
  have bd : Z.card ≤ positions k j ^ 2 :=
    winners_bound t X ((cutRank_connectivity G.edge G.sym).contract a)
      (h.total_pos ne) (scales h pos).1 (scales h pos).2
  unfold budget
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ bd)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (cuts_bound t h pos ne _ z))
    (card_image_le.trans (rowSets_bound F G a _ w))

end Trial

end Rankwidth
end
