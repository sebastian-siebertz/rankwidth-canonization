module

public import Rankwidth.SampleBounds
public import Rankwidth.TrialMinimum

/-! A family that generates exactly the same set of terminal tables. All row choices come from padded tuples over the representative rows. -/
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

open Classical in
def cuts (t : Tangle (cutRank G.edge ∘ expand a) j) (k : ℕ) (X Y : Finset D)
    (w : D → ℕ) (z : Pair D) := univ.filter (Cut t k X Y w z)

def endings (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D)
    (w : D → ℕ) (z : Pair D) : Finset (Data D V) :=
  let Y := X \ covered z
  ((cuts t k X Y w z).image (fun U => (z,Sum.inl U))) ∪
    ((rowSets F G a Y w).image (fun B => (z,Sum.inr B)))

def listAll (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D) (w : D → ℕ) :=
  (winners t X (scaled k j w) (total X w)).biUnion (endings F t X w)

open Classical in
def shortlist (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D) (w : D → ℕ) :=
  (listAll F t X w).filter (Valid F T t X w)

def shrink (G : Graph V C) (a : V → D) (Y : Finset D) (w : D → ℕ) (B : Finset V) :=
  B.image (reduceRow (matrix F G a Y w))

theorem shrink_mem {B : Finset V} (bd : B.card ≤ 2*k) (Y : Finset D) :
    shrink F G a Y w B ∈ rowSets F G a Y w := by
  apply subset_mem _ (card_image_le.trans bd)
  intro x m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_univ _)

theorem shrink_color (Y : Finset D) (B : Finset V) :
    coloring F G a Y w (shrink F G a Y w B) = coloring F G a Y w B :=
  shade_reduced G.edge (matrix F G a Y w) a B

theorem shrink_pass {B : Finset V} (ok : Pass F T t X Y w z (.inr B)) :
    Pass F T t X Y w z (.inr (shrink F G a Y w B)) := by
  simp only [Pass,shrink_color] at *
  exact ⟨card_image_le.trans ok.1,ok.2⟩

omit [Fintype D] in
theorem peel_congr (enc : C ↪ ℕ) (A B B' : Bank G a) (S U : Finset D)
    (same : B (S \ U) = B' (S \ U)) : peel enc U A B S = peel enc U A B' S := by
  unfold peel
  rw [same]

theorem same_run (enc : C ↪ ℕ) (A : Bank G a) (X : Finset D) (z : Pair D) (B : Finset V) :
    run F enc w A (z,.inr (shrink F G a (X \ covered z) w B)) X =
      run F enc w A (z,.inr B) X := by
  apply peel_congr
  apply peel_congr
  have eq : (X \ z.1) \ z.2 = X \ covered z := by ext; simp [covered]; tauto
  classical
  let R (Y : Finset D) (c : D → Option (Finset D)) :=
    if h : Bank.CanJoin G a Y c (2*k) then Bank.groups enc (Bank.piece enc k A) Y c h else A Y
  rw [← eq]
  exact congrArg (R _) (shrink_color F _ B)

theorem cover_run (enc : C ↪ ℕ) (A : Bank G a) {v : Data D V} (m : Valid F T t X w v) :
    ∃ u ∈ shortlist F T t X w, run F enc w A u X = run F enc w A v X := by
  classical
  rcases v with ⟨z,U|B⟩
  · refine ⟨_,mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,m.1,mem_union.mpr (.inl
      (mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_univ _,m.2.2.2.1⟩,rfl⟩))⟩,m⟩,rfl⟩
  · let Y := X \ covered z
    refine ⟨(z,.inr (shrink F G a Y w B)),mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨z,m.1,mem_union.mpr (.inr (mem_image.mpr ⟨_,shrink_mem F m.2.2.2.1 Y,rfl⟩))⟩,
      ⟨m.1,m.2.1,m.2.2.1,shrink_pass F m.2.2.2⟩⟩,same_run F enc A X z B⟩

end Trial

end Rankwidth
end
