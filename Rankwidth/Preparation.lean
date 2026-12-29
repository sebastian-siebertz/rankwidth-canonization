module

public import Rankwidth.Screen

/-! For each optimum pair list all optimal third sides and compute the metric data once. Count all these searches before discarding invalid trials. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open Trial Classical
variable (F : DistanceRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
    {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ}

def third (t : Tangle (cutRank G.edge ∘ expand a) j)
    (k : ℕ) (X : Finset D) (w : D → ℕ) (z : Pair D) :=
  univ.filter (Optimal t X (Trial.scaled k j w) (total X w) (covered z))

def Explore (t : Tangle (cutRank G.edge ∘ expand a) j)
    (X : Finset D) (w : D → ℕ) (z : Pair D) (r : ℕ) :=
  ∃ x y, Enumerate (fun S i => i ∈ S) (third t k X w z) x ∧
    MetricBatch F G a (X \ covered z) w y ∧ r = x+y

theorem explore (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (bd : j ≤ k) (ne : X.Nonempty)
    (t : Tangle (cutRank G.edge ∘ expand a) j) (p : Positive X w) (z : Pair D) :
    ∃ r, Explore F t X w z r ∧ r ≤ b^6 := by
  have cap : (third t k X w z).card ≤ positions k j :=
    position_bound (t := t) (X := X) ((cutRank_connectivity G.edge G.sym).contract a)
      (p.total_pos ne) (scales (j := j) p s.pos).1 (scales p s.pos).2 _
      (fun U m => ⟨_,(mem_filter.mp m).2⟩)
  obtain ⟨x,u,l⟩ := side_walk s (Fintype.card_le_of_surjective a I.onto) (cap.trans (s.positions bd))
  obtain ⟨y,v,m⟩ := metric_run F s tree I (X \ covered z) w
  exact ⟨x+y,⟨x,y,u,v,rfl⟩,s.plus l m⟩

def Prepare (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D) (r : ℕ) :=
  let wt := distribution t k X.card X
  let Z := winners t X (Trial.scaled k j wt) (total X wt)
  let L := listAll F.rule t X wt
  ∃ d l, ∃ (c : Pair D → ℕ), Distribution t k X wt d ∧ Enumerate pairBit Z l ∧
    (∀ z ∈ Z, Explore F t X wt z (c z)) ∧ L.filter (Accept F T X wt) = shortlist F.rule T t X wt ∧
    r = (d+l) + ((∑ z ∈ Z, c z) + ∑ v ∈ L, checks F G a wt X v)

theorem prepare (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (ne : X.Nonempty) (bound : j ≤ k) (miss : ¬ T.Suitable X)
    (sz' : (listAll F.rule t X (distribution t k X.card X)).card ≤ b) :
    ∃ r, Prepare F T t X r ∧ r ≤ b^10 := by
  let f := cutRank G.edge ∘ expand a
  have h : Connectivity f := (cutRank_connectivity G.edge G.sym).contract a
  have zero : f ∅ = 0 := by
    change cutRank G.edge (expand a ∅) = 0
    rw [show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    simpa using (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height
  have empty : t.small ∅ := t.tiny (by simp) (zero.le.trans (Nat.zero_le _))
  have uncovered : ∀ U W, t.small U → t.small W → ¬ X ⊆ U ∪ W := by
    obtain ⟨i,e,r,eq,m⟩ := T.outside I.passive miss
    have ij : i = j := by omega
    subst i
    rw [← same,eq]
    exact m
  let w := distribution t k X.card X
  let Z := winners t X (Trial.scaled k j w) (total X w)
  have p := (distribution_correct t h empty ne (le_refl X.card) bound uncovered).1
  have cap : Z.card ≤ positions k j ^ 2 :=
    winners_bound t X h (p.total_pos ne) (scales p s.pos).1 (scales p s.pos).2
  have sz := Fintype.card_le_of_surjective a I.onto
  have count := cap.trans (s.pairs bound)
  obtain ⟨d,vote,u⟩ := distribute s sz bound h empty ne
  obtain ⟨l,pairs,v⟩ := pair_walk s sz count
  choose c run le using explore F s tree I bound ne t p
  refine ⟨_,⟨d,l,c,vote,pairs,fun z _ => run z,screen F T t X w,rfl⟩,?_⟩
  have a1 := s.plus u (s.up v (show 5 ≤ 8 by decide))
  have a2 := Fits.sum count (fun z _ => le z)
  have a3 := screen_bound F s sz sz'
  exact s.plus a1 (s.up (s.plus a2 (s.up a3 (by decide))) (by decide))

end High

end Rankwidth
end
