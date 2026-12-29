module

public import Rankwidth.TrialsLive

/-! Evaluate the two initial cuts in order. The last trial either
joins two solved pieces or assembles the selected residual components. -/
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
  {R : Terminal (cutRank H.edge ∘ expand b) k (j+1)} {w : D → ℕ} {u : E → ℕ}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {s : Tangle (cutRank H.edge ∘ expand b) j}

open Bank

def peel (enc : C ↪ ℕ) (T : Finset D) (A B : Bank G a) : Bank G a :=
  fun S =>
    have dis : Disjoint (expand a (S ∩ T)) (expand a (S \ T)) := by
      exact disjoint_left.mpr fun _ m n =>
        (mem_sdiff.mp (mem_expand.mp n)).2 (mem_inter.mp (mem_expand.mp m)).2
    have eq : expand a (S ∩ T) ∪ expand a (S \ T) = expand a S := by
      ext x
      simp only [mem_union,mem_expand,mem_inter,mem_sdiff]
      tauto
    PieceTable.castSet eq (PieceTable.combine enc (A (S ∩ T)) (B (S \ T)) dis)

omit [Fintype D] [Fintype E] in
theorem peel_map (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (A : Bank G a) (B : Bank H b) (A' : Bank G a) (B' : Bank H b) (S T : Finset D)
    (left : At e p A B (S ∩ T)) (right : At e p A' B' (S \ T)) :
    At e p (peel enc T A A') (peel enc (T.map p.toEmbedding) B B') S := by
  unfold At at *
  rw [map_inter] at left
  rw [map_sdiff] at right
  apply Aligned.castSet
  exact PieceTable.combine_map enc iso (by intro x; simp [mem_expand,atoms])
    (by intro x; simp [mem_expand,atoms]) left right _ _


variable (enc : C ↪ ℕ) {A : Bank G a} {B : Bank H b}

open Classical in
def last (w : D → ℕ) (A : Bank G a) : Last D V → Bank G a
  | .inl S => divide enc S (piece enc k A)
  | .inr Z => fun Y =>
      let c := coloring F G a Y w Z
      if h : CanJoin G a Y c (2*k) then groups enc (piece enc k A) Y c h else A Y

def run (w : D → ℕ) (A : Bank G a) (v : Data D V) : Bank G a :=
  peel enc v.1.1 (piece enc k A) (peel enc v.1.2 (piece enc k A) (last F enc w A v.2))

theorem run_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (given : ∀ x ∈ X, At e p A B {x})
    (wt : ∀ x, u (p x) = w x) {v : Data D V} (ok : Valid F T t X w v) :
    At e p (run F enc w A v) (run F enc u B (move p e v)) X := by
  classical
  have solve (Y) (sub : Y ⊆ X) (ready : Ready T Y) :
      At e p (piece enc k A) (piece enc k B) Y :=
    piece_map enc iso atoms tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      pos (fun y m => I.active y (sub m)) ready (fun y m => given y (sub m))
  rcases v with ⟨z,l⟩
  obtain ⟨_,r1,r2,passed⟩ := ok
  refine peel_map enc iso atoms _ _ _ _ X z.1 ?_ ?_
  · exact solve _ inter_subset_left r1
  refine peel_map enc iso atoms _ _ _ _ _ z.2 ?_ ?_
  · exact solve _ (inter_subset_left.trans sdiff_subset) r2
  rw [show (X \ z.1) \ z.2 = X \ covered z by ext; simp [covered]; tauto]
  let Y := X \ covered z
  cases l with
  | inl S =>
    obtain ⟨_,left,right⟩ := passed
    apply divide_map enc iso atoms _ _ Y S
    · exact solve _ (inter_subset_left.trans sdiff_subset) left
    · exact solve _ (sdiff_subset.trans sdiff_subset) right
  | inr Z =>
    change Pass F T t X Y w z (.inr Z) at passed
    simp only [Pass] at passed
    obtain ⟨_,join,children⟩ := passed
    have ch := color_map F iso atoms wt Y Z
    have join' := can_map iso atoms _ ch join
    change At e p (last F enc w A (.inr Z)) (last F enc u B (.inr (Z.map e.toEmbedding))) Y
    simp only [At,last,dite_eq_left join,dite_eq_left join']
    exact groups_map enc iso atoms _ ch join join' (fun i m =>
      solve _ (inter_subset_left.trans sdiff_subset) (children i m))

end Trial
end Rankwidth
end
