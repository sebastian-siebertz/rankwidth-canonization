module

public import Rankwidth.TrialMinimum

/-! A terminal call starts with tables on active atoms. All trial
families are nonempty when required, and matching those atom tables
suffices for matching the resulting table. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Terminal
open Bank
variable (F : FarRule V k) (enc : C ↪ ℕ) {A : Bank G a} {B : Bank H b}
  {T : Terminal (cutRank G.edge ∘ expand a) k j}
  {R : Terminal (cutRank H.edge ∘ expand b) k j}

def topTangle (T : Terminal (cutRank G.edge ∘ expand a) k (j+1)) :=
  (T.realized j rfl).choose

theorem top_spec (T : Terminal (cutRank G.edge ∘ expand a) k (j+1)) :
    T.small = (topTangle T).small := (T.realized j rfl).choose_spec

open Classical in
def evaluate (X : Finset D) (A : Bank G a) :
    ∀ {i}, Terminal (cutRank G.edge ∘ expand a) k i → PieceTable G (expand a X)
  | 0,_ => piece enc k A X
  | _+1,T =>
    if T.Suitable X then piece enc k A X
    else if h : Nonempty (Trial.Choices F T (topTangle T) X) then
      Trial.minimum F enc T (topTangle T) X A h
    else A X

theorem alternatives (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (ne : X.Nonempty) (height : j+1 ≤ k+1) (no : ¬ T.Suitable X) :
    Nonempty (Trial.Choices F T (topTangle T) X) := by
  obtain ⟨v,m⟩ := Trial.valid_exists F tree I (top_spec T) pos ne (by omega) no
  exact ⟨⟨v,m⟩⟩

theorem evaluate_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (ne : X.Nonempty) (given : ∀ x ∈ X, At e p A B {x})
    (height : j ≤ k+1) (small : ∀ U, R.small (U.map p.toEmbedding) ↔ T.small U) :
    Aligned e (evaluate F enc X A T) (evaluate F enc (X.map p.toEmbedding) B R) := by
  classical
  have simple (ok : T.Suitable X) : At e p (piece enc k A) (piece enc k B) X :=
    piece_map enc iso atoms tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      pos I.active (T := T) (.inr ⟨ok,(I.initial_order (G := G)).trans (by omega)⟩) given
  by_cases ok : T.Suitable X
  · have good := suitable_move small ok
    have result := simple ok
    cases j with
    | zero => rw [evaluate,evaluate]; exact result
    | succ j =>
      rw [evaluate,evaluate,ite_eq_left ok,ite_eq_left good]
      exact result
  obtain ⟨i,rfl,_⟩ := T.outside I.passive ok
  have bad : ¬ R.Suitable (X.map p.toEmbedding) := by
    intro good
    have rev (U : Finset E) : T.small (U.map p.symm.toEmbedding) ↔ R.small U := by
      rw [← small,map_back]
    have contra := suitable_move rev good
    rw [show (X.map p.toEmbedding).map p.symm.toEmbedding = X from map_back p.symm X] at contra
    exact ok contra
  have sm (U) : (topTangle R).small (U.map p.toEmbedding) ↔ (topTangle T).small U := by
    rw [← top_spec,← top_spec,small]
  have L := alternatives F T tree I pos ne height ok
  have right : Nonempty (Trial.Choices F R (topTangle R) (X.map p.toEmbedding)) := by
    obtain ⟨v,m⟩ := L.some
    have wt (x) : distribution (topTangle R) k (X.map p.toEmbedding).card
        (X.map p.toEmbedding) (p x) = distribution (topTangle T) k X.card X x := by
      rw [card_map]
      exact distribution_map p (atom_rank e p iso.edge atoms) sm k _ X x
    exact ⟨⟨_,Trial.valid_map F iso atoms small sm wt m⟩⟩
  rw [evaluate,evaluate,ite_eq_right ok,ite_eq_right bad,dite_eq_left L,dite_eq_left right]
  exact Trial.minimum_map F enc iso atoms tree I pos given small sm L right

end Terminal
end Rankwidth
end
