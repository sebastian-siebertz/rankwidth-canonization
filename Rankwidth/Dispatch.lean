module

public import Rankwidth.TrialWork

/-! An initial suitability query determines the branch. For the trial branch, count preparation before summing the runs on the surviving alternatives. -/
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

open Trial Bank Terminal
variable (F : DistanceRule V k) (enc : C ↪ ℕ) (A : Bank G a)
    {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
    {t : Tangle (cutRank G.edge ∘ expand a) j}

def Contest (b : ℕ) (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D)
    (out : PieceTable G (expand a X)) (r : ℕ) :=
  let wt := distribution t k X.card X
  let U := shortlist F.rule T t X wt
  ∃ p, Prepare F T t X p ∧
  ∃ (_ : Nonempty ↥U) (tables : ↥U → PieceTable G (expand a X)) (n : ↥U → ℕ),
    (∀ v, Attempt F.rule enc A b X wt v.val (tables v) (n v)) ∧
    out = PieceTable.best enc (↥U) tables ∧ r = (1+p) + ∑ v, n v

theorem contest (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (pos : 0 < k) (ne : X.Nonempty) (bound : j ≤ k) (miss : ¬ T.Suitable X)
    (live : Nonempty (Choices F.rule T t X)) :
    ∃ r, Contest F enc A b T t X (minimum F.rule enc T t X A live) r ∧
      r ≤ b^14 := by
  classical
  let wt := distribution t k X.card X
  let U := shortlist F.rule T t X wt
  obtain ⟨size,le,present,eq⟩ := reduced_minimum F.rule enc A I same pos ne bound miss live
  have step (v : ↥U) := attempt F.rule enc A s tree I pos
    (T := T) (t := t) (w := wt) (v := v.val) (mem_filter.mp v.property).2
  choose n h cap using step
  have c := size.trans s.trials
  obtain ⟨p,hp,u⟩ := prepare F s tree I same ne bound miss c
  refine ⟨_,⟨p,hp,present,_,n,h,eq,rfl⟩,?_⟩
  have pc := s.plus (s.line s.large (by decide)) u
  apply s.plus (s.up pc (show 11 ≤ 13 by decide))
  exact Fits.sum (by simpa using le.trans c : (univ : Finset ↥U).card ≤ b) (fun v _ => cap v)

def Dispatch (b : ℕ) (P : Terminal (cutRank G.edge ∘ expand a) k j) (X : Finset D) (out : PieceTable G (expand a X)) (r : ℕ) :=
  (P.Suitable X ∧ ∃ n, Piece enc k b A X out n ∧ r = 1+n*block k (Fintype.card V) b) ∨
    ¬ P.Suitable X ∧ ∃ (i : ℕ) (R : Terminal (cutRank G.edge ∘ expand a) k (i+1)),
      j = i+1 ∧ R.small = P.small ∧ Contest F enc A b R (topTangle R) X out r

theorem dispatch (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (T : Terminal (cutRank G.edge ∘ expand a) k j) (height : j ≤ k+1) :
    ∃ r, Dispatch F enc A b T X (evaluate F.rule enc X A T) r ∧ r ≤ b^14 := by
  classical
  by_cases ok : T.Suitable X
  · have eq : evaluate F.rule enc X A T = piece enc k A X := by
      cases j with
      | zero => rfl
      | succ j => rw [evaluate,ite_eq_left ok]
    rw [eq]
    obtain ⟨r,h,le⟩ := piece_run s enc tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      I.low pos I.active (T := T) (.inr ⟨ok,(I.initial_order (G := G)).trans (by omega)⟩) A
    have := (card_le_univ X).trans (Fintype.card_le_of_surjective a I.onto)
    have sz := s.size
    have cnt : r ≤ b^2 := by nlinarith [s.four]
    have cost := Fits.times cnt (block_bound s)
    exact ⟨_,.inl ⟨ok,r,h,rfl⟩,s.up (s.plus (s.line s.large (by decide)) cost) (by decide)⟩
  have ne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with e|ne
    · subst X
      exact False.elim (ok (.inr (fun U V s _ _ => ok (.inl ⟨U,s,empty_subset _⟩))))
    exact ne
  obtain ⟨i,rfl,_⟩ := T.outside I.passive ok
  have L := alternatives F.rule T tree I pos ne height ok
  rw [evaluate,ite_eq_right ok,dite_eq_left L]
  obtain ⟨r,run,le⟩ := contest F enc A s tree I (top_spec T) pos ne (by omega) ok L
  exact ⟨r,.inr ⟨ok,i,T,rfl,rfl,run⟩,le⟩



end High

end Rankwidth
end
