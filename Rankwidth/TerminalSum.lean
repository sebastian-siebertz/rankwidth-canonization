module

public import Rankwidth.JobSum

/-! A terminal call either starts a single shared computation or takes a minimum of the bounded trial family. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Terminal
open Bank Trial
variable (F : FarRule V k) (enc : C ↪ ℕ) (A : Bank G a)

def Tally (X : Finset D) (out : PieceTable G (expand a X)) (r : ℕ) :=
  Detailed enc k A X out r ∨
    ∃ (i : ℕ) (T : Terminal (cutRank G.edge ∘ expand a) k (i+1)),
      FamilyRun F enc A T (topTangle T) X out r

theorem single_le (k : ℕ) (n : ℕ) : 2*n+1 ≤ allowance k n := by
  have large : 1 ≤ trials k n := by unfold trials; exact Nat.succ_le_of_lt (by positivity)
  have := Nat.mul_le_mul_right (perTrial n) large
  rw [one_mul] at this
  have p := Nat.mul_le_mul_right (2*n+1) (show 1 ≤ n+4 by omega)
  rw [one_mul] at p
  unfold allowance
  unfold perTrial at this ⊢
  omega

theorem tally (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (T : Terminal (cutRank G.edge ∘ expand a) k j) (height : j ≤ k+1) :
    ∃ r, Tally F enc A X (evaluate F enc X A T) r ∧ r ≤ allowance k (Fintype.card V) := by
  classical
  by_cases ok : T.Suitable X
  · have eq : evaluate F enc X A T = piece enc k A X := by
      cases j with
      | zero => rfl
      | succ j => rw [evaluate,ite_eq_left ok]
    rw [eq]
    obtain ⟨r,h,le⟩ := detailed_piece enc tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      I.low pos I.active (T := T) (.inr ⟨ok,(I.initial_order (G := G)).trans (by omega)⟩) A
    have := (card_le_univ X).trans (Fintype.card_le_of_surjective a I.onto)
    exact ⟨r,.inl h,le.trans (le_trans (by omega) (single_le k _))⟩
  have ne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with e|ne
    · subst X
      exact False.elim (ok (.inr (fun U V s _ _ => ok (.inl ⟨U,s,empty_subset _⟩))))
    exact ne
  obtain ⟨i,rfl,_⟩ := T.outside I.passive ok
  have L := alternatives F T tree I pos ne height ok
  rw [evaluate,ite_eq_right ok,dite_eq_left L]
  obtain ⟨r,run,le⟩ := family_run F enc A tree I (top_spec T) pos ne (by omega) ok L
  exact ⟨r,.inr ⟨i,T,run⟩,le⟩

end Terminal

end Rankwidth
end
