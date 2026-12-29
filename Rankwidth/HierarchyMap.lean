module

public import Rankwidth.CallMap

/-! The first disagreement is forced. Compare all the inner calls, then use their outputs as singleton tables for the central call. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

open PiecesOf Bank
namespace Evaluation
variable {rule : FarRule V k} {enc : C ↪ ℕ} {A : Bank G a} {B : Bank H b}
  {out : PieceTable G (expand a X)}

theorem respects (iso : Iso G H e) (tree : Tree (cutRank G.edge) k univ)
    (pos : 0 < k) (run : Evaluation rule enc G A X out) : Respects rule enc H e A X out := by
  induction run with
  | @finish D _ _ a X A I stop j T ht =>
    intro E _ _ b p B Z t atoms eq given right
    cases right with
    | finish _ _ endR R hr =>
      subst Z
      exact last iso tree pos atoms I given T ht R hr
    | fork _ _ bound _ _ live exactly _ _ _ _ _ _ =>
      obtain ⟨U,h⟩ := live
      have rank : ∀ S, (cutRank H.edge ∘ expand b) (S.map p.toEmbedding) =
          (cutRank G.edge ∘ expand a) S := atom_rank e p iso.edge atoms
      exact False.elim (stop _ bound _
        ((distinguishes_map p.symm (reverse_rank p rank) _ U).mpr ((exactly U).mp h).1.diff))
  | @fork D _ _ a X A I j bd first L live exactly P A' output _ other _ ih mid =>
    intro E _ _ b p B Z t atoms eq given right
    have rank : ∀ S, (cutRank H.edge ∘ expand b) (S.map p.toEmbedding) =
        (cutRank G.edge ∘ expand a) S := atom_rank e p iso.edge atoms
    obtain ⟨U,h⟩ := live
    have d := (distinguishes_map p rank _ U).mpr ((exactly U).mp h).1.diff
    cases right with
    | finish _ _ stop _ _ => exact False.elim (stop _ bd _ d)
    | @fork _ _ _ _ _ _ _ i _ least R existsR allR Q B' result inside keep middle =>
      obtain ⟨W,w⟩ := existsR
      have diff := (distinguishes_map p.symm (reverse_rank p rank) _ W).mpr ((allR W).mp w).1.diff
      have same : i = j := le_antisymm (le_of_not_gt (fun lt => least _ lt _ d))
        (le_of_not_gt (fun lt => first _ lt _ diff))
      subst i Z
      have matchParts : Correspond p L R := by
        intro S
        rw [exactly,allR,chosen_map p rank,map_subset_map]
      have children (S) (m : S ∈ L) : At e p A' B' S := by
        apply descend atoms (single_correspond p S) (ih S m) _ (inside _ ((matchParts S).mp m))
        intro Z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact given x (((exactly _).mp m).2 hx)
      apply descend atoms (matchParts.central X) mid _ middle
      intro S m
      by_cases hS : S ∈ L
      · exact children S hS
      rw [At,other S hS,keep _ (mt (matchParts S).mpr hS)]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_right hS)
      exact given x (mem_sdiff.mp hx).1

end Evaluation

end Rankwidth
end
