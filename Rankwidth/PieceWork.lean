module

public import Rankwidth.PartitionSearch

/-! Attach the partition searches to the very same shared computation, with matching outputs, children and node counts. Repair requests can use the marker budget at every intermediate rank. -/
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

open Bank
variable {A : Bank G a} {enc : C ↪ ℕ} {S : Finset D}
    {out : PieceTable G (expand a X)} {r : ℕ}

inductive Scouted (enc : C ↪ ℕ) (k b : ℕ) (A : Bank G a) :
    (S : Finset D) → PieceTable G (expand a S) → ℕ → Prop
  | leaf {S : Finset D} (few : S.card < 6*k) : Scouted enc k b A S (small enc k A S) 1
  | fork {S : Finset D} (big : 6*k ≤ S.card) (scout : NodeSearch G a S k b) (B : Bank G a) (n : Finset D → ℕ)
      (rec : ∀ U ∈ children G a k S, Scouted enc k b A U (B U) (n U)) :
      Scouted enc k b A S (stage enc k (cache A B (children G a k S)) S)
        (1 + ∑ U ∈ children G a k S, n U)



theorem scout (s : Fits k (Fintype.card V) b) (run : Shared enc k A X out r)
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {T : Terminal (cutRank G.edge ∘ expand a) k j} (ok : Ready T X) :
    Scouted enc k b A X out r := by
  induction run with
  | leaf few => exact .leaf few
  | @fork S big B n rec ih =>
    have pos := s.pos
    obtain ⟨suit,low⟩ := ok.resolve_left (by omega)
    have cells := nextCell_valid T tree surj moves live pos big suit low
    refine .fork big (node_search s tree surj moves live suit big) B n ?_
    intro U m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    obtain ⟨_,u,v,w,_⟩ := cells.valid x h
    exact ih _ (mem_image_of_mem _ h) (fun x z => live x (u.1 z)) (.inr ⟨v,w⟩)

def Piece (enc : C ↪ ℕ) (k b : ℕ) (A : Bank G a) (X : Finset D)
    (out : PieceTable G (expand a X)) (r : ℕ) :=
  Detailed enc k A X out r ∧ Scouted enc k b A X out r

theorem piece_run (s : Fits k (Fintype.card V) b) (enc : C ↪ ℕ)
    (tree : Tree (cutRank G.edge) k univ)
    (surj : Function.Surjective a) (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (atoms : ∀ i, cutRank G.edge (expand a {i}) ≤ k) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {T : Terminal (cutRank G.edge ∘ expand a) k j} (ok : Ready T X) (A : Bank G a) :
    ∃ n, Piece enc k b A X (piece enc k A X) n ∧ n ≤ 2*X.card+1 := by
  obtain ⟨n,h,u⟩ := detailed_piece enc tree surj moves atoms pos live ok A
  exact ⟨n,⟨h,scout s h.1 tree surj moves live ok⟩,u⟩

end High

end Rankwidth
end
