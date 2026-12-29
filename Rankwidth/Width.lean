module

public import Rankwidth.InitialTables

/-! Use the least positive width. The bound is invariant under relabelling even though the witnessing tree need not be invariant. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem Tree.move (iso : Iso G H e) {S : Finset V} (t : Tree (cutRank G.edge) k S) :
    Tree (cutRank H.edge) k (S.map e.toEmbedding) := by
  induction t with
  | leaf size bd => exact .leaf (by simpa) (by rwa [iso.rank])
  | @fork L R l r dis low ih jh =>
    rw [map_union]
    apply Tree.fork ih jh
    · apply disjoint_left.mpr
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      simpa using (show y ∈ L → y ∉ R from fun h => disjoint_left.mp dis h)
    · rwa [← map_union,iso.rank]

theorem width_exists (G : Graph V C) :
    ∃ k, 0 < k ∧ Tree (cutRank G.edge) k univ := by
  let w := Fintype.card V + 1
  have cap (S : Finset V) : cutRank G.edge S ≤ w := by
    apply (rectangle G.edge S Sᶜ).rank_le_card_height.trans
    simpa [w] using (card_le_univ S).trans (Nat.le_succ _)
  refine ⟨w,Nat.succ_pos _,?_⟩
  suffices all : ∀ S, Tree (cutRank G.edge) w S from all _
  intro S
  induction S using Finset.induction_on with
  | empty => exact .leaf (by simp) (cap _)
  | @insert x S h ih =>
    rw [← singleton_union]
    exact .fork (.leaf (by simp) (cap _)) ih (by simpa) (cap _)

open Classical in
def width (G : Graph V C) := Nat.find (width_exists G)

theorem width_spec (G : Graph V C) :
    0 < width G ∧ Tree (cutRank G.edge) (width G) univ := by
  classical
  exact Nat.find_spec (width_exists G)

theorem width_le (pos : 0 < k) (t : Tree (cutRank G.edge) k univ) : width G ≤ k := by
  classical
  exact Nat.find_min' (width_exists G) ⟨pos,t⟩

theorem Iso.width_le (iso : Iso G H e) : width H ≤ width G := by
  apply Rankwidth.width_le (width_spec G).1
  have t := (width_spec G).2.move iso
  rwa [show (univ : Finset V).map e.toEmbedding = univ from map_univ_of_surjective e.surjective] at t

theorem Iso.width_eq (iso : Iso G H e) : width G = width H :=
  le_antisymm iso.symm.width_le iso.width_le

end Rankwidth
end
