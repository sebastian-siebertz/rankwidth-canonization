module

public import Rankwidth.OnPiece

/-! A parent table transports even if the partition was initially
indexed by different color sets and contains unused colors. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {X : Finset V} {Y : Finset W} {c : V → D} {d : W → E} {b : ℕ} {e : V ≃ W}

theorem Children.align_many [Fintype D] [Fintype E] {p q : D → ℕ} {u w : E → ℕ}
    (A : Children G X c p q) (B : Children H Y d u w) {a : D ≃ E}
    (agree : Agree e a A B) (enc : C ↪ ℕ)
    (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b)
    (h' : BoundedUnions (rectangle H.edge Y Y) (fun y : ↥Y => d y) b) :
    Aligned e (A.many enc h rfl (cutRank G.edge X)) (B.many enc h' rfl (cutRank H.edge Y)) := by
  have sets : Y = X.map e.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (agree.sets x).symm
  have size : Y.card = X.card := by rw [sets,card_map]
  have rank : cutRank H.edge Y = cutRank G.edge X := by rw [sets,agree.iso.rank]
  suffices ∀ m n i j (x : X.card = m) (y : Y.card = n), m = n → i = j →
      Aligned e (A.many enc h x i) (B.many enc h' y j) from
    this _ _ _ _ rfl rfl size.symm rank.symm
  rintro m _ i _ x y rfl rfl
  exact Aligned.of_match (A.many_map enc h x B agree h' y i)

namespace Used

theorem join_map (enc : C ↪ ℕ) (iso : Iso G H e) (sets : ∀ x, x ∈ X ↔ e x ∈ Y)
    (left : X.Nonempty) (right : Y.Nonempty)
    (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b)
    (h' : BoundedUnions (rectangle H.edge Y Y) (fun y : ↥Y => d y) b)
    (A : ∀ i : ↥(X.image c), PieceTable G (child X c i.val))
    (B : ∀ j : ↥(Y.image d), PieceTable H (child Y d j.val))
    (a : ↥(X.image c) ≃ ↥(Y.image d))
    (change : ∀ x, ∀ hx : x ∈ X, d (e x) = (a ⟨c x,mem_image_of_mem _ hx⟩).val)
    (agree : ∀ i, Aligned e (A i) (B (a i))) :
    Aligned e (join c left A enc h) (join d right B enc h') := by
  apply Children.align_many _ _ (a := a)
  refine ⟨iso,sets,?_,?_⟩
  · intro x m
    apply Subtype.ext
    rw [val d right _ ((sets _).mp m),change _ m]
    exact congrArg (fun i => (a i).val) (Subtype.ext (val c left x m).symm)
  · rintro i _ rfl
    exact Aligned.castSet (same c left i) (same d right (a i)) (agree i)

end Used
end Rankwidth
end
