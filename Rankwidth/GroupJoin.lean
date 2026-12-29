module

public import Rankwidth.SingletonSweep
public import Rankwidth.SplitJoin

/-! Transport a join along the induced bijection of the groups
that occur. Only the tables on the groups themselves are used. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}

namespace Bank
variable (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
  {A : Bank G a} {B : Bank H b} {U S : Finset D}

variable [Fintype D] [Fintype E] {I J : Type} [DecidableEq I] [DecidableEq J]
  {c : D → I} {d : E → J} {w : ℕ}

def CanJoin (G : Graph V C) (a : V → D) (S : Finset D) (c : D → I) (w : ℕ) :=
  (expand a S).Nonempty ∧ BoundedUnions (rectangle G.edge (expand a S) (expand a S))
    (fun x : ↥(expand a S) => c (a x)) w

def groups (A : Bank G a) (S : Finset D) (c : D → I)
    (h : CanJoin G a S c w) : PieceTable G (expand a S) :=
  Used.join (c ∘ a) h.1 (fun i => PieceTable.castSet (used_color i.val)
    (A (S ∩ expand c {i.val}))) enc h.2

omit [Fintype D] [Fintype E] in
theorem cast_at {S' : Finset E} (eq : S.map p.toEmbedding = S') {Z : Finset V} {T : Finset W}
    (l : expand a S = Z) (r : expand b S' = T) (ok : At e p A B S) :
    Aligned e (PieceTable.castSet l (A S)) (PieceTable.castSet r (B S')) := by
  subst S'
  exact Aligned.castSet l r ok

include iso atoms

theorem groups_map (u : I ≃ J) (colors : ∀ x, d (p x) = u (c x))
    (h : CanJoin G a S c w) (h' : CanJoin H b (S.map p.toEmbedding) d w)
    (ok : ∀ i ∈ S.image c, At e p A B (S ∩ expand c {i})) :
    Aligned e (groups enc A S c h) (groups enc B (S.map p.toEmbedding) d h') := by
  let X := expand a S
  let Y := expand b (S.map p.toEmbedding)
  have sets (x) : x ∈ X ↔ e x ∈ Y := by simp [X,Y,mem_expand,atoms]
  have move (x) : d (b (e x)) = u (c (a x)) := by rw [atoms,colors]
  have same (i) : i ∈ X.image (c ∘ a) ↔ u i ∈ Y.image (d ∘ b) := by
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨e x,(sets _).mp hx,move x⟩
    · intro m
      obtain ⟨y,hy,eq⟩ := mem_image.mp m
      obtain ⟨x,rfl⟩ := e.surjective y
      exact mem_image.mpr ⟨x,(sets _).mpr hy,u.injective ((move x).symm.trans eq)⟩
  apply Used.join_map enc iso sets _ _ _ _ _ _ (u.subtypeEquiv same)
  · exact fun x _ => move _
  · intro i
    apply cast_at _ _ _ (ok i.val (active_image i.property))
    change (S ∩ expand c {i.val}).map p.toEmbedding = S.map p.toEmbedding ∩ expand d {u i.val}
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp [mem_expand,colors]

end Bank
end Rankwidth
end
