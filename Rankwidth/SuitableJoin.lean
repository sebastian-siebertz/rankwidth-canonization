module

public import Rankwidth.GroupJoin

/-! The covering branch only asks for the tables of the common
cells. Test names are carried by the induced map on sets of atoms. -/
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

variable [Fintype D] [Fintype E] {k : ℕ}

include iso atoms

omit [Fintype D] [Fintype E] in
theorem can_map {I J : Type} [DecidableEq I] [DecidableEq J] {c : D → I} {d : E → J}
    (u : I ≃ J) (colors : ∀ x, d (p x) = u (c x)) (h : CanJoin G a S c k) :
    CanJoin H b (S.map p.toEmbedding) d k := by
  let X := expand a S
  let Y := expand b (S.map p.toEmbedding)
  let v : ↥X ≃ ↥Y := e.subtypeEquiv (by intro x; simp [X,Y,mem_expand,atoms])
  refine ⟨by rw [expand_transport e p atoms,map_nonempty]; exact h.1,?_⟩
  intro L
  let U := expand (fun x : ↥X => c (a x)) (L.map u.symm.toEmbedding)
  have eq : expand (fun y : ↥Y => d (b y)) L = U.map v.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := v.surjective y
    rw [mem_map_equiv,v.symm_apply_apply,mem_expand,mem_expand]
    change d (b (e x)) ∈ L ↔ _
    simp [atoms,colors]
  have edge (i j) : rectangle H.edge Y Y (v i) (v j) = rectangle G.edge X X i j := iso.edge i j
  rw [eq,rank_transport v edge]
  exact h.2 _

def coverGroup (G : Graph V C) (a : V → D) (S : Finset D) :=
  cell S (largestSides (cutRank G.edge ∘ expand a) S)

open Classical in
def cover (k : ℕ) (A : Bank G a) : Bank G a :=
  fun S => if h : CanJoin G a S (coverGroup G a S) (3*k) then
    groups enc A S (coverGroup G a S) h else A S

theorem cover_map (h : CanJoin G a S (coverGroup G a S) (3*k))
    (ok : ∀ x ∈ S, At e p A B (coverGroup G a S x)) :
    At e p (cover enc k A) (cover enc k B) S := by
  let u : Finset D ≃ Finset E :=
    ⟨fun T => T.map p.toEmbedding,fun T => T.map p.symm.toEmbedding,map_back p.symm,map_back p⟩
  have move (x) : coverGroup H b (S.map p.toEmbedding) (p x) = u (coverGroup G a S x) := by
    rw [coverGroup,largest_transport p (atom_rank e p iso.edge atoms),cell_map]
    rfl
  have h' := can_map iso atoms u move h
  rw [At,cover,cover,dite_eq_left h,dite_eq_left h']
  apply groups_map enc iso atoms u move
  intro i m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  have eq : S ∩ expand (coverGroup G a S) {coverGroup G a S x} = coverGroup G a S x := by
    ext y
    rw [mem_inter,mem_expand,mem_singleton]
    constructor
    · rintro ⟨hy,e⟩
      rw [← e]
      exact mem_cell.mpr ⟨hy,fun _ _ => Iff.rfl⟩
    · intro hy
      exact ⟨(mem_cell.mp hy).1,cell_same hy⟩
  rw [eq]
  exact ok x hx

end Bank
end Rankwidth
end
