module

public import Rankwidth.UnionInputs

/-! Drop colors that are missing on the piece. This also handles the
case of a color that occurs only on the passive atom. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {X : Finset V} {Y : Finset W} {c : V → D} {d : W → E} {b : ℕ} {e : V ≃ W}

abbrev PieceTable (G : Graph V C) (X : Finset V) :=
  Table G X (cutRank G.edge X) X.card

def PieceTable.castSet {Z : Finset V} (s : X = Z) (A : PieceTable G X) :
    PieceTable G Z := s ▸ A

theorem Aligned.castSet {Z : Finset V} {T : Finset W} (s : X = Z) (t : Y = T)
    {A : PieceTable G X} {B : PieceTable H Y} (ok : Aligned e A B) :
    Aligned e (PieceTable.castSet s A) (PieceTable.castSet t B) := by
  subst Z T
  exact ok

namespace Used
variable (c : V → D) (live : X.Nonempty)

def group (live : X.Nonempty) (x : V) : ↥(X.image c) :=
  if h : x ∈ X then ⟨c x,mem_image_of_mem c h⟩ else ⟨(live.image c).choose,(live.image c).choose_spec⟩

omit [Fintype V] in
theorem val (x) (hx : x ∈ X) : (group c live x).val = c x := by simp [group,hx]

omit [Fintype V] in
theorem same (i : ↥(X.image c)) : child X c i.val = child X (group c live) i := by
  ext x
  simp only [child,mem_filter]
  exact and_congr_right (fun m => by rw [← Subtype.val_inj,val c live x m])

omit [Fintype V] in
theorem restrict (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b) :
    BoundedUnions (rectangle G.edge X X) (fun x : ↥X => group c live x) b := by
  intro L
  have eq : expand (fun x : ↥X => group c live x) L =
      expand (fun x : ↥X => c x) (L.image Subtype.val) := by
    ext x
    rw [mem_expand,mem_expand,← val c live x x.property]
    refine ⟨fun m => mem_image_of_mem _ m,?_⟩
    · rintro m
      obtain ⟨y,hy,e⟩ := mem_image.mp m
      exact (Subtype.ext e : y = group c live x) ▸ hy
  rw [eq]
  exact h _

variable (A : ∀ i : ↥(X.image c), PieceTable G (child X c i.val))

def bundle : Children G X (group c live)
    (fun i => cutRank G.edge (child X (group c live) i)) (fun i => (child X (group c live) i).card) where
  table i := PieceTable.castSet (same c live i) (A i)
  live i := index_live _ _
  present i := by
    rw [← same]
    obtain ⟨x,m,h⟩ := mem_image.mp i.property
    exact ⟨x,mem_filter.mpr ⟨m,h⟩⟩

def join (enc : C ↪ ℕ) (h : BoundedUnions (rectangle G.edge X X) (fun x : ↥X => c x) b) :
    PieceTable G X :=
  (bundle c live A).many enc (restrict c live h) rfl _

end Used
end Rankwidth
end
