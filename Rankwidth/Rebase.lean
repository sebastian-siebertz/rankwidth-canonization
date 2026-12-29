module

public import Rankwidth.TangleMap
public import Rankwidth.Schedule

/-! Tables move between a contracted call and its parent by equality of the underlying vertex sets. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem Aligned.uncast {S T U W : Finset V} (s : S = U) (t : T = W)
    {A : PieceTable G S} {B : PieceTable H T}
    (ok : Aligned e (PieceTable.castSet s A) (PieceTable.castSet t B)) : Aligned e A B := by
  subst U W
  exact ok

theorem PieceTable.undo {S T : Finset V} (h : S = T) (v : PieceTable G S) :
    PieceTable.castSet h.symm (PieceTable.castSet h v) = v := by subst T; rfl

namespace PiecesOf
variable {L : Finset (Finset D)}

def spread (U : Finset ↥(ground X L)) := U.biUnion Subtype.val

omit [DecidableEq V] in
theorem spreadEq (P : PiecesOf X L) (a : V → D) (U : Finset ↥(ground X L)) :
    expand (P.contract a) U = expand a (spread U) := by
  ext x
  rw [mem_expand,mem_expand,spread,mem_biUnion]
  exact ⟨fun h => ⟨_,h,(P.contract_eq a x _).mp rfl⟩,
    fun ⟨B,h,m⟩ => (P.contract_eq a x B).mpr m ▸ h⟩

def lift (P : PiecesOf X L) (A : Bank G a) : Bank G (P.contract a) :=
  fun U => PieceTable.castSet (P.spreadEq a U).symm (A (spread U))

def push (P : PiecesOf X L) (a : V → D) (v : PieceTable G (expand a X)) :
    PieceTable G (expand (P.contract a) (region X L)) :=
  PieceTable.castSet (P.support a).symm v

def lower (P : PiecesOf X L) (a : V → D)
    (v : PieceTable G (expand (P.contract a) (region X L))) :
    PieceTable G (expand a X) := PieceTable.castSet (P.support a) v

theorem push_lower (P : PiecesOf X L) (a : V → D)
    (v : PieceTable G (expand (P.contract a) (region X L))) : P.push a (P.lower a v) = v := by
  exact PieceTable.undo (P.support a) v

end PiecesOf

end Rankwidth
end
