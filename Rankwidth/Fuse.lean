module

public import Rankwidth.OnPieceMap

/-! Binary joins, including tests whose trace does not divide the
current set. Both size and port dimension are read from the piece. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {X : Finset V} {Y : Finset W} {c : V → D} {d : W → E} {b : ℕ} {e : V ≃ W}

variable {L R : Finset V} {P Q : Finset W} {i j k l n m t u : ℕ}

def Table.withSize (A : Table G X i n) (eq : n = m) : Table G X i m := eq ▸ A

theorem Aligned.withSize {A : Table G X i n} {B : Table H Y j m} (ok : Aligned e A B)
    (x : n = t) (y : m = u) : Aligned e (A.withSize x) (B.withSize y) := by
  subst t u
  exact ok

def Table.fuse (enc : C ↪ ℕ) (A : Table G L i n) (B : Table G R j m)
    (il : Nonempty (Index G L i)) (ir : Nonempty (Index G R j))
    (hl : L.Nonempty) (hr : R.Nonempty) (dis : Disjoint L R) (z : ℕ) :
    Table G (L ∪ R) z (n+m) :=
  (binary A B finSumFinEquiv dis hl hr il ir).select enc

theorem Aligned.fuse (enc : C ↪ ℕ) (iso : Iso G H e)
    (left : ∀ x, x ∈ L ↔ e x ∈ P) (right : ∀ x, x ∈ R ↔ e x ∈ Q)
    {A : Table G L i n} {B : Table G R j m} {A' : Table H P k t} {B' : Table H Q l u}
    (a : Aligned e A A') (b : Aligned e B B')
    (il : Nonempty (Index G L i)) (ir : Nonempty (Index G R j))
    (ip : Nonempty (Index H P k)) (iq : Nonempty (Index H Q l))
    (hl : L.Nonempty) (hr : R.Nonempty) (dis : Disjoint L R)
    (hp : P.Nonempty) (hq : Q.Nonempty) (sep : Disjoint P Q) {z w : ℕ} (rank : z = w) :
    Aligned e (A.fuse enc B il ir hl hr dis z) (A'.fuse enc B' ip iq hp hq sep w) := by
  subst w
  cases a with
  | of_match l =>
    cases b with
    | of_match r =>
      apply Aligned.of_match
      intro x y h
      exact Candidates.select_eq _ enc _ x y (binaryPool_eq iso left right l r _ h)

namespace PieceTable

def combine (enc : C ↪ ℕ) (A : PieceTable G L) (B : PieceTable G R)
    (dis : Disjoint L R) : PieceTable G (L ∪ R) :=
  if hl : L.Nonempty then
    if hr : R.Nonempty then
      (Table.fuse enc A B (index_live G L) (index_live G R) hl hr dis
        (cutRank G.edge (L ∪ R))).withSize (card_union_of_disjoint dis).symm
    else castSet (by simp [not_nonempty_iff_eq_empty.mp hr]) A
  else castSet (by simp [not_nonempty_iff_eq_empty.mp hl]) B

theorem combine_map (enc : C ↪ ℕ) (iso : Iso G H e)
    (left : ∀ x, x ∈ L ↔ e x ∈ P) (right : ∀ x, x ∈ R ↔ e x ∈ Q)
    {A : PieceTable G L} {B : PieceTable G R} {A' : PieceTable H P} {B' : PieceTable H Q}
    (a : Aligned e A A') (b : Aligned e B B') (dis : Disjoint L R) (sep : Disjoint P Q) :
    Aligned e (combine enc A B dis) (combine enc A' B' sep) := by
  have mapped {S : Finset V} {T : Finset W} (h : ∀ x, x ∈ S ↔ e x ∈ T) :
      S.map e.toEmbedding = T := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using h x
  have pl : P.Nonempty ↔ L.Nonempty := by rw [← mapped left,map_nonempty]
  have qr : Q.Nonempty ↔ R.Nonempty := by rw [← mapped right,map_nonempty]
  rw [combine,combine]
  by_cases hl : L.Nonempty
  · rw [dite_eq_left hl,dite_eq_left (pl.mpr hl)]
    by_cases hr : R.Nonempty
    · rw [dite_eq_left hr,dite_eq_left (qr.mpr hr)]
      apply Aligned.withSize
      apply Aligned.fuse enc iso left right a b
      rw [← mapped (S := L ∪ R) (T := P ∪ Q) (by intro x; simp [left,right]),iso.rank]
    · rw [dite_eq_right hr,dite_eq_right (mt qr.mp hr)]
      exact Aligned.castSet _ _ a
  · rw [dite_eq_right hl,dite_eq_right (mt pl.mp hl)]
    exact Aligned.castSet _ _ b

end PieceTable
end Rankwidth
end
