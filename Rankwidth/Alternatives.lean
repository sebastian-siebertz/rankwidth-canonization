module

public import Rankwidth.Fuse

/-! Minimize separately at each index, allowing ties and repeated
alternatives. A correspondence in both directions suffices. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {X : Finset V} {Y : Finset W} {c : V → D} {d : W → E} {b : ℕ} {e : V ≃ W}

variable {q n k m : ℕ}

theorem Aligned.matches {A : Table G X q n} {B : Table H Y q n}
    (h : Aligned e A B) : Matches e A B := by cases h; assumption

structure Alternatives (G : Graph V C) (X : Finset V) (q n : ℕ) where
  allowed : Set (Table G X q n)
  live : allowed.Nonempty

namespace Alternatives

variable (A : Alternatives G X q n) (B : Alternatives H Y k m)

def pools : Candidates G X q n where
  pool i := {x | ∃ u ∈ A.allowed, u.entry i = x}
  live i := by
    obtain ⟨u,h⟩ := A.live
    exact ⟨_,u,h,rfl⟩
  valid i := by
    rintro _ ⟨u,_,rfl⟩
    exact u.sound i

def choose (enc : C ↪ ℕ) := A.pools.select enc

theorem choose_map (enc : C ↪ ℕ)
    (forth : ∀ u ∈ A.allowed, ∃ v ∈ B.allowed, Aligned e u v)
    (back : ∀ v ∈ B.allowed, ∃ u ∈ A.allowed, Aligned e u v) :
    Aligned e (A.choose enc) (B.choose enc) := by
  obtain ⟨u,r⟩ := A.live
  obtain ⟨v,s,a⟩ := forth u r
  cases a with
  | of_match h =>
    apply Aligned.of_match
    intro i j names
    apply Candidates.select_eq
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨w,hw,eq⟩ := forth p hp
      exact ⟨w,hw,(eq.matches i j names).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨p,hp,eq⟩ := back w hw
      exact ⟨p,hp,eq.matches i j names⟩

end Alternatives

namespace PieceTable

def best (enc : C ↪ ℕ) (I : Type) [Nonempty I] (A : I → PieceTable G X) : PieceTable G X :=
  (Alternatives.mk (Set.range A) (Set.range_nonempty A)).choose enc

theorem best_map (enc : C ↪ ℕ) (I J : Type) [Nonempty I] [Nonempty J]
    (A : I → PieceTable G X) (B : J → PieceTable H Y)
    (forth : ∀ i, ∃ j, Aligned e (A i) (B j))
    (back : ∀ j, ∃ i, Aligned e (A i) (B j)) :
    Aligned e (best enc I A) (best enc J B) := by
  apply Alternatives.choose_map
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,h⟩ := forth i
    exact ⟨_,⟨j,rfl⟩,h⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,h⟩ := back j
    exact ⟨_,⟨i,rfl⟩,h⟩

end PieceTable
end Rankwidth
end
