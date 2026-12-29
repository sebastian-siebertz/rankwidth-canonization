module

public import Rankwidth.Alternatives

/-! A bank supplies tables at the leaves of a trace. We use a total
function for convenience. A transport theorem specifies exactly
which of its entries a calculation can inspect. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}

abbrev Bank (G : Graph V C) (a : V → D) := ∀ S : Finset D, PieceTable G (expand a S)

namespace Bank
variable {S T : Finset D}

def At (e : V ≃ W) (p : D ≃ E) (A : Bank G a) (B : Bank H b) (S : Finset D) :=
  Aligned e (A S) (B (S.map p.toEmbedding))

theorem zero {X : Finset V} {Y : Finset W} {i j m n : ℕ}
    (A : Table G X i m) (B : Table H Y j n) (eq : i = j) (x : m = 0) (y : n = 0) :
    Aligned e A B := by
  subst j m n
  apply Aligned.of_match
  intro u v _
  rcases A.entry u with ⟨⟨_,_,_,_⟩,_⟩
  rcases B.entry v with ⟨⟨_,_,_,_⟩,_⟩
  exact (Entry.mk.injEq ..).mpr ⟨(Graph.mk.injEq ..).mpr
    ⟨Matrix.ext (fun i => Fin.elim0 i),funext fun i => Fin.elim0 i⟩,funext fun i => Fin.elim0 i⟩

theorem empty (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (A : Bank G a) (B : Bank H b) : At e p A B ∅ := by
  apply zero
  · rw [expand_transport e p atoms,iso.rank]
  · simp [expand]
  · simp [expand]

def divide (enc : C ↪ ℕ) (T : Finset D) (A : Bank G a) : Bank G a :=
  fun S =>
    have dis : Disjoint (expand a (S ∩ T)) (expand a (S \ T)) := by
      exact disjoint_left.mpr fun _ m n =>
        (mem_sdiff.mp (mem_expand.mp n)).2 (mem_inter.mp (mem_expand.mp m)).2
    have eq : expand a (S ∩ T) ∪ expand a (S \ T) = expand a S := by
      ext x
      simp only [mem_union,mem_expand,mem_inter,mem_sdiff]
      tauto
    PieceTable.castSet eq (PieceTable.combine enc (A (S ∩ T)) (A (S \ T)) dis)

theorem divide_map (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (A : Bank G a) (B : Bank H b) (S T : Finset D)
    (left : At e p A B (S ∩ T)) (right : At e p A B (S \ T)) :
    At e p (divide enc T A) (divide enc (T.map p.toEmbedding) B) S := by
  unfold At at *
  rw [map_inter] at left
  rw [map_sdiff] at right
  apply Aligned.castSet
  exact PieceTable.combine_map enc iso (by intro x; simp [mem_expand,atoms])
    (by intro x; simp [mem_expand,atoms]) left right _ _

theorem divide_side (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (A : Bank G a) (B : Bank H b) (S T : Finset D)
    (ok : ∀ x ∈ S, At e p A B (side S T x)) :
    At e p (divide enc T A) (divide enc (T.map p.toEmbedding) B) S := by
  apply divide_map enc iso atoms
  · rcases (S ∩ T).eq_empty_or_nonempty with h | ⟨x,m⟩
    · rw [h]; exact empty iso atoms _ _
    · obtain ⟨l,r⟩ := mem_inter.mp m
      simpa [side,r] using ok x l
  · rcases (S \ T).eq_empty_or_nonempty with h | ⟨x,m⟩
    · rw [h]; exact empty iso atoms _ _
    · obtain ⟨l,r⟩ := mem_sdiff.mp m
      simpa [side,r] using ok x l

end Bank
end Rankwidth
end
