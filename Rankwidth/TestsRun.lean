module

public import Rankwidth.Banks

/-! Evaluate a list of tests in reverse, from child tables to the
parent. Repeated tests and empty sides have no special requirements. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}

abbrev reindex (p : D ≃ E) (L : List (Finset D)) := L.map (fun T => T.map p.toEmbedding)

structure Listings (D : Type) [DecidableEq D] (F : Finset (Finset D)) where
  orders : Finset (List (Finset D))
  live : orders.Nonempty
  full : ∀ L ∈ orders, L.toFinset = F

namespace Bank
variable (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
  {A : Bank G a} {B : Bank H b} {U S : Finset D}

def tests : List (Finset D) → Bank G a → Bank G a
  | [],A => A
  | T :: L,A => divide enc T (tests L A)

include iso atoms

theorem tests_map (L : List (Finset D))
    (ok : ∀ x ∈ S, At e p A B (cell S L.toFinset x)) :
    At e p (tests enc L A) (tests enc (reindex p L) B) S := by
  induction L generalizing S with
  | nil =>
    rcases S.eq_empty_or_nonempty with h | ⟨x,m⟩
    · subst S; exact empty iso atoms _ _
    · simpa [tests,reindex,cell] using ok x m
  | cons T L ih =>
    simp only [tests,reindex,List.map_cons]
    apply divide_side enc iso atoms
    intro x m
    apply ih
    intro y n
    obtain ⟨hy,e⟩ := (side_spec ..).mp n
    have eq : cell (side S T x) L.toFinset y = cell S (T :: L).toFinset y := by
      rw [List.toFinset_cons,cell_insert]
      ext z
      simp only [side_spec,cell,mem_filter,e]
      tauto
    rw [eq]
    exact ok y hy

def allTests {F : Finset (Finset D)} (L : Listings D F) (A : Bank G a) : Bank G a :=
  fun S =>
    have : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
    PieceTable.best enc ↥L.orders (fun i => tests enc i.val A S)

theorem allTests_map {F : Finset (Finset D)} {J : Finset (Finset E)}
    (L : Listings D F) (K : Listings E J)
    (change : K.orders = L.orders.image (reindex p))
    (ok : ∀ x ∈ S, At e p A B (cell S F x)) :
    At e p (allTests enc L A) (allTests enc K B) S := by
  classical
  have align (l : ↥L.orders) (r : ↥K.orders) (h : reindex p l.val = r.val) :
      Aligned e (tests enc l.val A S) (tests enc r.val B (S.map p.toEmbedding)) := by
    rw [← h]
    apply tests_map enc iso atoms
    rw [L.full _ l.property]
    exact ok
  have : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
  have : Nonempty ↥K.orders := nonempty_coe_sort.mpr K.live
  unfold At allTests
  apply PieceTable.best_map
  · intro l
    exact ⟨⟨_,change.symm ▸ mem_image_of_mem (reindex p) l.property⟩,align _ _ rfl⟩
  · intro r
    obtain ⟨l,m,h⟩ := mem_image.mp (change ▸ r.property : r.val ∈ L.orders.image (reindex p))
    exact ⟨⟨l,m⟩,align _ _ h⟩

end Bank
end Rankwidth
end
