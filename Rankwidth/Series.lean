module

public import Rankwidth.ListOrders

/-! Each later sweep is run on traces. At every stage the required
leaves are exactly intersections with the remaining sweep leaves.
Take the minimum over the choices of the reference list. -/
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
variable {f : Finset D → ℕ} {g : Finset E → ℕ} {m : Families D} {n : Families E}
  {l : ∀ S, Listings D (m S)} {r : ∀ S, Listings E (n S)} {k : ℕ}


def series (f : Finset D → ℕ) (k : ℕ) (l : ∀ S, Listings D (m S)) (S : Finset D)
    (A : Bank G a) : List (List (Finset D)) → Bank G a
  | [] => A
  | P :: rest => run enc f k l (series f k l S A rest) P S

theorem sweep_same {x y : D} {L : List (Finset D)} (h : y ∈ sweep f k m x L S) :
    sweep f k m y L S = sweep f k m x L S := by
  induction L generalizing S with
  | nil => rfl
  | cons T L ih =>
    simp only [sweep] at h ⊢
    have u := sweep_part _ _ _ _ _ _ h
    rw [side_same (repair_part _ _ _ _ _ _ u),repair_same u]
    exact ih h

include iso atoms

theorem series_map (rel : Follows p f g l r) (Z : List (List (Finset D))) (sub : U ⊆ S)
    (ok : ∀ x ∈ U, At e p A B (U ∩ partition f k m S id Z.toFinset x)) :
    At e p (series enc f k l S A Z)
      (series enc g k r (S.map p.toEmbedding) B (Z.map (reindex p))) U := by
  induction Z generalizing U with
  | nil =>
    rcases U.eq_empty_or_nonempty with h | ⟨x,h⟩
    · subst U; exact empty iso atoms _ _
    · simpa [series,partition,block,inter_eq_left.mpr sub] using ok x h
  | cons P Z ih =>
    rw [series,List.map_cons,series]
    apply run_map enc iso atoms rel _ sub
    intro x hx
    apply ih (inter_subset_left.trans sub)
    intro y hy
    obtain ⟨m,n⟩ := mem_inter.mp hy
    have h := ok y m
    rw [List.toFinset_cons,partition,block_insert] at h
    simp only [id_eq,sweep_same n] at h
    rw [inter_assoc,inter_comm (sweep ..)]
    exact h

def merge {F : Finset (Finset D)} (f : Finset D → ℕ) (k : ℕ)
    (l : ∀ S, Listings D (m S)) (A : Bank G a) (L : Listings D F) : Bank G a :=
  fun S =>
    have : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
    PieceTable.best enc ↥L.orders (fun i => series enc f k l S A (L.sequence i.val) S)

theorem merge_map (rel : Follows p f g l r)
    {F : Finset (Finset D)} {J : Finset (Finset E)} (L : Listings D F) (R : Listings E J)
    (change : R.orders = L.orders.image (reindex p))
    (ok : ∀ x ∈ S, At e p A B (partition f k m S id L.orders x)) :
    At e p (merge enc f k l A L) (merge enc g k r B R) S := by
  have align (i : ↥L.orders) (j : ↥R.orders) (eq : reindex p i.val = j.val) :
      At e p (series enc f k l S A (L.sequence i.val))
        (series enc g k r (S.map p.toEmbedding) B (R.sequence j.val)) S := by
    rw [← eq,Listings.sequence_map p L R change]
    apply series_map enc iso atoms rel _ (Subset.refl _)
    intro x hx
    rw [L.sequence_full i.property,inter_eq_right.mpr (show partition f k m S id L.orders x ⊆ S
      from filter_subset _ _)]
    exact ok x hx
  have : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
  have : Nonempty ↥R.orders := nonempty_coe_sort.mpr R.live
  unfold At merge
  apply PieceTable.best_map
  · intro i
    exact ⟨⟨_,change.symm ▸ mem_image_of_mem (reindex p) i.property⟩,align _ _ rfl⟩
  · intro j
    obtain ⟨i,m,h⟩ := mem_image.mp (change ▸ j.property : j.val ∈ L.orders.image (reindex p))
    exact ⟨⟨i,m⟩,align _ _ h⟩

end Bank
end Rankwidth
end
