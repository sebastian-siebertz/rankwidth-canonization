module

public import Rankwidth.SweepRun

/-! Number the tests by a reference list. Sort the resulting lists of
integers, then undo the numbering. This visits every listed sweep and
uses no extra order on the vertices. -/
@[expose] public section
namespace Rankwidth.Listings
open Finset
variable {D E : Type} [DecidableEq D] [DecidableEq E] {F : Finset (Finset D)}
  {J : Finset (Finset E)}

def number (P L : List (Finset D)) := L.map (fun T => P.idxOf T)

def restore (P : List (Finset D)) (l : List ℕ) := l.map fun i => P[i]?.getD ∅

theorem inverse {P L : List (Finset D)} (all : L.toFinset = P.toFinset) :
    restore P (number P L) = L := by
  unfold restore number
  rw [List.map_map]
  apply Eq.trans _ (List.map_id L)
  apply List.map_congr_left
  intro T h
  have m := List.mem_toFinset.mp (all ▸ List.mem_toFinset.mpr h : T ∈ P.toFinset)
  have bd := List.idxOf_lt_length_iff.mpr m
  simp only [Function.comp_apply,List.getElem?_eq_getElem bd,List.getElem_idxOf bd,Option.getD_some,id_eq]

theorem number_map (p : D ≃ E) (P L : List (Finset D)) :
    number (reindex p P) (reindex p L) = number P L := by
  unfold number reindex
  rw [List.map_map]
  apply List.map_congr_left
  intro T _
  simp only [Function.comp_apply]
  induction P with
  | nil => simp
  | cons x xs ih => simp [List.idxOf_cons,ih]

omit [DecidableEq D] [DecidableEq E] in
theorem restore_map (p : D ≃ E) (P : List (Finset D)) (l : List ℕ) :
    restore (reindex p P) l = reindex p (restore P l) := by
  unfold restore reindex
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  rw [List.getElem?_map]
  cases h : P[i]? <;> simp [h]

def sequence (L : Listings D F) (P : List (Finset D)) :=
  ((L.orders.image (number P)).sort (· ≤ ·)).map (restore P)

theorem sequence_full (L : Listings D F) {P} (h : P ∈ L.orders) :
    (L.sequence P).toFinset = L.orders := by
  rw [sequence,List.toFinset_map,sort_toFinset,image_image]
  exact image_congr (g := id) (fun x m => inverse ((L.full _ m).trans (L.full _ h).symm)) |>.trans
    image_id

theorem sequence_size (L : Listings D F) (P) :
    (L.sequence P).length ≤ L.orders.card := by
  rw [sequence,List.length_map,length_sort]
  exact card_image_le

theorem sequence_map (p : D ≃ E) (L : Listings D F) (R : Listings E J)
    (change : R.orders = L.orders.image (reindex p)) (P : List (Finset D)) :
    R.sequence (reindex p P) = (L.sequence P).map (reindex p) := by
  unfold sequence
  rw [change,image_image,show number (reindex p P) ∘ reindex p = number P from
      funext (number_map p P),List.map_map]
  exact List.map_congr_left (fun x _ => restore_map p P x)

end Rankwidth.Listings
