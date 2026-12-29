module

public import Rankwidth.MarkerList

/-! Instantiate the trace theorem with the actual marker tests and
the family of orders produced by all port bases. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}
namespace MarkerOrder
variable {X Y : Finset D} {q : ℕ}
  {i : Index G (expand a X) q} {j : Index H (expand b (X.map p.toEmbedding)) q}

def lists (G : Graph V C) (a : V → D) (X : Finset D) (q : ℕ) :
    Finset (List (Finset D)) := by
  classical
  exact univ.image (fun i : Index G (expand a X) q => sequence i)

theorem mem_lists (L : List (Finset D)) :
    L ∈ lists G a X q ↔ ∃ i : Index G (expand a X) q, sequence i = L := by
  classical
  simp [lists]

theorem lists_bound (rank : cutRank G.edge (expand a X) = q) :
    (lists G a X q).card ≤ 2^(q^2) := by
  classical
  subst q
  unfold lists
  apply card_image_le.trans
  rw [card_univ,← Nat.card_eq_fintype_card]
  exact index_bound _ _

theorem lists_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i)) (q : ℕ) :
    lists H b (X.map p.toEmbedding) q =
      (lists G a X q).image (fun L => L.map (fun S => S.map p.toEmbedding)) := by
  have sets (x) : x ∈ expand a X ↔ e x ∈ expand b (X.map p.toEmbedding) := by
    simp [mem_expand,atms]
  ext L
  constructor
  · intro m
    obtain ⟨j,rfl⟩ := (mem_lists L).mp m
    obtain ⟨i,n⟩ := across_exists iso.symm (U := expand a X) (by intro y; simp [sets]) j
    have same : Across e i j := n.reverse (by intro y; simp [sets])
    exact mem_image.mpr ⟨_,(mem_lists _).mpr ⟨i,rfl⟩,(sequence_map iso atms same).symm⟩
  · intro m
    obtain ⟨K,k,rfl⟩ := mem_image.mp m
    obtain ⟨i,rfl⟩ := (mem_lists K).mp k
    obtain ⟨j,n⟩ := across_exists iso sets i
    exact (mem_lists _).mpr ⟨j,sequence_map iso atms n⟩


def family (G : Graph V C) (a : V → D) (S : Finset D) :
    Listings D (markerFamily G.edge a S) where
  orders := lists G a S (cutRank G.edge (expand a S))
  live := by
    obtain ⟨i⟩ := index_live G (expand a S)
    exact ⟨_,(mem_lists _).mpr ⟨i,rfl⟩⟩
  full := by
    intro L m
    obtain ⟨i,rfl⟩ := (mem_lists _).mp m
    exact sequence_full rfl i

theorem follows (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i)) :
    Bank.Follows p (cutRank G.edge ∘ expand a) (cutRank H.edge ∘ expand b)
      (family G a) (family H b) := by
  refine ⟨atom_rank e p iso.edge atoms,marker_transport e p iso.edge atoms,?_⟩
  intro S
  simp only [family,atom_rank e p iso.edge atoms]
  exact lists_map iso atoms _

end MarkerOrder

namespace Bank
variable (enc : C ↪ ℕ) {k : ℕ} {S : Finset D} {F : Finset (Finset D)}
  {J : Finset (Finset E)} {A : Bank G a} {B : Bank H b}

def swept (k : ℕ) (L : Listings D F) (A : Bank G a) : Bank G a :=
  merge enc (cutRank G.edge ∘ expand a) (3*k) (MarkerOrder.family G a) A L

theorem swept_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (L : Listings D F) (R : Listings E J)
    (change : R.orders = L.orders.image (reindex p))
    (ok : ∀ x ∈ S, At e p A B (subdivision G a S k L.orders x)) :
    At e p (swept enc k L A) (swept enc k R B) S :=
  merge_map enc iso atoms (MarkerOrder.follows iso atoms) L R change ok

theorem markers_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (ok : ∀ x ∈ S, At e p A B (cell S (markerFamily G.edge a S) x)) :
    At e p (allTests enc (MarkerOrder.family G a S) A)
      (allTests enc (MarkerOrder.family H b (S.map p.toEmbedding)) B) S :=
  allTests_map enc iso atoms _ _ ((MarkerOrder.follows iso atoms).orders S) ok

end Bank
end Rankwidth
end
