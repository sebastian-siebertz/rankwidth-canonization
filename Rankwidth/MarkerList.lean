module

public import Rankwidth.MarkerWords

/-! A choice of basis fixes a list containing all marker tests.
Different descriptions can give the same cut. A repeated test cannot
split a part a second time. -/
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

open Classical in
def lookup (i : Index G (expand a X) q) (w : Code q) :=
  if h : ∃ U, Gives i w U then some h.choose else none

theorem lookup_some {w : Code q} : lookup i w = some Y ↔ Gives i w Y := by
  classical
  rw [lookup]
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun m => unique h.choose_spec m⟩
  · next h => exact iff_of_false (by simp) (fun m => h ⟨Y,m⟩)

def sequence (i : Index G (expand a X) q) := univ.toList.filterMap (lookup i)

theorem sequence_size (i : Index G (expand a X) q) :
    (sequence i).length ≤ 2^(2*q^2+q) := by
  apply (List.length_filterMap_le ..).trans
  rw [length_toList,card_univ,code_size]

theorem sequence_full (rank : cutRank G.edge (expand a X) = q)
    (i : Index G (expand a X) q) : (sequence i).toFinset = markerFamily G.edge a X := by
  ext U
  simp only [sequence,List.mem_toFinset,List.mem_filterMap,mem_toList,mem_univ,true_and,lookup_some]
  exact ⟨fun ⟨_,m⟩ => m.1,covered rank i⟩

theorem gives_map (iso : Iso G H e) (atoms : ∀ x, b (e x) = p (a x))
    (names : Across e i j) (w : Code q) (Y : Finset D) :
    Gives j w (Y.map p.toEmbedding) ↔ Gives i w Y := by
  have eq := cost_map iso atoms names w
  have same : Y.map p.toEmbedding ∈ markerFamily H.edge b (X.map p.toEmbedding) ↔
      Y ∈ markerFamily G.edge a X := by
    rw [marker_transport e p iso.edge atoms,mapTests,mem_image]
    simp
  unfold Gives
  rw [same]
  apply and_congr_right
  intro _
  constructor
  · intro l
    refine ⟨map_subset_map.mp l.sub,?_,?_⟩
    · intro Z h
      rw [← eq,← eq]
      exact l.opt _ (map_subset_map.mpr h)
    · intro Z h m
      rw [← eq,← eq] at m
      exact map_subset_map.mp (l.least _ (map_subset_map.mpr h) m)
  · intro l
    refine ⟨map_subset_map.mpr l.sub,?_,?_⟩
    · intro Z h
      rw [← map_back p Z] at h ⊢
      rw [eq,eq]
      exact l.opt _ (map_subset_map.mp h)
    · intro Z h m
      rw [← map_back p Z] at h m ⊢
      rw [eq,eq] at m
      exact map_subset_map.mpr (l.least _ (map_subset_map.mp h) m)

theorem sequence_map (iso : Iso G H e) (atoms : ∀ x, b (e x) = p (a x))
    (names : Across e i j) : sequence j = reindex p (sequence i) := by
  rw [sequence,sequence,reindex,List.map_filterMap]
  apply List.filterMap_congr rfl
  intro w _
  have eq (Y : Finset D) : lookup j w = some (Y.map p.toEmbedding) ↔ lookup i w = some Y := by
    rw [lookup_some,lookup_some,gives_map iso atoms names]
  cases h : lookup i w with
  | none =>
    cases l : lookup j w with
    | none => rfl
    | some Z =>
      have t := (eq (Z.map p.symm.toEmbedding)).mp (by rwa [map_back])
      rw [h] at t
      contradiction
  | some Y => exact (eq Y).mpr h

end MarkerOrder
end Rankwidth
end
