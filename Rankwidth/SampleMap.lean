module

public import Rankwidth.FarRule

/-! No particular enumeration of fair cuts is required. All balls
are transported, and every nonempty ball uses a distance that
actually occurs. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D E : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {M N P Q : Matrix V V Bit}
  {e : V ≃ V} {p : D ≃ E} {X : Finset D} {k : ℕ}

variable {w : D → ℕ} {u : E → ℕ} {L : List (Finset D)} {R : List (Finset E)}

theorem sample_map (edge : ∀ x y, N (e x) (e y) = M x y) (atoms : ∀ i, b (e i) = p (a i))
    (wt : ∀ x, u (p x) = w x) (X : Finset D) (k : ℕ) :
    (sample N b (X.map p.toEmbedding) u k).Perm (reindex p (sample M a X w k)) := by
  classical
  have nd : (sample M a X w k).Nodup := nodup_toList _
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    (nd.map (f := fun S => S.map p.toEmbedding) (fun _ _ h => map_injective _ h))).mpr
  intro T
  rw [← map_back p T]
  let S := T.map p.symm.toEmbedding
  have fair : Fair (X.map p.toEmbedding) u (S.map p.toEmbedding) ↔ Fair X w S := by
    simp only [Fair,← map_inter,← map_sdiff,total_map p wt]
  change S.map p.toEmbedding ∈ sample _ _ _ _ _ ↔ S.map p.toEmbedding ∈ reindex p _
  simp [sample,reindex,atom_rank e p edge atoms,fair]

theorem distance_map (sets : R.Perm (reindex p L)) (x y : D) :
    distance R (p x) (p y) = distance L x y := by
  rw [distance_counts,distance_counts]
  apply (sets.filter _).length_eq.trans
  rw [reindex,List.filter_map,List.length_map]
  simp [Function.comp_def]

theorem ball_map (sets : R.Perm (reindex p L)) (x : D) (i : ℕ) :
    ball R (p x) i = (ball L x i).map p.toEmbedding := by
  ext y
  obtain ⟨z,rfl⟩ := p.surjective y
  simp [ball,distance_map sets]

theorem ball_threshold (L : List (Finset D)) (x : D) (i : ℕ) :
    ∃ y, ball L x i = ball L x (distance L x y) := by
  have m : x ∈ ball L x i := by simp [ball,distance_counts]
  obtain ⟨y,h,max⟩ := (ball L x i).exists_max_image (distance L x) ⟨x,m⟩
  refine ⟨y,Subset.antisymm ?_ ?_⟩
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _,max z hz⟩
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans (mem_filter.mp h).2⟩

end Rankwidth.Metric
end
