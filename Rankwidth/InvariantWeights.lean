module

public import Rankwidth.Distribution

/-! Changing the names of the atoms carries the entire list of optima
to the corresponding list. Consequently even intermediate integer weights
are unchanged at corresponding atoms. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {w : V → ℕ} {v : W → ℕ} {j : ℕ} (e : V ≃ W)

def pairs : Pair V ≃ Pair W := e.finsetCongr.prodCongr e.finsetCongr

theorem cover_map (z : Pair V) : covered (pairs e z) = (covered z).map e.toEmbedding := by
  simp [pairs,covered,map_union]

theorem votes_map (F : Finset (Pair V)) (x : V) :
    votes (F.map (pairs e).toEmbedding) (e x) = votes F x := by
  unfold votes
  have eq : ((F.map (pairs e).toEmbedding).filter fun z => e x ∉ covered z) =
      (F.filter fun z => x ∉ covered z).map (pairs e).toEmbedding := by
    ext z
    obtain ⟨y,rfl⟩ := (pairs e).surjective z
    simp [cover_map]
  rw [eq,card_map]

omit [DecidableEq V] [DecidableEq W] in
theorem total_map (same : ∀ x, v (e x) = w x) (X : Finset V) :
    total (X.map e.toEmbedding) v = total X w := by
  simp only [total,sum_map,Equiv.toEmbedding_apply,same]

theorem missing_map (same : ∀ x, v (e x) = w x) (X S : Finset V) :
    missing (X.map e.toEmbedding) v (S.map e.toEmbedding) = missing X w S := by
  unfold missing
  rw [← map_sdiff]
  exact total_map e same _

theorem stop_map (same : ∀ x, v (e x) = w x) (B : ℕ) (X : Finset V) (F : Finset (Pair V)) :
    Stop B (X.map e.toEmbedding) v (F.map (pairs e).toEmbedding) ↔ Stop B X w F := by
  simp only [Stop,card_map,total_map e same,uncovered,sum_map,Equiv.toEmbedding_apply,same,votes_map]

variable [Fintype V] [Fintype W] {f : Finset V → ℕ} {g : Finset W → ℕ}
  {t : Tangle f j} {u : Tangle g j} (rank : ∀ S, g (S.map e.toEmbedding) = f S)
  (small : ∀ S, u.small (S.map e.toEmbedding) ↔ t.small S)
include rank small

theorem winners_map (same : ∀ x, v (e x) = w x) (m : ℕ) (X : Finset V) :
    winners u (X.map e.toEmbedding) v m = (winners t X w m).map (pairs e).toEmbedding := by
  classical
  have ok (z) : allowed u (pairs e z) ↔ allowed t z := by simp [allowed,pairs,small]
  have cost (z) : charge (X.map e.toEmbedding) v m g (pairs e z) = charge X w m f z := by
    unfold charge
    rw [cover_map,missing_map e same]
    simp [pairs,rank]
  have sz (z) : weightSize (pairs e z) = weightSize z := by simp [weightSize,pairs]
  ext z
  obtain ⟨a,rfl⟩ := (pairs e).surjective z
  simp only [mem_map_equiv,Equiv.symm_apply_apply,winners,mem_filter,mem_univ,true_and,
    ok,cost,sz]
  refine and_congr_right (fun _ => ?_)
  rw [← (pairs e).forall_congr_right]
  simp only [ok,cost,sz]

theorem best_map (same : ∀ x, v (e x) = w x) (k B : ℕ) (X : Finset V) :
    best u k B (X.map e.toEmbedding) v = (best t k B X w).map (pairs e).toEmbedding := by
  unfold best
  rw [total_map e same]
  exact winners_map e rank small (fun x => by simp [scaled,same]) _ _

theorem iterate_map (same : ∀ x, v (e x) = w x) (k B : ℕ) (X : Finset V) (r : ℕ) :
    ∀ x, iterate u k B (X.map e.toEmbedding) r v (e x) = iterate t k B X r w x := by
  classical
  induction r generalizing v w with
  | zero => exact same
  | succ r ih =>
    simp only [iterate,best_map e rank small same,stop_map e same]
    split
    · exact same
    · exact ih (fun x => by simp [update,votes_map,same])

theorem distribution_map (k n : ℕ) (X : Finset V) (x : V) :
    distribution u k n (X.map e.toEmbedding) (e x) = distribution t k n X x := by
  have init (z : V) : ones (X.map e.toEmbedding) (e z) = ones X z := by simp [ones]
  have eq (z : V) :
      finalWeights u k (4^(j+1)) (X.map e.toEmbedding) (e z) =
      finalWeights t k (4^(j+1)) X z := by
    simp only [finalWeights,fuel,card_map,iterate_map e rank small init]
  unfold distribution round
  rw [total_map e eq,eq]

end Rankwidth.Weight
end
