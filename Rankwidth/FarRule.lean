module

public import Rankwidth.RootSchedule
public import Rankwidth.SuitableRun
public import Rankwidth.InvariantWeights

/-! The invariant version of the outside prediction lemma. Only
the predicted matrix needs to be transported. The classes, vector
numbers and exceptional centers may differ across presentations. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D E : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {M N P Q : Matrix V V Bit}
  {e : V ≃ V} {p : D ≃ E} {X : Finset D} {k : ℕ}

structure FarRule (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) where
  matrix : Matrix V V Bit → List (Finset V) → Matrix V V Bit
  sound : ∀ M, (∀ x y, M x y = M y x) → ∀ L : List (Finset V), 0 < L.length →
    (∀ S ∈ L, cutRank M S ≤ k) → ∃ t : Prediction M id L (types k), matrix M L = t.correction
  natural : ∀ M N (e : V ≃ V), (∀ x y, N (e x) (e y) = M x y) →
    ∀ L R : List (Finset V), R.Perm (L.map (fun S : Finset V => S.map e.toEmbedding)) →
      ∀ x y, matrix N R (e x) (e y) = matrix M L x y

namespace FarRule
variable (F : FarRule V k)

def onAtoms (M : Matrix V V Bit) (a : V → D) (L : List (Finset D)) :=
  if 0 < L.length then F.matrix M (L.map (expand a)) else 0

theorem onAtoms_sound (sym : ∀ x y, M x y = M y x) (L : List (Finset D))
    (ne : 0 < L.length) (low : ∀ S ∈ L, cutRank M (expand a S) ≤ k) :
    ∃ t : Prediction M a L (types k), F.onAtoms M a L = t.correction := by
  rw [onAtoms,ite_eq_left ne]
  obtain ⟨t,eq⟩ := F.sound M sym (L.map (expand a)) (by simpa using ne) (by
    intro S m
    obtain ⟨U,u,rfl⟩ := List.mem_map.mp m
    exact low U u)
  refine ⟨⟨t.cls,t.vec,t.read,t.centers.image a,card_image_le.trans t.few,?_,?_⟩,eq⟩
  · intro i h
    obtain ⟨z,m,bd⟩ := t.exceptional i h
    exact ⟨a z,mem_image_of_mem _ m,by simpa [dist_lift] using bd⟩
  · intro i j z h ge
    exact t.correct i j z h (by simpa [dist_lift] using ge)

omit [Fintype D] [Fintype E] in
theorem onAtoms_map (edge : ∀ x y, N (e x) (e y) = M x y) (atoms : ∀ i, b (e i) = p (a i))
    {L : List (Finset D)} {R : List (Finset E)} (sets : R.Perm (reindex p L)) (x y : V) :
    F.onAtoms N b R (e x) (e y) = F.onAtoms M a L x y := by
  have len : R.length = L.length := by simpa [reindex] using sets.length_eq
  rw [onAtoms,onAtoms,len]
  split
  swap
  · rfl
  apply F.natural _ _ e edge
  apply (sets.map (expand b)).trans
  simp only [reindex,List.map_map,Function.comp_def,expand_transport e p atoms]
  exact List.Perm.refl _

end FarRule
end Rankwidth.Metric
end
