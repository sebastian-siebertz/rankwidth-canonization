module

public import Rankwidth.MarkerCodes
public import Rankwidth.Graphs

/-! Transporting both the graph and its current atoms. We use actual
vertex bijections for the proof, even when the algorithm stores only
the compressed tests. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {M : Matrix V V Bit} {N : Matrix W W Bit}
  {a : V → D} {b : W → E} {X Y : Finset D}

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem map_back (e : V ≃ W) (S : Finset W) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by ext; simp [mem_map_equiv]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem rect_transport (e : V ≃ W) (edge : ∀ i j, N (e i) (e j) = M i j)
    (S T : Finset V) :
    (rectangle N (S.map e.toEmbedding) (T.map e.toEmbedding)).rank = (rectangle M S T).rank := by
  let i : ↥S ≃ ↥(S.map e.toEmbedding) := e.subtypeEquiv (by intro x; simp)
  let j : ↥T ≃ ↥(T.map e.toEmbedding) := e.subtypeEquiv (by intro x; simp)
  rw [← Matrix.rank_submatrix (rectangle N _ _) i j]
  congr 1
  ext x y
  exact edge _ _

theorem map_complement
    (e : V ≃ W) (S : Finset V) :
    (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by ext; simp [mem_map_equiv]

theorem rank_transport (e : V ≃ W) (edge : ∀ i j, N (e i) (e j) = M i j)
    (S : Finset V) : cutRank N (S.map e.toEmbedding) = cutRank M S := by
  rw [cutRank,map_complement,rect_transport e edge]; rfl

omit [DecidableEq V] [DecidableEq W] in
theorem expand_transport (e : V ≃ W) (p : D ≃ E) (atms : ∀ i, b (e i) = p (a i))
    (S : Finset D) :
    expand b (S.map p.toEmbedding) = (expand a S).map e.toEmbedding := by
  ext w
  obtain ⟨i,rfl⟩ := e.surjective w
  simp [mem_expand,atms]

theorem marker_forward (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (m : Y ∈ markerFamily M a X) :
    Y.map p.toEmbedding ∈ markerFamily N b (X.map p.toEmbedding) := by
  obtain ⟨J,A,L,t,r⟩ := member_marker.mp m
  let K := L.submatrix e.symm e.symm
  have move (i j) : K (e i) (e j) = L i j := by simp [K]
  refine member_marker.mpr ⟨J.map e.toEmbedding,A.map e.toEmbedding,K,?_,?_⟩
  · rw [expand_transport e p atms]
    refine ⟨?_,?_,?_,map_subset_map.mpr t.prescribed,fun _ _ => t.sym _ _,?_⟩
    · rw [map_complement]; exact map_subset_map.mpr t.out
    · rw [card_map,rank_transport e edge,t.card]
    · rw [rect_transport e edge,rank_transport e edge,t.basis]
    · intro i hi j
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      obtain ⟨y,rfl⟩ := e.surjective j
      exact (move x y).trans ((t.keep x hx y).trans (edge x y).symm)
  · let u := costOf K b (X.map p.toEmbedding) (J.map e.toEmbedding) (A.map e.toEmbedding)
    have cost (S : Finset D) : u (S.map p.toEmbedding) = costOf L a X J A S := by
      unfold u costOf inducedOrder
      rw [expand_transport e p atms,expand_transport e p atms,
        ← map_union,← map_union,map_complement,← map_inter,← map_inter,rect_transport e move]
    refine ⟨map_subset_map.mpr r.sub,?_,?_⟩
    · intro Z h
      rw [← map_back p Z] at h ⊢
      change u _ ≤ u _
      rw [cost,cost]
      exact r.opt _ (map_subset_map.mp h)
    · intro Z h le
      rw [← map_back p Z] at h le ⊢
      change u _ ≤ u _ at le
      rw [cost,cost] at le
      exact map_subset_map.mpr (r.least _ (map_subset_map.mp h) le)

theorem marker_transport (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (X : Finset D) :
    markerFamily N b (X.map p.toEmbedding) = mapTests p (markerFamily M a X) := by
  ext Z
  constructor
  · intro z
    have inv (i j) : M (e.symm i) (e.symm j) = N i j := by simpa using (edge (e.symm i) (e.symm j)).symm
    have back (i) : a (e.symm i) = p.symm (b i) := by simp [Equiv.eq_symm_apply,← atms]
    have m := marker_forward e.symm p.symm inv back z
    have round : (X.map p.toEmbedding).map p.symm.toEmbedding = X := map_back p.symm X
    rw [round] at m
    exact mem_image.mpr ⟨_,m,map_back p Z⟩
  · intro z
    obtain ⟨Y,m,rfl⟩ := mem_image.mp z
    exact marker_forward e p edge atms m

end Rankwidth
end
