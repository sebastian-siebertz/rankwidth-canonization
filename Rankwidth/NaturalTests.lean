module

public import Rankwidth.Transport

/-! Equivariance of the two test families of Section 6.2. A functional
is transported by moving its coefficients with the exterior vertices. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {M : Matrix V V Bit} {N : Matrix W W Bit}
  {a : V → D} {b : W → E} {X Y : Finset D}

theorem atom_rank (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (S : Finset D) :
    cutRank N (expand b (S.map p.toEmbedding)) = cutRank M (expand a S) := by
  rw [expand_transport e p atms,rank_transport e edge]

theorem flat_move (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (t : Patterns M (expand a X)) (nz : t ≠ 0) :
    ∃ u : Patterns N (expand b (X.map p.toEmbedding)), u ≠ 0 ∧
      flat N b (X.map p.toEmbedding) u = (flat M a X t).map p.toEmbedding := by
  let H := expand a X
  let K := expand b (X.map p.toEmbedding)
  have mem (i) : e i ∈ K ↔ i ∈ H := by simp [K,H,mem_expand,atms]
  let d : ↥H ≃ ↥K := e.subtypeEquiv (fun i => (mem i).symm)
  let c : ↥(Hᶜ) ≃ ↥(Kᶜ) := e.subtypeEquiv (by intro i; simp [mem])
  obtain ⟨v,hv⟩ := t.property
  let u : Patterns N K := ⟨_,LinearMap.mem_range_self (rectangle N K Kᶜ).mulVecLin (v ∘ c.symm)⟩
  have eq (i : ↥H) : u.val (d i) = t.val i := by
    rw [← hv]
    change (∑ j : ↥(Kᶜ), N (e i) j * v (c.symm j)) = ∑ j : ↥(Hᶜ), M i j * v j
    rw [← Equiv.sum_comp c]
    apply sum_congr rfl
    intro j _
    rw [c.symm_apply_apply]
    exact congrArg (· * v j) (edge i j)
  refine ⟨u,?_,?_⟩
  · intro z
    apply nz
    apply Subtype.ext
    funext i
    rw [← eq,z]
    rfl
  · ext j
    obtain ⟨i,rfl⟩ := p.surjective j
    simp only [flat,mem_filter,mem_map_equiv,Equiv.symm_apply_apply]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro h x m
      rw [← eq]
      exact h (d x) ((atms _).trans (congrArg p m))
    · intro h y m
      obtain ⟨x,rfl⟩ := d.surjective y
      rw [eq]
      exact h x (p.injective ((atms x).symm.trans m))

variable [Fintype D] [Fintype E]

theorem flat_forward (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (m : Y ∈ flatTests M a X) :
    Y.map p.toEmbedding ∈ flatTests N b (X.map p.toEmbedding) := by
  classical
  obtain ⟨_,non,t,nz,best⟩ := mem_filter.mp m
  obtain ⟨u,live,eq⟩ := flat_move e p edge atms t nz
  have val (S : Finset D) : reward (cutRank N ∘ expand b) (X.map p.toEmbedding)
      (S.map p.toEmbedding) = reward (cutRank M ∘ expand a) X S := by
    simp only [reward,Function.comp_apply,atom_rank e p edge atms,card_map]
  refine mem_filter.mpr ⟨mem_univ _,non.map,u,live,?_⟩
  rw [eq]
  refine ⟨map_subset_map.mpr best.inside,?_,?_⟩
  · intro Z h
    rw [← map_back p Z] at h ⊢
    rw [val,val]; exact best.top _ (map_subset_map.mp h)
  · intro Z h le
    rw [← map_back p Z] at h le ⊢
    rw [val,val] at le
    exact map_subset_map.mpr (best.largest _ (map_subset_map.mp h) le)

theorem flat_transport (e : V ≃ W) (p : D ≃ E) (edge : ∀ i j, N (e i) (e j) = M i j)
    (atms : ∀ i, b (e i) = p (a i)) (X : Finset D) :
    flatTests N b (X.map p.toEmbedding) = mapTests p (flatTests M a X) := by
  ext Z
  constructor
  · intro z
    have inv (i j) : M (e.symm i) (e.symm j) = N i j := by simpa using (edge (e.symm i) (e.symm j)).symm
    have back (i) : a (e.symm i) = p.symm (b i) := by simp [Equiv.eq_symm_apply,← atms]
    have m := flat_forward e.symm p.symm inv back z
    have round : (X.map p.toEmbedding).map p.symm.toEmbedding = X := map_back p.symm X
    rw [round] at m
    exact mem_image.mpr ⟨_,m,map_back p Z⟩
  · intro z
    obtain ⟨Y,m,rfl⟩ := mem_image.mp z
    exact flat_forward e p edge atms m

theorem largest_forward {f : Finset D → ℕ} {g : Finset E → ℕ}
    (p : D ≃ E) (rank : ∀ S, g (S.map p.toEmbedding) = f S) (m : Y ∈ largestSides f X) :
    Y.map p.toEmbedding ∈ largestSides g (X.map p.toEmbedding) := by
  obtain ⟨s,l,maxi⟩ := (mem_largest _).mp m
  apply (mem_largest _).mpr
  rw [rank,rank]
  refine ⟨⟨map_subset_map.mpr s.1,fun rev => s.2 (map_subset_map.mp rev)⟩,l,?_⟩
  intro Z h le
  rw [← map_back p Z] at h le ⊢
  rw [rank] at le
  simpa only [card_map] using maxi _ ⟨map_subset_map.mp h.1,fun rev => h.2 (map_subset_map.mpr rev)⟩ le

theorem largest_transport {f : Finset D → ℕ} {g : Finset E → ℕ}
    (p : D ≃ E) (rank : ∀ S, g (S.map p.toEmbedding) = f S) (X : Finset D) :
    largestSides g (X.map p.toEmbedding) = mapTests p (largestSides f X) := by
  ext Z
  constructor
  · intro z
    have inv (S) : f (S.map p.symm.toEmbedding) = g S := by rw [← rank,map_back]
    have m := largest_forward p.symm inv z
    have round : (X.map p.toEmbedding).map p.symm.toEmbedding = X := map_back p.symm X
    rw [round] at m
    exact mem_image.mpr ⟨_,m,map_back p Z⟩
  · intro z
    obtain ⟨Y,m,rfl⟩ := mem_image.mp z
    exact largest_forward p rank m

end Rankwidth
end
