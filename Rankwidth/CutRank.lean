module

public import Rankwidth.Refinement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

/-! The order in the paper is the rank of the actual binary submatrix. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Module
abbrev Bit := ZMod 2

variable {V : Type} [Fintype V] [DecidableEq V]
variable (M : Matrix V V Bit) (X Y : Finset V)

def rectangle (U W : Finset V) : Matrix U W Bit :=
  M.submatrix (fun i : U => (i : V)) (fun j : W => (j : V))

def cutRank : ℕ := (rectangle M X Xᶜ).rank

theorem cutRank_symm (h : ∀ i j, M i j = M j i) :
    cutRank M Xᶜ = cutRank M X := by
  unfold cutRank
  rw [compl_compl, ← Matrix.rank_transpose (rectangle M X Xᶜ)]
  congr 1
  ext i j
  exact h i j

private def outside : (V → Bit) →ₗ[Bit] (↥(Xᶜ) → Bit) :=
  LinearMap.funLeft Bit Bit (fun j : ↥(Xᶜ) => (j : V))

private theorem mem_kernel (z : V → Bit) :
    z ∈ (outside X).ker ↔ ∀ j ∉ X, z j = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h j hj => congrFun h ⟨j,mem_compl.mpr hj⟩,
    fun h => funext fun j => h j (mem_compl.mp j.property)⟩

private theorem dim_kernel : finrank Bit (outside X).ker = X.card := by
  have sur : Function.Surjective (outside X) := by
    intro w
    refine ⟨fun j => if h : j ∈ Xᶜ then w ⟨j,h⟩ else 0, ?_⟩
    funext j
    simp [outside, mem_compl.mp j.property]
  have e := (outside X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_coe, card_compl] at e
  have := card_le_univ X
  omega

/-- Adjoin all coordinate vectors supported in X to the rows indexed by X. -/
private def augmented : Submodule Bit (V → Bit) :=
  (outside X).ker ⊔ Submodule.span Bit (M.row '' (X : Set V))

private theorem aug_dim : finrank Bit (augmented M X) = cutRank M X + X.card := by
  let U := augmented M X
  let p := outside X
  let g := p.comp U.subtype
  have inc : p.ker ≤ U := le_sup_left
  have im : g.range = Submodule.span Bit (Set.range (rectangle M X Xᶜ).row) := by
    have z : Submodule.map p p.ker = ⊥ := by
      exact eq_bot_iff.mpr (by
        rintro _ ⟨v,hv,rfl⟩
        exact (LinearMap.mem_ker.mp hv : p v = 0))
    dsimp [g]
    rw [LinearMap.range_comp, Submodule.range_subtype]
    change Submodule.map p (p.ker ⊔ Submodule.span Bit (M.row '' (X : Set V))) = _
    rw [Submodule.map_sup, z, bot_sup_eq, Submodule.map_span, Set.image_image]
    congr 1
    ext y
    exact ⟨fun ⟨i,hi,hy⟩ => ⟨⟨i,hi⟩,hy⟩, fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩⟩
  have e : finrank Bit g.ker = finrank Bit p.ker := by
    let j := U.subtype.comp g.ker.subtype
    have inj : Function.Injective j :=
      U.injective_subtype.comp g.ker.injective_subtype
    have r : j.range = p.ker := by
      dsimp [j]
      rw [LinearMap.range_comp, Submodule.range_subtype]
      change Submodule.map U.subtype (Submodule.comap U.subtype p.ker) = p.ker
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr inc]
    rw [← LinearMap.finrank_range_of_inj inj, r]
  have eq := g.finrank_range_add_finrank_ker
  rw [im, Matrix.finrank_span_range_row, e, dim_kernel] at eq
  exact eq.symm

private theorem aug_mono {A B : Finset V} (h : A ⊆ B) :
    augmented M A ≤ augmented M B := by
  apply sup_le_sup
  · intro z hz
    exact (mem_kernel _ _).mpr fun j hj => (mem_kernel _ _).mp hz j (fun ha => hj (h ha))
  · exact Submodule.span_mono (Set.image_mono h)

private theorem aug_union : augmented M (X ∪ Y) ≤ augmented M X ⊔ augmented M Y := by
  apply sup_le
  · intro z hz
    rw [mem_kernel] at hz
    let a : V → Bit := fun j => if j ∈ X then z j else 0
    have ha : a ∈ (outside X).ker := (mem_kernel _ _).mpr (by
      intro j hj; simp [a,hj])
    have hb : z - a ∈ (outside Y).ker := (mem_kernel _ _).mpr (by
      intro j hj
      by_cases h : j ∈ X
      · simp [a,h]
      · simp [a,h,hz j (by simp [h,hj])])
    exact Submodule.mem_sup.mpr ⟨a, Submodule.mem_sup_left ha, z-a,
      Submodule.mem_sup_left hb, add_sub_cancel ..⟩
  · rw [coe_union, Set.image_union, Submodule.span_union]
    exact sup_le_sup le_sup_right le_sup_right

theorem cutRank_submod :
    cutRank M (X ∩ Y) + cutRank M (X ∪ Y) ≤ cutRank M X + cutRank M Y := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (augmented M X) (augmented M Y)
  have i := Submodule.finrank_mono (le_inf (aug_mono M (inter_subset_left (s₁ := X) (s₂ := Y)))
    (aug_mono M inter_subset_right))
  have u := Submodule.finrank_mono (aug_union M X Y)
  rw [aug_dim, aug_dim] at e
  rw [aug_dim] at i u
  have := card_union_add_card_inter X Y
  omega

theorem cutRank_connectivity (h : ∀ i j, M i j = M j i) :
    Connectivity (cutRank M) :=
  ⟨fun X => cutRank_symm M X h, cutRank_submod M⟩

end Rankwidth
end
