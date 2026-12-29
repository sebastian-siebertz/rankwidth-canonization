module

public import Rankwidth.Atoms
public import Rankwidth.Tangles

/-! From minimal distinguishing sides on the contracted ground set
to the history of the new active atom in the original graph. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V W : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {f : Finset W → ℕ} {a : W → V} {j : ℕ} {E : Finset V}

theorem Chosen.active (c : Chosen (f ∘ expand a) j E)
    (prior : ∀ i ∈ E, Active f (expand a {i})) : Active f (expand a E) := by
  classical
  let pieces := E.image fun i => expand a {i}
  apply Active.merge _ pieces
  · intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    intro w hw
    exact mem_expand.mpr ((singleton_subset_iff.mpr hi) (mem_expand.mp hw))
  · intro X hX
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact prior i hi
  · intro D fine split
    let L := E.filter fun i => ∃ x ∈ D, a x = i
    have le : L ⊆ E := filter_subset _ _
    have eqL : expand a L = D ∩ expand a E := by
      ext w
      rw [mem_inter,mem_expand,mem_expand,mem_filter]
      constructor
      · rintro ⟨hw,x,hx,ax⟩
        have t := fine _ (mem_image.mpr ⟨a w,hw,rfl⟩)
        have u : x ∈ expand a {a w} := mem_expand.mpr (mem_singleton.mpr ax)
        have v : w ∈ expand a {a w} := mem_expand.mpr (mem_singleton_self _)
        exact ⟨(t x u w v).mp hx,hw⟩
      · rintro ⟨hw,aw⟩; exact ⟨aw,w,hw,rfl⟩
    have eqR : expand a (E \ L) = expand a E \ D := by
      have m : expand a (E \ L) = expand a E \ expand a L := by
        ext; simp only [mem_expand,mem_sdiff]
      rw [m,eqL]; ext; simp
    have pl : L ⊂ E := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨le,fun h => split ?_⟩
      have sub : expand a E ⊆ D := by rw [h] at eqL; exact inter_eq_right.mp eqL.symm
      exact fun _ hx _ hy => iff_of_true (sub hx) (sub hy)
    have pr : E \ L ⊂ E := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h => split ?_⟩
      rw [h] at eqR
      have no : ∀ x ∈ expand a E, x ∉ D := by
        intro x hx
        have hx' : x ∈ expand a E \ D := eqR ▸ hx
        exact (mem_sdiff.mp hx').2
      exact fun _ hx _ hy => iff_of_false (no _ hx) (no _ hy)
    have both : E ⊆ L ∪ E \ L := by
      intro i hi
      by_cases m : i ∈ L
      · exact mem_union_left _ m
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,m⟩)
    have step := c.split pl pr both
    have low := c.low
    simp only [Function.comp_apply, eqL, eqR] at step low
    omega

end Rankwidth
