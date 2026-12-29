module

public import Rankwidth.Rows

/-! Working inside an induced subgraph, with exterior basis vertices as
actual markers. Unused vertices are ignored. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

/-- Pull a cut on atoms back to its original vertices. -/
def expand (a : W → V) (X : Finset V) : Finset W := univ.filter (fun v => a v ∈ X)

omit [Fintype V] [DecidableEq W] in
theorem mem_expand {a : W → V} {X : Finset V} {v : W} :
    v ∈ expand a X ↔ a v ∈ X := by simp [expand]

theorem Connectivity.contract {f : Finset W → ℕ} (h : Connectivity f) (a : W → V) :
    Connectivity (fun X => f (expand a X)) := by
  constructor
  · intro X
    have e : expand a Xᶜ = (expand a X)ᶜ := by ext; simp [mem_expand]
    exact e ▸ h.symm _
  · intro X Y
    have ei : expand a (X ∩ Y) = expand a X ∩ expand a Y := by ext; simp [mem_expand]
    have eu : expand a (X ∪ Y) = expand a X ∪ expand a Y := by ext; simp [mem_expand]
    rw [ei,eu]
    exact h.submod _ _

variable (M : Matrix V V Bit) (E X : Finset V)

def inducedOrder : ℕ := (rectangle M (E ∩ X) (E ∩ Xᶜ)).rank

theorem induced_eq :
    inducedOrder M E X = cutRank (rectangle M E E) (expand Subtype.val X) := by
  let a : ↥E → V := Subtype.val
  let U := expand a X
  apply le_antisymm
  · exact (rectangle (rectangle M E E) U Uᶜ).rank_submatrix_le
      (fun i : ↥(E ∩ X) => (⟨⟨i,(mem_inter.mp i.property).1⟩,
        mem_expand.mpr (mem_inter.mp i.property).2⟩ : U))
      (fun i : ↥(E ∩ Xᶜ) => (⟨⟨i,(mem_inter.mp i.property).1⟩,
        mem_compl.mpr (fun h => (mem_compl.mp (mem_inter.mp i.property).2)
          ((mem_expand (a := a) (X := X) (v := ⟨i,(mem_inter.mp i.property).1⟩)).mp h))⟩ : ↥(Uᶜ)))
  · exact (rectangle M (E ∩ X) (E ∩ Xᶜ)).rank_submatrix_le
      (fun i : U => ⟨i.val,mem_inter.mpr ⟨i.val.property,mem_expand.mp i.property⟩⟩)
      (fun i : ↥(Uᶜ) => ⟨i.val,mem_inter.mpr ⟨i.val.property,
        mem_compl.mpr (fun h => mem_compl.mp i.property (mem_expand.mpr h))⟩⟩)

theorem induced_connectivity (sym : ∀ i j, M i j = M j i) :
    Connectivity (inducedOrder M E) := by
  rw [show inducedOrder M E = _ from funext (induced_eq M E)]
  exact (cutRank_connectivity (rectangle M E E) (fun i j => sym i j)).contract Subtype.val

theorem induced_le : inducedOrder M E X ≤ cutRank M X :=
  rectangle_mono M inter_subset_right inter_subset_right

variable {Y J S : Finset V}

/-- Equation (5). In the auxiliary graph keep Y and the selected rows J.
Their adjacencies to each other are immaterial for this identity. -/
theorem marker_agreement (sym : ∀ i j, M i j = M j i)
    (out : J ⊆ Yᶜ) (basis : (rectangle M J Y).rank = cutRank M Y)
    (h : S ⊆ Y) : inducedOrder M (Y ∪ J) S = cutRank M S := by
  have inc : J ⊆ Sᶜ := fun x hx => mem_compl.mpr fun m => mem_compl.mp (out hx) (h m)
  have same := restrict_rows M Yᶜ Y out
    (basis.trans (rectangle_swap M Y Yᶜ sym)) h
  have eq : Sᶜ = (Y ∩ Sᶜ) ∪ Yᶜ := by
    ext x
    have : x ∈ S → x ∈ Y := fun k => h k
    simp; tauto
  have both : (Y ∪ J) ∩ Sᶜ = (Y ∩ Sᶜ) ∪ J := by
    rw [union_inter_distrib_right, inter_eq_left.mpr inc]
  have sp := Submodule.eq_of_le_of_finrank_le (rows_mono M S out)
    (by rw [rows_dim, rows_dim,same])
  unfold inducedOrder cutRank
  rw [inter_eq_right.mpr (h.trans subset_union_left),both,
    rectangle_swap M S _ sym, rectangle_swap M S Sᶜ sym, ← rows_dim, ← rows_dim,
    rows_union,sp]
  exact congrArg (fun U : Submodule Bit (↥S → Bit) => Module.finrank Bit U)
    ((rows_union M _ S _).symm.trans (congrArg (fun T => rowsOn M T S) eq.symm))

theorem marker_lower (ind : (rectangle M J Y).rank = J.card)
    (h : S ⊆ Yᶜ) : (J ∩ S).card ≤ inducedOrder M (Y ∪ J) S := by
  rw [← independent_subset M J Y ind (inter_subset_left (s₂ := S))]
  apply rectangle_mono
  · exact inter_subset_inter subset_union_right (Subset.refl _)
  · exact subset_inter subset_union_left (fun x hx => mem_compl.mpr
      fun t => mem_compl.mp (h t) hx)

end Rankwidth
end
