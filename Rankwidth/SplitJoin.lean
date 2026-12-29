module

public import Rankwidth.OnPieceMap

/-! The exact child sets supplied in the terminal and suitable
recursions suffice for the two many-child joins. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D I C : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  [DecidableEq I] {G : Graph V C} {a : V → D} {X : Finset D}
  {F : Finset (Finset D)} {c : D → I} {k j b : ℕ}

omit [DecidableEq V] in
theorem active_image {i} (m : i ∈ (expand a X).image (c ∘ a)) : i ∈ X.image c := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_expand.mp h)

omit [DecidableEq V] in
theorem used_cell {c : D → Finset D} (cells : ∀ x ∈ X, x ∈ c x ∧ c x ⊆ X ∧ ∀ y ∈ c x, c y = c x)
    {i} (m : i ∈ X.image c) : expand a i = child (expand a X) (c ∘ a) i := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp m
  obtain ⟨l,m,r⟩ := cells x h
  ext y
  simp only [child,mem_filter,mem_expand,Function.comp_apply]
  exact ⟨fun n => ⟨m n,r _ n⟩,fun ⟨hy,e⟩ => e ▸ (cells (a y) hy).1⟩

def CoverSplit.join (enc : C ↪ ℕ) (live : (expand a X).Nonempty)
    (h : CoverSplit (cutRank G.edge ∘ expand a) X F) (low : cutRank G.edge (expand a X) ≤ b)
    (A : ∀ i ∈ X.image (cell X F), PieceTable G (expand a i)) :
    PieceTable G (expand a X) := by
  have cells : ∀ x ∈ X, x ∈ cell X F x ∧ cell X F x ⊆ X ∧
      ∀ y ∈ cell X F x, cell X F y = cell X F x :=
    fun x m => ⟨mem_filter.mpr ⟨m,fun _ _ => Iff.rfl⟩,cell_sub ..,fun _ u => cell_same u⟩
  exact Used.join (cell X F ∘ a) live
    (fun i => PieceTable.castSet (used_cell cells (active_image i.property))
      (A i.val (active_image i.property))) enc (h.input G.sym low)

variable [Fintype D]

omit [DecidableEq V] in
theorem used_color (i : I) :
    expand a (X ∩ expand c {i}) = child (expand a X) (c ∘ a) i := by
  ext x
  simp [child,mem_expand]

def Metric.Split.join {T : Terminal (cutRank G.edge ∘ expand a) k j}
    (enc : C ↪ ℕ) (live : (expand a X).Nonempty) (h : Metric.Split T X c b)
    (A : ∀ i ∈ X.image c, PieceTable G (expand a (X ∩ expand c {i}))) :
    PieceTable G (expand a X) :=
  Used.join (c ∘ a) live (fun i => PieceTable.castSet (used_color i.val)
    (A i.val (active_image i.property))) enc h.input

end Rankwidth
end
