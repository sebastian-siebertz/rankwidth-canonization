module

public import Rankwidth.Columns

/-! Give a selected component its own color and give every remaining
component the same extra color. The side avoiding the extra color
has all its rows in the chosen span. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset
variable {V D I : Type} [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [DecidableEq I] [Fintype I] {M P : Matrix V V Bit}
  {a : V → D} {c : D → I} {B : Finset V} {k : ℕ}

def paint (c : D → I) (Y : Finset I) (x : D) : Option I :=
  if c x ∈ Y then some (c x) else none

theorem selected_order (cls : Classes a (M+P) c) (bd : B.card ≤ 2*k)
    (U : Finset (Option I)) (out : none ∉ U) :
    cutRank M (expand a (expand (paint c (selected P a c B)) U)) ≤ 2*k := by
  classical
  let Y := selected P a c B
  let W := expand a (expand (paint c Y) U)
  have incl : rowsOn P W univ ≤ rowsOn P B univ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,m,rfl⟩
    have sel : c (a i) ∈ Y := by
      by_contra no
      have u := mem_expand.mp (mem_expand.mp m)
      simp [paint,no,out] at u
    have span : rowsOn P (expand a (expand c {c (a i)})) univ ≤ rowsOn P B univ :=
      (mem_filter.mp sel).2
    exact span (Submodule.subset_span ⟨i,by simp [mem_expand],rfl⟩)
  have eq : rectangle M W Wᶜ = rectangle P W Wᶜ := by
    ext i j
    apply agree cls
    intro same
    have m := mem_expand.mp (mem_expand.mp i.property)
    unfold paint at m
    rw [same] at m
    exact mem_compl.mp j.property (mem_expand.mpr (mem_expand.mpr m))
  have le := Submodule.finrank_mono incl
  rw [rows_dim,rows_dim] at le
  change (rectangle M W Wᶜ).rank ≤ _
  rw [eq]
  apply (rectangle_mono P (Subset.refl _) (subset_univ _)).trans
  exact le.trans ((rectangle P B univ).rank_le_card_height.trans (by simpa using bd))

theorem part_order (sym : ∀ i j, M i j = M j i)
    (cls : Classes a (M+P) c) (bd : B.card ≤ 2*k) (U : Finset (Option I)) :
    cutRank M (expand a (expand (paint c (selected P a c B)) U)) ≤ 2*k := by
  by_cases inside : none ∈ U
  · have le := selected_order cls bd Uᶜ (by simpa using inside)
    have eq : expand a (expand (paint c (selected P a c B)) Uᶜ) =
        (expand a (expand (paint c (selected P a c B)) U))ᶜ := by
      ext i
      simp [mem_expand]
    rwa [eq,cutRank_symm M _ sym] at le
  · exact selected_order cls bd U inside

end Rankwidth.Metric
end
