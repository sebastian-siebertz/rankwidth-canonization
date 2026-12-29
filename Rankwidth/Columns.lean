module

public import Rankwidth.HeavyPiece

/-! The column lemma. Marks are an arbitrary basis of the correction.
Only the existence proof uses the marks or the decomposition. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D I : Type} [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [DecidableEq I] {M P : Matrix V V Bit}
  {a : V → D} {c : D → I} {w : D → ℕ} {X : Finset D} {k r : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem agree (cls : Classes a (M+P) c) (i j : V) (ne : c (a i) ≠ c (a j)) :
    M i j = P i j := by
  have zero : M i j + P i j = 0 := by by_contra e; exact ne (cls.edge i j e)
  exact (by decide : ∀ b u : Bit, b + u = 0 → b = u) _ _ zero

theorem columns (sym : ∀ i j, M i j = M j i) (ps : ∀ i j, P i j = P j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (cls : Classes a (M+P) c) (small : ∀ t, r^3 * total (X ∩ expand c {t}) w ≤ total X w)
    (mass : 0 < total X w) (large : 48 ≤ r) (kr : k ≤ r) (pr : P.rank ≤ r) :
    ∃ B : Finset V, B.card ≤ 2*k ∧ ∃ Y : Finset I,
      total X w ≤ 10*r * total (X ∩ expand c Y) w ∧
      rowsOn P (expand a (expand c Y)) univ ≤ rowsOn P B univ := by
  obtain ⟨J,sub,sz,basis⟩ := select_rows P univ univ _ le_rfl
  have marks : J.card ≤ r := sz.le.trans ((P.rank_submatrix_le _ _).trans pr)
  obtain ⟨Y,big,W,dj,low,inc⟩ :=
    surviving sym tree surj F passive live cls small mass large kr pr J marks
  let U := expand a (expand c Y)
  have incl : J ⊆ Wᶜ := fun _ m => mem_compl.mpr (disjoint_left.mp dj.symm m)
  have same : rectangle P U J = rectangle M U J := by
    ext i j
    apply (agree cls i j _).symm
    intro eq
    have m := mem_expand.mp (mem_expand.mp i.property)
    rw [eq] at m
    exact mem_compl.mp (incl j.property) (inc (mem_expand.mpr (mem_expand.mpr m)))
  have cap : (rectangle P U univ).rank ≤ 2*k := by
    rw [rectangle_swap P U univ ps,← restrict_rows P univ univ sub basis (subset_univ U),
      rectangle_swap P J U ps,same]
    exact (rectangle_mono M inc incl).trans low
  obtain ⟨B,inside,card,full⟩ := select_rows P U univ _ le_rfl
  refine ⟨B,card.le.trans cap,Y,big,?_⟩
  exact (Submodule.eq_of_le_of_finrank_le (rows_mono P univ inside)
    (by rw [rows_dim,rows_dim,full])).ge

variable [Fintype I]

open Classical in
def selected (P : Matrix V V Bit) (a : V → D) (c : D → I) (B : Finset V) :=
  univ.filter fun t => rowsOn P (expand a (expand c {t})) univ ≤ rowsOn P B univ

theorem selected_mass (sym : ∀ i j, M i j = M j i) (ps : ∀ i j, P i j = P j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (cls : Classes a (M+P) c) (small : ∀ t, r^3 * total (X ∩ expand c {t}) w ≤ total X w)
    (mass : 0 < total X w) (large : 48 ≤ r) (kr : k ≤ r) (pr : P.rank ≤ r) :
    ∃ B : Finset V, B.card ≤ 2*k ∧
      total X w ≤ 10*r * total (X ∩ expand c (selected P a c B)) w := by
  obtain ⟨B,bd,Y,big,span⟩ := columns sym ps tree surj F passive live cls small mass large kr pr
  classical
  have sub : Y ⊆ selected P a c B := by
    intro t ht
    apply mem_filter.mpr
    exact ⟨mem_univ _,(rows_mono P univ (expand_mono a _
      (expand_mono c _ (singleton_subset_iff.mpr ht)))).trans span⟩
  exact ⟨B,bd,big.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (inter_subset_inter (Subset.refl _) (expand_mono c _ sub))))⟩

end Rankwidth.Metric
end
