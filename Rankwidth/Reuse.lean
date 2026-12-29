module

public import Rankwidth.FirstMinor

/-! The initial probes remaining outside one child give a seed of
size at least d minus the number of row probes in that child. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Minor
open Finset Matrix
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {c : V → D} {p : Minor M}

def rows (p : Minor M) := univ.image p.row
def cols (p : Minor M) := univ.image p.col
def probes (p : Minor M) := p.rows ∪ p.cols
def occurrences (p : Minor M) (c : V → D) (t : D) :=
  (univ.filter fun i => c (p.row i) = t).card

omit [Fintype V] [DecidableEq V] in
theorem occurrence_count (p : Minor M) (c : V → D) :
    ∑ t ∈ p.rowRoles c, p.occurrences c t ≤ p.size := by
  have eq := sum_card_fiberwise_eq_card_filter univ (p.rowRoles c) (c ∘ p.row)
  exact eq.le.trans ((card_filter_le _ _).trans (card_univ.le))

omit [Fintype V] in
theorem probes_size (p : Minor M) : p.probes.card ≤ 2*p.size := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans card_univ.le)
    (card_image_le.trans card_univ.le))

theorem reuse (p : Minor M) (c : V → D) (t : D) :
    p.size ≤ (rectangle M (p.rows.filter fun x => c x ≠ t) p.cols).rank + p.occurrences c t := by
  have le : p.size ≤ (rectangle M p.rows p.cols).rank := by
    have bd := (rectangle M p.rows p.cols).rank_submatrix_le
      (fun i => ⟨p.row i,mem_image_of_mem _ (mem_univ i)⟩)
      (fun j => ⟨p.col j,mem_image_of_mem _ (mem_univ j)⟩)
    change (M.submatrix p.row p.col).rank ≤ _ at bd
    rwa [rank_of_det_ne_zero p.inv] at bd
  let A := p.rows.filter fun x => c x ≠ t
  let B := (univ.filter fun i => c (p.row i) = t).image p.row
  have sub : p.rows ⊆ A ∪ B := by
    intro x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    by_cases e : c (p.row i) = t
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨m,e⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ m,e⟩)
  have bd : (rectangle M B p.cols).rank ≤ p.occurrences c t := by
    apply (rectangle M B p.cols).rank_le_card_height.trans
    rw [Fintype.card_coe]
    exact card_image_le
  exact le.trans ((rectangle_mono M sub (Subset.refl _)).trans
    ((rows_rank_union M A p.cols B).trans (Nat.add_le_add_left bd _)))

def others (p : Minor M) (c : V → D) (t : D) :=
  expand c (p.rowRoles c \ {t})

def opposite (p : Minor M) (c : V → D) (t : D) :=
  expand c (insert t (p.colRoles c))

def box (p : Minor M) (c : V → D) (t : D) :=
  rectangle M (p.others c t) (p.opposite c t)

theorem First.box_cap (opt : p.First c) (t : D) : (p.box c t).rank ≤ p.size := by
  have sub : p.opposite c t ⊆ (p.others c t)ᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro m
    obtain ⟨hit,ne⟩ := mem_sdiff.mp (mem_expand.mp m)
    rcases mem_insert.mp (mem_expand.mp hx) with eq | col
    · exact ne (mem_singleton.mpr eq)
    · exact disjoint_left.mp opt.1.roles hit col
  exact (rectangle_mono M (Subset.refl _) sub).trans (opt.cap _)

def Uses {S T : Finset V} (u : Minor (rectangle M S T)) (P : Finset V) :=
  (∀ i, (u.row i).val ∈ P) ∧ (∀ j, (u.col j).val ∈ P)

theorem seed (p : Minor M) (c : V → D) (t : D) :
    ∃ u : Minor (p.box c t), u.Uses p.probes ∧ p.size ≤ u.size + p.occurrences c t := by
  let A := p.rows.filter fun x => c x ≠ t
  have l : A ⊆ p.others c t := by
    intro x m
    obtain ⟨hit,ne⟩ := mem_filter.mp m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    exact mem_expand.mpr (mem_sdiff.mpr ⟨mem_image_of_mem (c ∘ p.row) hi,by simpa using ne⟩)
  have r : p.cols ⊆ p.opposite c t := by
    intro x m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_expand.mpr (mem_insert_of_mem (mem_image_of_mem (c ∘ p.col) hj))
  obtain ⟨v,_,_,full⟩ := (zero (rectangle M A p.cols)).complete
  let u : Minor (p.box c t) := {
    L := v.L
    row := fun i => ⟨v.row i,l (v.row i).property⟩
    col := fun i => ⟨v.col i,r (v.col i).property⟩
    inv := v.inv }
  refine ⟨u,⟨fun i => mem_union_left _ (mem_filter.mp (v.row i).property).1,
    fun j => mem_union_right _ (v.col j).property⟩,?_⟩
  change p.size ≤ v.size + _
  rw [full]
  exact p.reuse c t

end Rankwidth.Minor
end
