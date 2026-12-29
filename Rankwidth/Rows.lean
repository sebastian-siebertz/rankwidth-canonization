module

public import Rankwidth.CutRank
public import Mathlib.FieldTheory.Finiteness

/-! Exterior row bases. We work with distinct rows, even when their
multiplicities in the graph are large. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Module Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (M : Matrix V V Bit) (X Y : Finset V)

def rowsOn : Submodule Bit (↥Y → Bit) :=
  Submodule.span Bit ((fun i => fun j : Y => M i j) '' (X : Set V))

omit [DecidableEq V] in
theorem rows_dim : finrank Bit (rowsOn M X Y) = (rectangle M X Y).rank := by
  rw [← Matrix.finrank_span_range_row]
  have e : (fun i => fun j : Y => M i j) '' (X : Set V) =
      Set.range (rectangle M X Y).row := by
    ext z
    exact ⟨fun ⟨i,hi,hy⟩ => ⟨⟨i,hi⟩,hy⟩, fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩⟩
  rw [rowsOn,e]

omit [Fintype V] [DecidableEq V] in
theorem rows_mono {R S : Finset V} (h : R ⊆ S) : rowsOn M R Y ≤ rowsOn M S Y :=
  Submodule.span_mono (Set.image_mono h)

omit [DecidableEq V] in
theorem rectangle_mono {R S U W : Finset V} (h : R ⊆ S) (k : U ⊆ W) :
    (rectangle M R U).rank ≤ (rectangle M S W).rank :=
  (rectangle M S W).rank_submatrix_le (fun i : R => ⟨i, h i.property⟩)
    (fun j : U => ⟨j, k j.property⟩)

omit [DecidableEq V] in
theorem rectangle_swap (sym : ∀ i j, M i j = M j i) :
    (rectangle M X Y).rank = (rectangle M Y X).rank := by
  rw [← Matrix.rank_transpose (rectangle M Y X)]
  congr 1
  ext i j
  exact sym i j

omit [Fintype V] in
theorem rows_union (Z : Finset V) :
    rowsOn M (X ∪ Z) Y = rowsOn M X Y ⊔ rowsOn M Z Y := by
  simp only [rowsOn, coe_union, Set.image_union, Submodule.span_union]

theorem rows_rank_union (Z : Finset V) :
    (rectangle M (X ∪ Z) Y).rank ≤
      (rectangle M X Y).rank + (rectangle M Z Y).rank := by
  rw [← rows_dim, ← rows_dim, ← rows_dim, rows_union]
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowsOn M X Y) (rowsOn M Z Y)
  omega

/-- A rank-r matrix admits r actual rows of rank r, also for r = 0. -/
theorem select_rows (r : ℕ) (h : r ≤ (rectangle M X Y).rank) :
    ∃ B ⊆ X, B.card = r ∧ (rectangle M B Y).rank = r := by
  induction r with
  | zero =>
    refine ⟨∅, empty_subset _, rfl, ?_⟩
    simpa using (rectangle M ∅ Y).rank_le_card_height
  | succ r ih =>
    obtain ⟨B,hB,hc,hr⟩ := ih (by omega)
    have wit : ∃ i ∈ X, (fun j : Y => M i j) ∉ rowsOn M B Y := by
      by_contra! hno
      have inc : rowsOn M X Y ≤ rowsOn M B Y := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact hno i hi
      have := Submodule.finrank_mono inc
      rw [rows_dim, rows_dim] at this
      omega
    obtain ⟨i,hi,out⟩ := wit
    have notin : i ∉ B := fun m => out (Submodule.subset_span ⟨i,m,rfl⟩)
    have card : (insert i B).card = r + 1 := by rw [card_insert_of_notMem notin,hc]
    refine ⟨insert i B, insert_subset hi hB, card, le_antisymm ?_ ?_⟩
    · simpa only [Fintype.card_coe, card] using (rectangle M (insert i B) Y).rank_le_card_height
    · by_contra! lt
      have eq := Submodule.eq_of_le_of_finrank_le
        (rows_mono M Y (subset_insert i B)) (by rw [rows_dim,rows_dim]; omega)
      exact out (eq.symm ▸ (show (fun j : Y => M i j) ∈ rowsOn M (insert i B) Y from
        Submodule.subset_span ⟨i, mem_insert_self ..,rfl⟩))

omit [DecidableEq V] in
/-- Once a set of rows spans, it still spans after deleting any columns. -/
theorem restrict_rows {B S : Finset V} (sub : B ⊆ X)
    (basis : (rectangle M B Y).rank = (rectangle M X Y).rank) (hs : S ⊆ Y) :
    (rectangle M B S).rank = (rectangle M X S).rank := by
  let p := LinearMap.funLeft Bit Bit (fun j : S => (⟨j,hs j.property⟩ : Y))
  have eq := Submodule.eq_of_le_of_finrank_le (rows_mono M Y sub)
    (by rw [rows_dim, rows_dim, basis])
  have proj (T : Finset V) : Submodule.map p (rowsOn M T Y) = rowsOn M T S := by
    rw [rowsOn, Submodule.map_span, Set.image_image]
    rfl
  rw [← rows_dim, ← rows_dim, ← proj, ← proj, eq]

/-- Every subset of independent marker rows contributes its full size. -/
theorem independent_subset (ind : (rectangle M X Y).rank = X.card)
    {A : Finset V} (h : A ⊆ X) : (rectangle M A Y).rank = A.card := by
  have add := rows_rank_union M A Y (X \ A)
  rw [union_sdiff_of_subset h, ind] at add
  have r := (rectangle M (X \ A) Y).rank_le_card_height
  have t := (rectangle M A Y).rank_le_card_height
  rw [Fintype.card_coe, card_sdiff_of_subset h] at r
  rw [Fintype.card_coe] at t
  have := card_le_card h
  omega

/-- A port is a row of the cut matrix, with multiplicity forgotten. -/
abbrev Ports := ↥(Set.range (rectangle M X Xᶜ).row)

theorem port_count : Nat.card (Ports M X) ≤ 2 ^ cutRank M X := by
  classical
  let U := Submodule.span Bit (Set.range (rectangle M X Xᶜ).row)
  let g : Ports M X → U := fun p => ⟨p.val, Submodule.subset_span p.property⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun z : U => z.val) e)
  let : Fintype U := Fintype.ofFinite U
  have h := Nat.card_le_card_of_injective g inj
  rw [Nat.card_eq_fintype_card (α := ↥U), Module.card_eq_pow_finrank (K := Bit),
    show Fintype.card Bit = 2 from ZMod.card 2] at h
  simpa only [U, Matrix.finrank_span_range_row, cutRank] using h

/-- This counts even the dependent tuples. In particular it bounds the
size of a table indexed by ordered bases chosen among the ports. -/
theorem table_count :
    Nat.card (Fin (cutRank M X) → Ports M X) ≤ 2 ^ (cutRank M X ^ 2) := by
  rw [Nat.card_fun, Nat.card_fin, sq, pow_mul]
  exact Nat.pow_le_pow_left (port_count M X) _

end Rankwidth
end
