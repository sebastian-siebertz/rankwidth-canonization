module

public import Rankwidth.Rows
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Reconstruction from a nonsingular minor. This works over any field,
including at rank zero and with rectangular parent matrices. -/
@[expose] public section
namespace Rankwidth
open Matrix Finset
variable {K I J L : Type} [Field K] [Fintype L] [DecidableEq L]

/-- Equation (1) follows from the failure to extend the minor by just
this pair. In particular global maximality is unnecessary here. -/
theorem decode (A : Matrix L L K) (B : Matrix L Unit K)
    (C : Matrix Unit L K) (D : Matrix Unit Unit K)
    (inv : A.det ≠ 0) (blocked : (fromBlocks A B C D).det = 0) :
    D = C * A⁻¹ * B := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr inv)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (D - C * A⁻¹ * B)] at blocked
  have eq := sub_eq_zero.mp (mul_eq_zero.mp blocked |>.resolve_left inv :
    D () () - (C * A⁻¹ * B) () () = 0)
  ext i j
  exact eq

/-- At full rank the probes recover the entire rectangle, also for
the extra rectangles used to separate children on the same side. -/
theorem reconstruct [Fintype I] [Fintype J] (M : Matrix I J K)
    (rows : L → I) (cols : L → J) (inv : (M.submatrix rows cols).det ≠ 0)
    (full : M.rank ≤ Fintype.card L) :
    M = (M.submatrix id cols) * (M.submatrix rows cols)⁻¹ * (M.submatrix rows id) := by
  ext i j
  let u := fun _ : Unit => i
  let v := fun _ : Unit => j
  let A := M.submatrix rows cols
  let B := M.submatrix rows v
  let C := M.submatrix u cols
  let D := M.submatrix u v
  have bound : (fromBlocks A B C D).rank ≤ M.rank := by
    have e : fromBlocks A B C D = M.submatrix (Sum.elim rows u) (Sum.elim cols v) := by
      ext x y
      cases x <;> cases y <;> rfl
    rw [e]
    exact rank_submatrix_le ..
  have no : (fromBlocks A B C D).det = 0 := by
    by_contra h
    rw [rank_of_det_ne_zero h, Fintype.card_sum, Fintype.card_unit] at bound
    omega
  have q := congrArg (fun N : Matrix Unit Unit K => N () ()) (decode A B C D inv no)
  exact q

/-- A rank bound inside a piece and the parent order add, regardless
of the number of siblings. -/
theorem child_order {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V Bit) (sym : ∀ i j, M i j = M j i)
    {Y X : Finset V} (sub : Y ⊆ X) :
    cutRank M Y ≤ (rectangle M Y (X \ Y)).rank + cutRank M X := by
  have eq : Yᶜ = X \ Y ∪ Xᶜ := by
    ext x
    have : x ∈ Y → x ∈ X := fun m => sub m
    simp; tauto
  rw [cutRank,rectangle_swap M Y Yᶜ sym,eq]
  have z := rows_rank_union M (X \ Y) Y Xᶜ
  rw [rectangle_swap M (X \ Y) Y sym,rectangle_swap M Xᶜ Y sym] at z
  exact z.trans (Nat.add_le_add_left (rectangle_mono M sub (Subset.refl Xᶜ)) _)

end Rankwidth
