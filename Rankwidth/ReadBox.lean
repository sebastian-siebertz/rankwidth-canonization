module

public import Rankwidth.Records

/-! A decoder which uses only a rectangular table and two visible
vectors. Choose a full minor inside the stored rectangle. The border
is singular if adjoining the two vertices does not increase rank. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Matrix Finset
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

def pivot (A : Matrix I J Bit) := (Minor.zero A).complete.choose

omit [Fintype I] in
theorem pivot_full (A : Matrix I J Bit) : (pivot A).size = A.rank :=
  (Minor.zero A).complete.choose_spec.choose_spec.2

def read (A : Matrix I J Bit) (l : J → Bit) (r : I → Bit) : Bit :=
  let m := pivot A
  let row : Matrix Unit m.L Bit := Matrix.of fun _ i => l (m.col i)
  let col : Matrix m.L Unit Bit := Matrix.of fun i _ => r (m.row i)
  (row * (A.submatrix m.row m.col)⁻¹ * col) () ()

omit [Fintype I] [DecidableEq V] in
theorem read_eq (M : Matrix V V Bit) (S T : Finset V)
    (u : I → V) (v : J → V) (x y : V)
    (l : ∀ i, u i ∈ S) (r : ∀ i, v i ∈ T) (hx : x ∈ S) (hy : y ∈ T)
    (cap : (rectangle M S T).rank ≤ (M.submatrix u v).rank) :
    read (M.submatrix u v) (fun j => M x (v j)) (fun i => M (u i) y) = M x y := by
  let A := M.submatrix u v
  let m := pivot A
  let B : Matrix m.L Unit Bit := Matrix.of fun i _ => M (u (m.row i)) y
  let C : Matrix Unit m.L Bit := Matrix.of fun _ j => M x (v (m.col j))
  let D : Matrix Unit Unit Bit := Matrix.of fun _ _ => M x y
  let N := fromBlocks (A.submatrix m.row m.col) B C D
  let a : m.L ⊕ Unit → ↥S := Sum.elim (fun i => ⟨_,l (m.row i)⟩) (fun _ => ⟨x,hx⟩)
  let b : m.L ⊕ Unit → ↥T := Sum.elim (fun j => ⟨_,r (m.col j)⟩) (fun _ => ⟨y,hy⟩)
  have eq : N = (rectangle M S T).submatrix a b := by
    ext i j
    cases i <;> cases j <;> rfl
  have blocked : N.det = 0 := by
    by_contra nz
    have le : N.rank ≤ A.rank := eq ▸ ((rectangle M S T).rank_submatrix_le a b).trans cap
    rw [rank_of_det_ne_zero nz,Fintype.card_sum,Fintype.card_unit] at le
    have size : Fintype.card m.L = A.rank := pivot_full A
    omega
  exact congrArg (fun U : Matrix Unit Unit Bit => U () ()) (decode _ B C D m.inv blocked).symm

variable {D : Type} [DecidableEq D] {c : V → D} {M : Matrix V V Bit} {P : Finset V}

variable {Z : Type}

structure Listing (P : Finset V) (Z : Type) where
  vertex : Z → V
  covers : ∀ i, i ∈ P ↔ ∃ z, vertex z = i

def identityList (P : Finset V) : Listing P ↥P :=
  ⟨Subtype.val, fun i => ⟨fun h => ⟨⟨i,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ z.property⟩⟩

def rowBits (M : Matrix V V Bit) (c : V → D) (s : Listing P Z) (x : V) (i : Z) :=
  if c x = c (s.vertex i) then none else some (M x (s.vertex i))

def visible (M : Matrix V V Bit) (c : V → D) (s : Listing P Z) : Matrix Z Z Bit :=
  Matrix.of fun i j => (rowBits M c s (s.vertex i) j).getD 0

def fetch {Z : Type} (A : Matrix Z Z Bit) (S T : Finset Z) (l r : Z → Option Bit) :=
  read (A.submatrix (fun i : ↥S => i.val) (fun j : ↥T => j.val))
    (fun j => (l j).getD 0) (fun i => (r i).getD 0)

variable [Fintype Z] (s : Listing P Z)

def slots (s : Listing P Z) (S : Finset V) := univ.filter (fun i => s.vertex i ∈ S)

def cost (M : Matrix V V Bit) (P S T : Finset V) :=
  (rectangle M (P ∩ S) (P ∩ T)).rank

theorem listed_rank (M : Matrix V V Bit) (R T : Finset V) :
    (M.submatrix (fun i : ↥(slots s R) => s.vertex i.val)
      (fun j : ↥(slots s T) => s.vertex j.val)).rank = cost M P R T := by
  let u := fun i : ↥(slots s R) => s.vertex i.val
  let v := fun j : ↥(slots s T) => s.vertex j.val
  apply le_antisymm
  · have pick (A) (i : ↥(slots s A)) : s.vertex i ∈ P ∩ A := mem_inter.mpr
      ⟨(s.covers _).mpr ⟨i.val,rfl⟩,(mem_filter.mp i.property).2⟩
    exact (rectangle M (P ∩ R) (P ∩ T)).rank_submatrix_le
      (fun i => ⟨_,pick R i⟩) (fun j => ⟨_,pick T j⟩)
  · have take (A : Finset V) (i : ↥(P ∩ A)) : ∃ j : ↥(slots s A), s.vertex j = i := by
      obtain ⟨j,h⟩ := (s.covers _).mp (mem_inter.mp i.property).1
      exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_inter.mp i.property).2⟩⟩,h⟩
    choose atSlot val using take
    have eq : rectangle M (P ∩ R) (P ∩ T) =
        (M.submatrix u v).submatrix (atSlot R) (atSlot T) := by
      ext i j
      change M i j = M (s.vertex (atSlot R i)) (s.vertex (atSlot T j))
      rw [val,val]
    unfold cost
    rw [eq]
    exact rank_submatrix_le ..

theorem visible_rank (M : Matrix V V Bit) (R T : Finset V)
    (apart : ∀ i ∈ R, ∀ j ∈ T, c i ≠ c j) :
    (rectangle (visible M c s) (slots s R) (slots s T)).rank = cost M P R T := by
  rw [← listed_rank s]
  congr 1
  ext i j
  have ne := apart _ (mem_filter.mp i.property).2 _ (mem_filter.mp j.property).2
  simp [rectangle,visible,rowBits,ne]

theorem fetch_eq (sym : ∀ i j, M i j = M j i)
    (R T S U : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ U)
    (left : P ∩ R ⊆ S) (right : P ∩ T ⊆ U)
    (apart : ∀ i ∈ S, ∀ j ∈ U, c i ≠ c j)
    (full : (rectangle M S U).rank ≤ cost M P R T) :
    fetch (visible M c s) (slots s R) (slots s T)
      (rowBits M c s x) (rowBits M c s y) = M x y := by
  let u := fun i : ↥(slots s R) => s.vertex i.val
  let v := fun j : ↥(slots s T) => s.vertex j.val
  have l (i) : u i ∈ S := left (mem_inter.mpr ⟨(s.covers _).mpr ⟨i.val,rfl⟩,(mem_filter.mp i.property).2⟩)
  have r (j) : v j ∈ U := right (mem_inter.mpr ⟨(s.covers _).mpr ⟨j.val,rfl⟩,(mem_filter.mp j.property).2⟩)
  have cap : (rectangle M S U).rank ≤ (M.submatrix u v).rank := by
    exact full.trans (listed_rank s M R T).ge
  have same : (visible M c s).submatrix (fun i : ↥(slots s R) => i.val)
      (fun j : ↥(slots s T) => j.val) = M.submatrix u v := by
    ext i j
    have ne := apart _ (l i) _ (r j)
    simp [visible,rowBits,u,v] at ne ⊢
    simp [ne]
  rw [fetch,same,← read_eq M S U u v x y l r hx hy cap]
  congr 1
  · funext j
    have ne := apart _ hx _ (r j)
    simp [rowBits,v] at ne ⊢
    simp [ne]
  · funext i
    have ne := (apart _ (l i) _ hy).symm
    simp [rowBits,u] at ne ⊢
    simp [ne,sym y]

end Rankwidth.Probe
end
