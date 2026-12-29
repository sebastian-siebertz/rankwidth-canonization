module

public import Rankwidth.Types

/-! A maximum separated minor exists, including for a zero matrix.
Its size is the maximum order of a cut between unions of children. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Minor
open Finset Matrix
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {b : ℕ} {c : V → D} {p : Minor M}

def zero {I J : Type} (A : Matrix I J Bit) : Minor A where
  L := Empty
  row := Empty.elim
  col := Empty.elim
  inv := by rw [det_isEmpty]; exact one_ne_zero

def liftRect {S T : Finset V} (u : Minor (rectangle M S T)) : Minor M where
  L := u.L
  row i := u.row i
  col j := u.col j
  inv := u.inv

def First (p : Minor M) (c : V → D) :=
  p.separated c ∧ ∀ u : Minor M, u.separated c → u.size ≤ p.size

theorem first_exists (h : BoundedUnions M c b) : ∃ p : Minor M, p.First c ∧ p.size ≤ b := by
  classical
  let F := (range (b+1)).filter fun n => ∃ p : Minor M, p.separated c ∧ p.size = n
  have mem (u : Minor M) (s : u.separated c) : u.size ∈ F :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (separated_bound h s)),u,s,rfl⟩
  have ne : F.Nonempty := ⟨_,mem (zero M) (fun i => Empty.elim i)⟩
  obtain ⟨p,sep,eq⟩ := (mem_filter.mp (max'_mem F ne)).2
  exact ⟨p,⟨sep,fun u t => (le_max' F _ (mem u t)).trans eq.ge⟩,separated_bound h sep⟩

theorem First.cap (opt : p.First c) : BoundedUnions M c p.size := by
  intro S
  let W := expand c S
  obtain ⟨u,_,_,eq⟩ := (zero (rectangle M W Wᶜ)).complete
  have sep : u.liftRect.separated c := by
    intro i j e
    have m := mem_expand.mp (u.row i).property
    change c (u.row i) = c (u.col j) at e
    rw [e] at m
    exact mem_compl.mp (u.col j).property (mem_expand.mpr m)
  exact eq.ge.trans (opt.2 _ sep)

def flip (p : Minor M) (sym : ∀ i j, M i j = M j i) : Minor M where
  L := p.L
  row := p.col
  col := p.row
  inv := by
    rw [show M.submatrix p.col p.row = (M.submatrix p.row p.col)ᵀ by
      ext i j; exact sym _ _,det_transpose]
    exact p.inv

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem First.flip (opt : p.First c) (sym : ∀ i j, M i j = M j i) :
    (p.flip sym).First c :=
  ⟨fun i j => (opt.1 j i).symm,opt.2⟩

def rowRoles (p : Minor M) (c : V → D) := univ.image (c ∘ p.row)
def colRoles (p : Minor M) (c : V → D) := univ.image (c ∘ p.col)

omit [Fintype V] [DecidableEq V] in
theorem separated.roles (sep : p.separated c) : Disjoint (p.rowRoles c) (p.colRoles c) := by
  apply disjoint_left.mpr
  intro x r s
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  obtain ⟨j,_,e⟩ := mem_image.mp s
  exact sep i j e.symm

omit [Fintype V] [DecidableEq V] in
theorem First.blocked (opt : p.First c) {x y : V}
    (l : c x ∉ p.colRoles c) (r : c y ∉ p.rowRoles c) (diff : c x ≠ c y) :
    (p.border x y).det = 0 := by
  by_contra nz
  have sep : (p.append x y nz).separated c := by
    rintro (i|i) (j|j)
    · exact opt.1 i j
    · exact fun e => r (mem_image.mpr ⟨i,mem_univ _,e⟩)
    · exact fun e => l (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    · exact diff
  have := opt.2 _ sep
  have := (Adds.next (Adds.start (p := p)) x y nz).size_eq
  omega

end Rankwidth.Minor
end
