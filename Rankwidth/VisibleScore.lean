module

public import Rankwidth.ScanMinimum

/-! The numerical comparison of two probe specifications uses only
their stored bits. Role names may be changed by any injection. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Finset Matrix Minor
variable {V D R Z : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  [Fintype Z] [DecidableEq Z] [DecidableEq R]
  {c : V → D} {M : Matrix V V Bit} {P : Finset V}
  {role : Z → R} {s : Listing P Z} {a : R ↪ D}

def tally (C : Matrix Z Z Bit) (role : Z → R) (S T : Finset R) :=
  ∑ r ∈ S, (rectangle C (expand role (S \ {r})) (expand role (insert r T))).rank

omit [DecidableEq Z] in
theorem slots_map (pos : ∀ i, c (s.vertex i) = a (role i)) (S : Finset R) :
    slots s (expand c (S.map a)) = expand role S := by
  ext i
  simp [slots,mem_expand,pos]

omit [DecidableEq Z] in
theorem tally_eq {p : Minor M} (sep : p.separated c)
    (pos : ∀ i, c (s.vertex i) = a (role i)) {S T : Finset R}
    (l : p.rowRoles c = S.map a) (r : p.colRoles c = T.map a) :
    tally (common M c s.vertex) role S T = score p c P := by
  unfold score tally
  rw [l,sum_map]
  apply sum_congr rfl
  intro i _
  have apart : ∀ x ∈ p.others c (a i), ∀ y ∈ p.opposite c (a i), c x ≠ c y := by
    intro x hx y hy eq
    obtain ⟨hit,ne⟩ := mem_sdiff.mp (mem_expand.mp hx)
    rw [eq] at hit ne
    rcases mem_insert.mp (mem_expand.mp hy) with e | g
    · exact ne (mem_singleton.mpr e)
    · exact disjoint_left.mp sep.roles hit g
  rw [← visible_rank s M _ _ apart]
  have L : slots s (p.others c (a i)) = expand role (S \ {i}) := by
    rw [← slots_map pos,others,l,map_sdiff,map_singleton]
  have R' : slots s (p.opposite c (a i)) = expand role (insert i T) := by
    rw [← slots_map pos,opposite,r,map_insert]
  rw [L,R']
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]

structure Layout (I R Z : Type) where
  role : Z → R
  row : I → Z
  col : I → Z

namespace Layout
variable (h : Layout I R Z)

def A := univ.image (h.role ∘ h.row)
def B := univ.image (h.role ∘ h.col)

structure Valid (C : Matrix Z Z Bit) : Prop where
  apart : ∀ i j, h.role (h.row i) ≠ h.role (h.col j)
  support : ∀ z, h.role z ∈ h.A ∪ h.B
  inv : (C.submatrix h.row h.col).det ≠ 0

def prize (C : Matrix Z Z Bit) := tally C h.role h.A h.B + tally C h.role h.B h.A

def decode (C : Matrix Z Z Bit) := stored C (expand h.role h.A) (expand h.role h.B)

variable {h}

structure Represents (s : Listing P Z) (a : R ↪ D) (h : Layout I R Z)
    (p : Minor M) (c : V → D) : Prop where
  pos : ∀ i, c (s.vertex i) = a (h.role i)
  sep : p.separated c
  size : p.size = Fintype.card I
  incl : p.probes ⊆ P
  rows : p.rowRoles c = h.A.map a
  cols : p.colRoles c = h.B.map a

variable {p : Minor M}

omit [DecidableEq I] [DecidableEq Z] in
theorem Represents.prize_eq (w : Represents s a h p c) (sym : ∀ i j, M i j = M j i) :
    h.prize (common M c s.vertex) = score p c P + score (p.flip sym) c P := by
  exact congrArg₂ (· + ·) (tally_eq w.sep w.pos w.rows w.cols)
    (tally_eq (p := p.flip sym) (fun i j => (w.sep j i).symm) w.pos w.cols w.rows)

omit [DecidableEq I] in
theorem Represents.read (w : Represents s a h p c) {sym : ∀ i j, M i j = M j i}
    (opt : p.First c) (won : Wins sym p c P) {x y : V} (ne : c x ≠ c y) :
    h.decode (common M c s.vertex) (mask M c s.vertex x) (mask M c s.vertex y) = M x y := by
  have eq := stored_correct s sym opt won ne
  rw [left,right,w.rows,w.cols,slots_map w.pos,slots_map w.pos] at eq
  exact eq

end Layout
end Rankwidth.Probe
end
