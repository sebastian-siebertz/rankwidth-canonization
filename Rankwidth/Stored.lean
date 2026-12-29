module

public import Rankwidth.ProbeScore

/-! Only the two sides of the first probe lists, the common table
and two masked records enter the decoder. A blank is never read as
an adjacency value in the selected rectangle. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Finset Matrix Minor
variable {Z : Type} [DecidableEq Z]

def hit (A : Finset Z) (r : Z → Option Bit) := ∃ i ∈ A, r i = none

def withinSide (C : Matrix Z Z Bit) (A B : Finset Z) (l r : Z → Option Bit) :=
  fetch C (A.filter fun i => r i ≠ none) (B ∪ A.filter fun i => r i = none) l r

open Classical in
def stored (C : Matrix Z Z Bit) (A B : Finset Z) (l r : Z → Option Bit) :=
  if hit A l ∧ hit A r then withinSide C A B l r
  else if hit B l ∧ hit B r then withinSide C B A l r
  else if hit B l ∨ hit A r then fetch C A B r l
  else fetch C A B l r

variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {c : V → D} {M : Matrix V V Bit} {P : Finset V} {p : Minor M} {x y : V}

variable [Fintype Z]

def left (p : Minor M) (c : V → D) (s : Listing P Z) := slots s (expand c (p.rowRoles c))
def right (p : Minor M) (c : V → D) (s : Listing P Z) := slots s (expand c (p.colRoles c))

variable (s : Listing P Z)

omit [DecidableEq Z] in
theorem hit_left (incl : p.probes ⊆ P) :
    hit (left p c s) (rowBits M c s x) ↔ c x ∈ p.rowRoles c := by
  constructor
  · rintro ⟨i,m,e⟩
    have eq : c x = c (s.vertex i) := by
      by_contra n
      simp [rowBits,n] at e
    rw [eq]
    exact mem_expand.mp (mem_filter.mp m).2
  · intro m
    obtain ⟨i,h,e⟩ := mem_image.mp m
    have mi : p.row i ∈ P := incl (mem_union_left _ (mem_image_of_mem _ h))
    obtain ⟨z,hz⟩ := (s.covers _).mp mi
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,mem_expand.mpr (by rw [hz]; exact mem_image_of_mem (c ∘ p.row) h)⟩,
      by simp [hz,rowBits,show c x = c (p.row i) from e.symm]⟩

theorem read_same_side (sym : ∀ i j, M i j = M j i) (opt : p.First c)
    (full : Full p c P) (l : c x ∈ p.rowRoles c) (r : c y ∈ p.rowRoles c)
    (ne : c x ≠ c y) :
    withinSide (visible M c s) (left p c s) (right p c s)
      (rowBits M c s x) (rowBits M c s y) = M x y := by
  have a : (left p c s).filter (fun i => rowBits M c s y i ≠ none) =
      slots s (p.others c (c y)) := by
    ext z
    by_cases eq : c (s.vertex z) = c y <;>
      simp [left,slots,rowBits,others,mem_expand,eq,eq_comm (a := c y) (b := c (s.vertex z))]
  have b : right p c s ∪ (left p c s).filter (fun i => rowBits M c s y i = none) =
      slots s (p.opposite c (c y)) := by
    ext z
    by_cases eq : c (s.vertex z) = c y
    · simp [left,right,slots,rowBits,opposite,mem_expand,eq,r]
    · simp [left,right,slots,rowBits,opposite,mem_expand,eq,Ne.symm eq]
  rw [withinSide,a,b]
  apply fetch_eq s sym _ _ (p.others c (c y)) (p.opposite c (c y)) _ _
    inter_subset_right inter_subset_right _ (full _ r)
  · exact mem_expand.mpr (mem_sdiff.mpr ⟨l,by simpa using ne⟩)
  · exact mem_expand.mpr (mem_insert_self _ _)
  · intro i hi j hj eq
    obtain ⟨m,n⟩ := mem_sdiff.mp (mem_expand.mp hi)
    rw [eq] at m n
    rcases mem_insert.mp (mem_expand.mp hj) with u | g
    · exact n (mem_singleton.mpr u)
    · exact disjoint_left.mp opt.1.roles m g

omit [DecidableEq Z] in
theorem read_opposite (sym : ∀ i j, M i j = M j i) (opt : p.First c)
    (incl : p.probes ⊆ P) (l : c x ∉ p.colRoles c) (r : c y ∉ p.rowRoles c)
    (ne : c x ≠ c y) :
    fetch (visible M c s) (left p c s) (right p c s)
      (rowBits M c s x) (rowBits M c s y) = M x y := by
  let L := expand c (p.rowRoles c)
  let R := expand c (p.colRoles c)
  let S := expand c (insert (c x) (p.rowRoles c))
  have apart (u) (m : u ∈ S) (v) (n : v ∈ Sᶜ) : c u ≠ c v := by
    intro eq
    exact mem_compl.mp n (mem_expand.mpr (eq ▸ mem_expand.mp m))
  have upper : (rectangle M S Sᶜ).rank ≤ p.size := opt.cap _
  have lower : p.size ≤ cost M P L R := by
    have a (i) : p.row i ∈ P ∩ L := mem_inter.mpr
      ⟨incl (mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
        mem_expand.mpr (mem_image_of_mem (c ∘ p.row) (mem_univ _))⟩
    have b (j) : p.col j ∈ P ∩ R := mem_inter.mpr
      ⟨incl (mem_union_right _ (mem_image_of_mem _ (mem_univ _))),
        mem_expand.mpr (mem_image_of_mem (c ∘ p.col) (mem_univ _))⟩
    have bd : (M.submatrix p.row p.col).rank ≤ cost M P L R :=
      (rectangle M (P ∩ L) (P ∩ R)).rank_submatrix_le (fun i => ⟨_,a i⟩) (fun j => ⟨_,b j⟩)
    rwa [rank_of_det_ne_zero p.inv] at bd
  apply fetch_eq s sym L R S Sᶜ _ _ _ _ apart (upper.trans lower)
  · exact mem_expand.mpr (mem_insert_self _ _)
  · exact mem_compl.mpr (fun m => (mem_insert.mp (mem_expand.mp m)).elim ne.symm r)
  · exact fun _ m => mem_expand.mpr (mem_insert_of_mem (mem_expand.mp (mem_inter.mp m).2))
  · intro i m
    have u := mem_expand.mp (mem_inter.mp m).2
    apply mem_compl.mpr
    intro e
    rcases mem_insert.mp (mem_expand.mp e) with a | b
    · exact l (a ▸ u)
    · exact disjoint_left.mp opt.1.roles b u

theorem stored_correct (sym : ∀ i j, M i j = M j i) (opt : p.First c)
    (win : Wins sym p c P) (ne : c x ≠ c y) :
    stored (visible M c s) (left p c s) (right p c s)
      (rowBits M c s x) (rowBits M c s y) = M x y := by
  classical
  have incl := win.1.1
  have inc : (p.flip sym).probes ⊆ P := by
    rw [show (p.flip sym).probes = p.probes from union_comm p.cols p.rows]
    exact incl
  have hitR (u : V) : hit (right p c s) (rowBits M c s u) ↔ c u ∈ p.colRoles c :=
    hit_left (p := p.flip sym) s inc
  obtain ⟨a,b⟩ := winners_full opt win
  simp only [stored,hit_left s incl,hitR]
  split
  · next l => exact read_same_side s sym opt a l.1 l.2 ne
  · next l =>
    split
    · next r =>
      have step := read_same_side s sym (opt.flip sym) b r.1 r.2 ne
      rw [show left (p.flip sym) c s = right p c s from rfl,
        show right (p.flip sym) c s = left p c s from rfl] at step
      exact step
    · next r =>
      split
      · next e =>
        rw [sym x y]
        apply read_opposite s sym opt incl _ _ ne.symm
        · intro m
          exact e.elim (fun h => r ⟨h,m⟩) (fun h => disjoint_left.mp opt.1.roles h m)
        · intro m
          exact e.elim (fun h => disjoint_left.mp opt.1.roles m h) (fun h => l ⟨m,h⟩)
      · next e => exact read_opposite s sym opt incl (fun h => e (.inl h)) (fun h => e (.inr h)) ne

theorem bounds {b : ℕ} (h : BoundedUnions M c b) (opt : p.First c) (ok : Allowed p c P) :
    P.card ≤ 6*b ∧ (P.image c).card ≤ 2*b := by
  have cap := separated_bound h opt.1
  have sub : P.image c ⊆ p.touched c := by
    intro i m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_expand.mp (ok.2.1 hx)
  exact ⟨ok.2.2.trans (Nat.mul_le_mul_left _ cap),
    (card_le_card sub).trans ((p.touched_size c).trans (Nat.mul_le_mul_left _ cap))⟩

end Rankwidth.Probe
end
