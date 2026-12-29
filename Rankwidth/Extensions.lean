module

public import Rankwidth.Probes

/-! The second maximization in Section 3.1. Each rectangle has its own
row and column sets. The first minor in each rectangle is fixed, and we
may append any row and column that keep the determinant nonzero. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Matrix Finset

structure Minor {K I J : Type} [Field K] (M : Matrix I J K) where
  L : Type
  [finite : Fintype L]
  [eq : DecidableEq L]
  row : L → I
  col : L → J
  inv : (M.submatrix row col).det ≠ 0

attribute [instance] Minor.finite Minor.eq

namespace Minor
variable {K I J : Type} [Field K] {M : Matrix I J K}

def size (p : Minor M) := Fintype.card p.L

def border (p : Minor M) (x : I) (y : J) :=
  M.submatrix (Sum.elim p.row (fun _ : Unit => x)) (Sum.elim p.col (fun _ : Unit => y))

def append (p : Minor M) (x : I) (y : J) (h : (p.border x y).det ≠ 0) : Minor M where
  L := p.L ⊕ Unit
  row := Sum.elim p.row (fun _ => x)
  col := Sum.elim p.col (fun _ => y)
  inv := h

inductive Adds (p : Minor M) : Minor M → ℕ → Prop
  | start : Adds p p 0
  | next {q : Minor M} {s : ℕ} (a : Adds p q s) (x : I) (y : J)
      (h : (q.border x y).det ≠ 0) : Adds p (q.append x y h) (s+1)

theorem Adds.size_eq {p q : Minor M} {s : ℕ} (a : Adds p q s) : q.size = p.size + s := by
  induction a with
  | start => simp
  | @next q s _ x y h ih =>
    have e : (q.append x y h).size = q.size + 1 := by
      change Fintype.card (q.L ⊕ Unit) = Fintype.card q.L + 1
      rw [Fintype.card_sum, Fintype.card_unit]
    omega

variable [Fintype J]

theorem size_le (p : Minor M) : p.size ≤ M.rank := by
  have t := M.rank_submatrix_le p.row p.col
  rw [rank_of_det_ne_zero p.inv] at t
  exact t

/-- If all borders were singular, the whole rectangle would factor
through the minor. Thus a deficient minor can always be extended. -/
theorem extend (p : Minor M) (small : p.size < M.rank) :
    ∃ x y, (p.border x y).det ≠ 0 := by
  by_contra! h
  have fac : M = M.submatrix id p.col * (M.submatrix p.row p.col)⁻¹ *
      M.submatrix p.row id := by
    ext x y
    let u := fun _ : Unit => x
    let v := fun _ : Unit => y
    have e : fromBlocks (M.submatrix p.row p.col) (M.submatrix p.row v)
        (M.submatrix u p.col) (M.submatrix u v) = p.border x y := by
      ext i j
      cases i <;> cases j <;> rfl
    have q := decode _ _ _ _ p.inv (e ▸ h x y : (fromBlocks (M.submatrix p.row p.col)
      (M.submatrix p.row v) (M.submatrix u p.col) (M.submatrix u v)).det = 0)
    exact congrArg (fun N : Matrix Unit Unit K => N () ()) q
  apply small.not_ge
  conv_lhs => rw [fac]
  exact (rank_mul_le_right _ _).trans (rank_le_card_height _)

/-- Repeated extensions reach full rank, starting from any fixed seed. -/
theorem complete (p : Minor M) : ∃ q s, p.Adds q s ∧ q.size = M.rank := by
  suffices ∀ (r : ℕ) (u : Minor M) (l : ℕ), p.Adds u l → M.rank ≤ u.size + r →
      ∃ q s, p.Adds q s ∧ q.size = M.rank from
    this M.rank p 0 .start (by omega)
  intro r
  induction r with
  | zero =>
    intro u l a le
    exact ⟨u,l,a,le_antisymm u.size_le (by omega)⟩
  | succ r ih =>
    intro u l a le
    rcases u.size_le.eq_or_lt with eq | small
    · exact ⟨u,l,a,eq⟩
    obtain ⟨x,y,h⟩ := u.extend small
    have next := a.next x y h
    apply ih _ _ next
    rw [next.size_eq]
    have := a.size_eq
    omega

end Minor

variable {K D : Type} [Field K] [Fintype D]
  {I J : D → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {M : ∀ i, Matrix (I i) (J i) K} {seed p : ∀ i, Minor (M i)} {s : D → ℕ}

omit [∀ i, Fintype (I i)] in
/-- Each independent extension can be chosen at full rank. This proves
existence of a simultaneous maximum, even for empty rectangles. -/
theorem extensions_exist (base : ∀ i, Minor (M i)) :
    ∃ (q : ∀ i, Minor (M i)) (t : D → ℕ), (∀ i, (base i).Adds (q i) (t i)) ∧
      ∀ (u : ∀ i, Minor (M i)) (l : D → ℕ), (∀ i, (base i).Adds (u i) (l i)) →
        ∑ i, l i ≤ ∑ i, t i := by
  choose q t h using fun i => (base i).complete
  refine ⟨q,t,fun i => (h i).1,?_⟩
  intro u l hu
  apply sum_le_sum
  intro i _
  have := (hu i).size_eq
  have := (h i).1.size_eq
  have := (h i).2
  have := (u i).size_le
  omega

/-- The score is a sum. If one rectangle were deficient, change only
its minor, increasing the score and preserving every other choice. -/
theorem optimal_extensions (a : ∀ i, (seed i).Adds (p i) (s i))
    (opt : ∀ (q : ∀ i, Minor (M i)) (t : D → ℕ), (∀ i, (seed i).Adds (q i) (t i)) →
      ∑ i, t i ≤ ∑ i, s i) (i : D) :
    (p i).size = (M i).rank ∧
    M i = (M i).submatrix id (p i).col * ((M i).submatrix (p i).row (p i).col)⁻¹ *
      (M i).submatrix (p i).row id := by
  classical
  have eq : (p i).size = (M i).rank := by
    apply le_antisymm (p i).size_le
    by_contra! small
    obtain ⟨x,y,h⟩ := (p i).extend small
    let q := Function.update p i ((p i).append x y h)
    let t := Function.update s i (s i + 1)
    have ok : ∀ j, (seed j).Adds (q j) (t j) := by
      intro j
      by_cases ji : j = i
      · subst j
        simpa only [q,t,Function.update_self] using (a i).next x y h
      · simpa only [q,t,Function.update_of_ne ji] using a j
    apply (opt q t ok).not_gt
    apply sum_lt_sum
    · intro j _
      by_cases ji : j = i
      · subst j; simp [t]
      · simp [t,ji]
    · exact ⟨i,mem_univ i,by simp [t]⟩
  exact ⟨eq,reconstruct _ _ _ (p i).inv eq.ge⟩

omit [∀ i, Fintype (I i)] in
/-- The budget includes both lists of the first minor. The e_i count
positions in these lists by child, so their sum is twice d. -/
theorem probe_budget (a : ∀ i, (seed i).Adds (p i) (s i)) {d : ℕ}
    (cap : ∀ i, (M i).rank ≤ d) (e : D → ℕ) (counts : ∑ i, e i = 2*d)
    (reuse : ∀ i, d ≤ (seed i).size + e i) :
    2*d + 2 * ∑ i, s i ≤ 6*d := by
  have h : ∑ i, s i ≤ ∑ i, e i := by
    apply sum_le_sum
    intro i _
    have := (a i).size_eq
    have := (p i).size_le
    have := cap i
    have := reuse i
    omega
  omega

end Rankwidth
end
