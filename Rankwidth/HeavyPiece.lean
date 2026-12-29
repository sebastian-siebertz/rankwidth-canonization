module

public import Rankwidth.SplitCount

/-! Choose a heavy piece first. It suffices to discard components
split by this one piece, since all its marked columns lie outside. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D I : Type} [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [DecidableEq I] {M P : Matrix V V Bit}
  {a : V → D} {c : D → I} {w : D → ℕ} {X : Finset D} {k r : ℕ}

theorem loss (small : ∀ t, r^3 * total (X ∩ expand c {t}) w ≤ total X w)
    (large : 48 ≤ r) (Z : Finset I) (few : Z.card ≤ 6*r) :
    8*r * total (X ∩ expand c Z) w ≤ total X w := by
  have cov (x) (hx : x ∈ expand c Z) : ∃ t ∈ Z, x ∈ expand c {t} :=
    ⟨c x,mem_expand.mp hx,mem_expand.mpr (mem_singleton_self _)⟩
  have bd := cover_mass Z (fun t => expand c {t}) cov (fun t _ => small t)
  have cap : 6*r * (8*r) ≤ r^3 := by
    calc
      _ = 48*r^2 := by ring
      _ ≤ r*r^2 := Nat.mul_le_mul_right _ large
      _ = r^3 := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*r by omega)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ cap).trans (bd.trans (Nat.mul_le_mul_right _ few))

omit [Fintype D] [DecidableEq V] in
theorem heavy_piece (mass : 0 < total X w) (surj : Function.Surjective a)
    (T : Finset (Finset V)) (few : T.card ≤ 4*r)
    (cover : ∀ i ∈ (univ : Finset V), ∃ W ∈ T, i ∈ W) :
    ∃ W ∈ T, total X w ≤ 4*r * total (X ∩ W.image a) w := by
  have ne : X.Nonempty := by by_contra! e; simp [e,total] at mass
  have covers (x : D) : ∃ W ∈ T, x ∈ W.image a := by
    obtain ⟨i,rfl⟩ := surj x
    obtain ⟨W,m,h⟩ := cover i (mem_univ i)
    exact ⟨W,m,mem_image_of_mem _ h⟩
  obtain ⟨x,_⟩ := ne
  obtain ⟨Y,y,_⟩ := covers x
  obtain ⟨W,m,maxi⟩ := exists_max_image T (fun Y => total (X ∩ Y.image a) w) ⟨Y,y⟩
  have bd := cover_mass (w := w) (X := X) (C := X) (E := 1) (B := total (X ∩ W.image a) w) T (image a)
    (fun z _ => covers z) (fun U u => by rw [one_mul]; exact maxi U u)
  rw [one_mul,inter_self] at bd
  exact ⟨W,m,bd.trans (Nat.mul_le_mul_right _ few)⟩

theorem surviving (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (cls : Classes a (M+P) c) (small : ∀ t, r^3 * total (X ∩ expand c {t}) w ≤ total X w)
    (mass : 0 < total X w) (large : 48 ≤ r) (kr : k ≤ r) (pr : P.rank ≤ r)
    (J : Finset V) (marks : J.card ≤ r) :
    ∃ Y : Finset I, total X w ≤ 10*r * total (X ∩ expand c Y) w ∧
      ∃ W : Finset V, Disjoint W J ∧ cutRank M W ≤ 2*k ∧ expand a (expand c Y) ⊆ W := by
  have h := cutRank_connectivity M sym
  obtain ⟨T,bd,good,cov⟩ := tree.pieces h J
  obtain ⟨W,m,big⟩ := heavy_piece mass surj T (r := r) (by omega) cov
  have piece : Disjoint W J ∧ cutRank M W ≤ 2*k := by
    rcases good W m with p | one
    · exact p
    have le := loss small large (W.image (c ∘ a)) (card_image_le.trans (by omega : W.card ≤ 6*r))
    have incl : X ∩ W.image a ⊆ X ∩ expand c (W.image (c ∘ a)) := by
      intro x hx
      obtain ⟨u,v⟩ := mem_inter.mp hx
      obtain ⟨i,q,rfl⟩ := mem_image.mp v
      exact mem_inter.mpr ⟨u,mem_expand.mpr (mem_image_of_mem _ q)⟩
    have lower := big.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset incl))
    unfold total at *
    rw [mul_assoc] at lower le
    omega
  let Z := splitBy (c ∘ a) W
  let Y := W.image (c ∘ a) \ Z
  have few : Z.card ≤ 6*r := by
    apply (split_classes cls W h F passive live).trans
    have := cut_sum M P W
    have := piece.2
    omega
  have lost := loss small large Z few
  refine ⟨Y,?_,W,piece.1,piece.2,?_⟩
  · have incl : X ∩ W.image a ⊆ (X ∩ expand c Y) ∪ (X ∩ expand c Z) := by
      intro x hx
      obtain ⟨u,v⟩ := mem_inter.mp hx
      obtain ⟨i,q,rfl⟩ := mem_image.mp v
      by_cases e : c (a i) ∈ Z
      · exact mem_union_right _ (mem_inter.mpr ⟨u,mem_expand.mpr e⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨u,mem_expand.mpr
          (mem_sdiff.mpr ⟨mem_image_of_mem _ q,e⟩)⟩)
    have est : total (X ∩ W.image a) w ≤ total (X ∩ expand c Y) w + total (X ∩ expand c Z) w := by
      apply (sum_le_sum_of_subset incl).trans
      exact (Nat.le_add_right _ _).trans (sum_union_inter (f := w)).le
    have step := big.trans (Nat.mul_le_mul_left _ est)
    rw [mul_assoc,mul_add] at step
    rw [mul_assoc] at lost ⊢
    omega
  · intro i hi
    obtain ⟨hit,miss⟩ := mem_sdiff.mp (mem_expand.mp (mem_expand.mp hi))
    by_contra n
    exact miss (mem_inter.mpr ⟨hit,mem_image_of_mem _ (mem_compl.mpr n)⟩)

end Rankwidth.Metric
end
