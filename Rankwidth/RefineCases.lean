module

public import Rankwidth.Subdivision

/-! The other two ways to obtain the children of a suitable set.
At a high-order node, use all marker tests at once. In the covering
case, the cells are the missing pieces and the common intersection. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D : Type} [DecidableEq D] [Fintype D]
  {f : Finset D → ℕ} {k p : ℕ} {T : Terminal f k p}
  {X : Finset D} {F : Finset (Finset D)} {m : Families D}

omit [Fintype D] in
theorem mem_cell {x y : D} : y ∈ cell X F x ↔ y ∈ X ∧ ∀ A ∈ F, (y ∈ A ↔ x ∈ A) := by
  simp [cell]

theorem repair_cells (ok : T.Suitable X) (repairs : Repairs f (3*k) X m)
    (big : 3*k < f X) (low : f X ≤ 35*k) : ValidCells T X (cell X (m X)) (35*k) := by
  obtain ⟨safe,A,h,l,r⟩ := repairs X (Subset.refl _) big
  constructor
  intro x hx
  have drop := cell_drop x safe (q := f X - 1) ⟨A,h,by omega,by omega⟩
  have sub := cell_sub X (m X) x
  refine ⟨mem_cell.mpr ⟨hx,fun _ _ => Iff.rfl⟩,⟨sub,?_⟩,T.hereditary ok sub,
    by omega,fun _ e => cell_same e⟩
  intro rev
  have eq := Subset.antisymm sub rev
  rw [eq] at drop
  omega

theorem cover_cells (h : Connectivity f) (ok : T.Suitable X) (cov : CoverSplit f X F)
    (low : f X ≤ 3*k) : ValidCells T X (cell X F) (35*k) := by
  constructor
  intro x hx
  have sub := cell_sub X F x
  refine ⟨mem_cell.mpr ⟨hx,fun _ _ => Iff.rfl⟩,⟨sub,?_⟩,T.hereditary ok sub,?_,
    fun _ e => cell_same e⟩
  · intro rev
    obtain ⟨A,m⟩ := cov.many
    obtain ⟨⟨y,u⟩,st⟩ := cov.proper A m
    have inA := ((mem_cell.mp (rev (st.1 u))).2 A m).mp u
    exact st.2 fun z hz => ((mem_cell.mp (rev hz)).2 A m).mpr inA
  · by_cases all : ∀ A ∈ F, x ∈ A
    · have eq : cell X F x = X \ F.biUnion (fun A => X \ A) := by
        ext y
        simp only [cell,mem_filter,mem_sdiff,mem_biUnion]
        constructor
        · rintro ⟨u,v⟩
          exact ⟨u,fun ⟨A,m,_,n⟩ => n ((v A m).mpr (all A m))⟩
        · rintro ⟨u,v⟩
          exact ⟨u,fun A m => iff_of_true (by by_contra n; exact v ⟨A,m,u,n⟩) (all A m)⟩
      rw [eq]
      exact (cov.unions F (Subset.refl _)).trans (by omega)
    · push Not at all
      obtain ⟨A,m,no⟩ := all
      have eq : cell X F x = X \ A := by
        ext y
        simp only [cell,mem_filter,mem_sdiff]
        constructor
        · exact fun ⟨u,v⟩ => ⟨u,mt (v A m).mp no⟩
        · rintro ⟨u,v⟩
          refine ⟨u,?_⟩
          intro B n
          by_cases e : A = B
          · subst B; exact iff_of_false v no
          have both := cov.covers A m B n e
          rw [← both] at u hx
          exact iff_of_true ((mem_union.mp u).resolve_left v) ((mem_union.mp hx).resolve_left no)
      have bound := cov.unions {A} (singleton_subset_iff.mpr m)
      have eqA : X \ (X \ A) = A := by
        ext y
        have inc : y ∈ A → y ∈ X := fun z => (cov.proper A m).2.1 z
        simp only [mem_sdiff]
        tauto
      simp only [singleton_biUnion,eqA] at bound
      rw [eq]
      have := h.posi X A
      omega

end Rankwidth
end
