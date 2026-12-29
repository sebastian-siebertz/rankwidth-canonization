module

public import Rankwidth.ManyTable
public import Rankwidth.TerminalTree

/-! The two uses of a many-child join. The metric split controls
cuts on all atoms. In the covering case we choose the side containing
the remainder and write it as an intersection of large sets. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D I : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [DecidableEq I] {M : Matrix V V Bit} {a : V → D} {X : Finset D}
  {F : Finset (Finset D)} {c : D → I} {k j b : ℕ}

omit [Fintype D] in
theorem atom_input (Y : Finset D) :
    cutRank (rectangle M (expand a X) (expand a X))
        (expand (fun x : ↥(expand a X) => a x) Y) ≤ cutRank M (expand a Y) := by
  have eq : expand (fun x : ↥(expand a X) => a x) Y =
      expand (fun x : ↥(expand a X) => x.val) (expand a Y) := by ext; simp [mem_expand]
  rw [eq,← induced_eq]
  exact induced_le ..

theorem Metric.Split.input {T : Terminal (cutRank M ∘ expand a) k j}
    (h : Metric.Split T X c b) :
    BoundedUnions (rectangle M (expand a X) (expand a X)) (fun x : ↥(expand a X) => c (a x)) b := by
  intro L
  have eq : expand (fun x : ↥(expand a X) => c (a x)) L =
      expand (fun x : ↥(expand a X) => a x) (expand c L) := by ext; simp [mem_expand]
  rw [eq]
  exact (atom_input _).trans (h.unions L)

variable {f : Finset D → ℕ}

omit [Fintype D] in
theorem CoverSplit.avoid (h : CoverSplit f X F) {A : Finset D} (m : A ∈ F)
    {x y : D} (hx : x ∈ X) (hy : y ∈ X) (u : x ∉ A) (v : y ∉ A) :
    cell X F x = cell X F y := by
  apply cell_same
  refine mem_filter.mpr ⟨hx,?_⟩
  intro B n
  by_cases e : A = B
  · subst B
    simp [u,v]
  have z := h.covers _ m _ n e
  rw [← z] at hx hy
  exact iff_of_true ((mem_union.mp hx).resolve_left u) ((mem_union.mp hy).resolve_left v)

omit [Fintype D] in
theorem CoverSplit.side (h : CoverSplit f X F) (L : Finset (Finset D)) :
    ∃ Y, f Y ≤ f X ∧ ((∀ x ∈ X, x ∈ Y ↔ cell X F x ∈ L) ∨
      (∀ x ∈ X, x ∈ Y ↔ cell X F x ∉ L)) := by
  classical
  let R := X.filter fun x => ∀ A ∈ F, x ∈ A
  let K := F.filter fun A => ∃ x ∈ X, x ∉ A ∧ ¬(cell X F x ∈ L ↔ R ∈ L)
  let Y := X \ K.biUnion (fun A => X \ A)
  have eq (x) (hx : x ∈ X) : x ∈ Y ↔ (cell X F x ∈ L ↔ R ∈ L) := by
    constructor
    · intro m
      by_contra n
      have inside (A) (a : A ∈ F) : x ∈ A := by
        by_contra u
        exact (mem_sdiff.mp m).2 (mem_biUnion.mpr
          ⟨A,mem_filter.mpr ⟨a,x,hx,u,n⟩,mem_sdiff.mpr ⟨hx,u⟩⟩)
      have same : cell X F x = R := by
        ext y
        simp only [cell,R,mem_filter]
        exact and_congr_right (fun _ => forall_congr' fun A =>
          forall_congr' fun a => by simp [inside A a])
      exact n (by rw [same])
    · intro same
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro m
      obtain ⟨A,u,v⟩ := mem_biUnion.mp m
      obtain ⟨a,y,hy,ny,ne⟩ := mem_filter.mp u
      rw [h.avoid a hx hy (mem_sdiff.mp v).2 ny] at same
      exact ne same
  refine ⟨Y,h.unions K (filter_subset _ _),?_⟩
  by_cases hit : R ∈ L
  · exact Or.inl (fun x hx => by simpa only [hit,iff_true] using eq x hx)
  · exact Or.inr (fun x hx => by simpa only [hit,iff_false] using eq x hx)

omit [Fintype D] in
theorem CoverSplit.input (sym : ∀ i j, M i j = M j i)
    (h : CoverSplit (cutRank M ∘ expand a) X F) (low : cutRank M (expand a X) ≤ b) :
    BoundedUnions (rectangle M (expand a X) (expand a X))
      (fun x : ↥(expand a X) => cell X F (a x)) b := by
  intro L
  obtain ⟨Y,le,side⟩ := h.side L
  let H := expand a X
  let U := expand (fun x : ↥H => cell X F (a x)) L
  let S := expand (fun x : ↥H => a x) Y
  have cap : cutRank (rectangle M H H) S ≤ b := (atom_input Y).trans (le.trans low)
  change cutRank (rectangle M H H) U ≤ b
  rcases side with eq | eq
  · have same : S = U := by
      ext x
      simpa only [S,U,mem_expand] using eq _ (mem_expand.mp x.property)
    rwa [← same]
  · have same : S = Uᶜ := by
      ext x
      rw [mem_compl]
      simpa only [S,U,mem_expand] using eq _ (mem_expand.mp x.property)
    rwa [same,cutRank_symm (rectangle M H H) U (fun i j => sym i j)] at cap

end Rankwidth
end
