module

public import Rankwidth.RealCode

/-! Full rank forces the independently chosen exterior vertices to be distinct. Put the guessed symmetric matrix on those vertices, keeping all other entries unchanged. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace MarkerOrder
variable {q : ℕ} {i : Index G (expand a X) q} {w : Code q}
  {J A : Finset V} {N : Matrix V V Bit}

omit [Fintype D] in
theorem realize_code (rank : cutRank G.edge (expand a X) = q) (ok : Real i w) :
    ∃ J A N, Markers G.edge (expand a X) J A N ∧
      ∀ S ⊆ X, costOf N a X J A S = cost i w S := by
  classical
  choose v out cols using ok.2.2
  let J := univ.image v
  let u : Fin q → ↥J := fun s => ⟨v s,mem_image_of_mem _ (mem_univ _)⟩
  have eq : cross i w = (rectangle G.edge J (expand a X)).submatrix u id := by
    ext s x
    exact (cols s x).trans (G.sym ..)
  have size : J.card = q := by
    have le : q ≤ J.card := by
      rw [← ok.2.1,eq]
      exact (Matrix.rank_submatrix_le ..).trans
        ((Matrix.rank_le_card_height _).trans (Fintype.card_coe _).le)
    exact le_antisymm (card_image_le.trans (by simp)) le
  have inj : Function.Injective v := by
    have inj := (card_image_iff (s := univ) (f := v)).mp (by simpa using size)
    exact fun _ _ h => inj (mem_univ _) (mem_univ _) h
  let r : Fin q ≃ ↥J := Equiv.ofBijective u (by
    constructor
    · exact fun _ _ e => inj (congrArg Subtype.val e)
    intro x
    obtain ⟨s,_,e⟩ := mem_image.mp x.property
    exact ⟨s,Subtype.ext e⟩)
  let A := univ.filter fun y => ∃ s, (r s : V) = y ∧ w.2.2 s = true
  let N := Matrix.of fun x y => if h : x ∈ J ∧ y ∈ J then
    w.2.1 (r.symm ⟨x,h.1⟩) (r.symm ⟨y,h.2⟩) else G.edge x y
  have h : Represents i w J A N r := by
    refine ⟨cols,?_,?_⟩
    · intro s t
      simp [N,(r s).property,(r t).property]
    intro s
    unfold A
    rw [mem_filter]
    constructor
    · intro p
      exact ⟨mem_univ _,s,rfl,p⟩
    rintro ⟨_,t,e,p⟩
    rwa [← r.injective (Subtype.ext e)]
  have away : J ⊆ (expand a X)ᶜ := by
    intro x m
    obtain ⟨s,_,rfl⟩ := mem_image.mp m
    exact out s
  have data : Markers G.edge (expand a X) J A N := by
    refine ⟨away,size.trans rank.symm,h.rank.symm.trans (ok.2.1.trans rank.symm),?_,?_,?_⟩
    · intro x m
      obtain ⟨s,e,_⟩ := (mem_filter.mp m).2
      exact e ▸ (r s).property
    · intro x y
      simp only [N,Matrix.of_apply]
      split
      next m => rw [dite_eq_left (And.symm m)]; exact ok.1 _ _
      next m => rw [dite_eq_right (mt And.symm m)]; exact G.sym ..
    intro x m y
    have n : x ∉ J := fun p => mem_compl.mp (away p) m
    simp [N,n]
  exact ⟨J,A,N,data,h.equal data⟩

end MarkerOrder

end Rankwidth
end
