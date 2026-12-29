module

public import Rankwidth.LeastSearch

/-! An admissible code has symmetric internal bits and full marker rank. Each of its columns must occur among the actual exterior vertices. These tests are separate for each column. -/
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

def cross (i : Index G (expand a X) q) (w : Code q) : Matrix (Fin q) ↥(expand a X) Bit :=
  Matrix.of fun r x => bit i w x r

def Real (i : Index G (expand a X) q) (w : Code q) :=
  (∀ r s, w.2.1 r s = w.2.1 s r) ∧ (cross i w).rank = q ∧
    ∀ r, ∃ v ∈ (expand a X)ᶜ, ∀ x : ↥(expand a X), bit i w x r = G.edge x v

structure Represents (i : Index G (expand a X) q) (w : Code q)
    (J A : Finset V) (N : Matrix V V Bit) (r : Fin q ≃ ↥J) : Prop where
  cols : ∀ s (x : ↥(expand a X)), bit i w x s = G.edge x (r s)
  inner : ∀ s t, w.2.1 s t = N (r s) (r t)
  mask : ∀ s, w.2.2 s = true ↔ (r s : V) ∈ A

variable {r : Fin q ≃ ↥J}

omit [Fintype D] in
theorem Represents.rank (h : Represents i w J A N r) :
    (cross i w).rank = (rectangle G.edge J (expand a X)).rank := by
  apply le_antisymm
  · have eq : cross i w = (rectangle G.edge J (expand a X)).submatrix r id := by
      ext s x
      exact (h.cols s x).trans (G.sym ..)
    rw [eq]
    exact Matrix.rank_submatrix_le ..
  have eq : rectangle G.edge J (expand a X) = (cross i w).submatrix r.symm id := by
    ext s x
    change G.edge s x = bit i w x (r.symm s)
    rw [h.cols,r.apply_symm_apply,G.sym]
  rw [eq]
  exact Matrix.rank_submatrix_le ..

omit [Fintype D] in
theorem Represents.equal (h : Represents i w J A N r)
    (t : Markers G.edge (expand a X) J A N) (S : Finset D) (s : S ⊆ X) :
    costOf N a X J A S = cost i w S := by
  let e : Domain a X q → V := Sum.elim Subtype.val (fun i => (r i).val)
  have covers (x : V) : x ∈ expand a X ∪ J ↔ ∃ z, e z = x := by
    constructor
    · intro m
      rcases mem_union.mp m with l | u
      · exact ⟨.inl ⟨x,l⟩,rfl⟩
      · exact ⟨.inr (r.symm ⟨x,u⟩),by simp [e]⟩
    · rintro ⟨(i|i),rfl⟩
      · exact mem_union_left _ i.property
      · exact mem_union_right _ (r i).property
  have eq : N.submatrix e e = matrix i w := by
    ext v z
    rcases v with x|s <;> rcases z with y|b
    · exact t.keep _ x.property _
    · exact (t.keep _ x.property _).trans (h.cols b x).symm
    · exact (t.sym _ _).trans ((t.keep _ y.property _).trans (h.cols s y).symm)
    · exact (h.inner s b).symm
  rw [costOf,induced_pull N e covers,eq,cost]
  congr 1
  ext z
  rw [mem_expand,mem_union,region,mem_filter]
  rcases z with x|u
  · have out : (x : V) ∉ A := fun m => mem_compl.mp (t.out (t.prescribed m)) x.property
    simp [e,mem_expand,out]
  have out : (r u : V) ∉ expand a S :=
    fun z => mem_compl.mp (t.out (r u).property) (expand_mono a X s z)
  simp only [e,Sum.elim_inr,out,false_or,mem_univ,true_and,h.mask]

omit [Fintype D] in
theorem real_code (rank : cutRank G.edge (expand a X) = q)
    (i : Index G (expand a X) q) (t : Markers G.edge (expand a X) J A N) :
    ∃ w, Real i w ∧ ∀ S ⊆ X, costOf N a X J A S = cost i w S := by
  let r : Fin q ≃ ↥J :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans (t.card.trans rank))).symm
  let w : Code q := (fun s u => G.edge (i.rep u) (r s),fun s u => N (r s) (r u),
    fun s => decide ((r s : V) ∈ A))
  have h : Represents i w J A N r := by
    refine ⟨?_,fun _ _ => rfl,fun _ => by simp [w]⟩
    intro s x
    exact i.basisOf.spec x.property _ (mem_compl.mp (t.out (r s).property))
  exact ⟨w,⟨fun _ _ => t.sym ..,h.rank.trans (t.basis.trans rank),
    fun s => ⟨_,t.out (r s).property,h.cols s⟩⟩,h.equal t⟩

end MarkerOrder

end Rankwidth
end
