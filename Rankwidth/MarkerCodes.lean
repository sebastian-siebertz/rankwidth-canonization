module

public import Rankwidth.Successful

/-! Section 5.1. A compressed test consists of a tuple of columns, a
binary matrix and a mask. Its cut function can be evaluated without
knowing which vertices supplied the columns. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D W : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  [Fintype W] [DecidableEq W] {M N : Matrix V V Bit}
  {H J A : Finset V} {a : V → D} {X Y : Finset D}

theorem induced_pull (N : Matrix V V Bit) (e : W → V)
    (cover : ∀ i, i ∈ H ↔ ∃ w, e w = i) (Z : Finset V) :
    inducedOrder N H Z = cutRank (N.submatrix e e) (expand e Z) := by
  have lift (x : ↥H) := (cover x).mp x.property
  choose r hr using lift
  apply le_antisymm
  · let i (x : ↥(H ∩ Z)) := r ⟨x,(mem_inter.mp x.property).1⟩
    let j (y : ↥(H ∩ Zᶜ)) := r ⟨y,(mem_inter.mp y.property).1⟩
    have l (x : ↥(H ∩ Z)) : e (i x) = x := hr _
    have u (y : ↥(H ∩ Zᶜ)) : e (j y) = y := hr _
    let p : ↥(H ∩ Z) → ↥(expand e Z) := fun x => ⟨i x,mem_expand.mpr
      (by rw [l]; exact (mem_inter.mp x.property).2)⟩
    let q : ↥(H ∩ Zᶜ) → ↥((expand e Z)ᶜ) := fun y => ⟨j y,mem_compl.mpr
      (fun m => mem_compl.mp (mem_inter.mp y.property).2 (u y ▸ mem_expand.mp m))⟩
    have b := (rectangle (N.submatrix e e) (expand e Z) (expand e Z)ᶜ).rank_submatrix_le p q
    have eq : rectangle N (H ∩ Z) (H ∩ Zᶜ) =
        (rectangle (N.submatrix e e) (expand e Z) (expand e Z)ᶜ).submatrix p q := by
      ext x y
      change N x y = N (e (i x)) (e (j y))
      rw [l,u]
    unfold inducedOrder
    rw [eq]; exact b
  · have inH (i) := (cover (e i)).mpr ⟨i,rfl⟩
    exact (rectangle N (H ∩ Z) (H ∩ Zᶜ)).rank_submatrix_le
      (fun x : ↥(expand e Z) => ⟨e x,mem_inter.mpr ⟨inH _,mem_expand.mp x.property⟩⟩)
      (fun y : ↥((expand e Z)ᶜ) => ⟨e y,mem_inter.mpr
        ⟨inH _,mem_compl.mpr (fun z => mem_compl.mp y.property (mem_expand.mpr z))⟩⟩)

abbrev Keys (M : Matrix V V Bit) (H : Finset V) :=
  let I := Fin (cutRank M H)
  (I → Patterns M H) × (I → I → Bit) × (I → Bool)

theorem keys_count (M : Matrix V V Bit) (H : Finset V) :
    Nat.card (Keys M H) = 2^(2*(cutRank M H)^2 + cutRank M H) := by
  have bit : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  have bo : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  simp only [Keys,Nat.card_prod,Nat.card_fun,Nat.card_fin,patterns_card,bit,bo,
    ← pow_mul,← pow_add]
  congr 1
  ring

abbrev Aux (M : Matrix V V Bit) (H : Finset V) := ↥H ⊕ Fin (cutRank M H)

def keyMatrix (M : Matrix V V Bit) (H : Finset V) (w : Keys M H) :
    Matrix (Aux M H) (Aux M H) Bit :=
  Matrix.of fun i j => match i,j with
  | .inl x,.inl y => M x y
  | .inl x,.inr j => (w.1 j).val x
  | .inr i,.inl y => (w.1 i).val y
  | .inr i,.inr j => w.2.1 i j

def keyCost (M : Matrix V V Bit) (a : V → D) (X : Finset D)
    (w : Keys M (expand a X)) (S : Finset D) :=
  cutRank (keyMatrix M (expand a X) w)
    (univ.filter fun i => Sum.elim (fun x : ↥(expand a X) => decide (a x ∈ S)) w.2.2 i = true)

theorem cost_compressed (t : Markers M (expand a X) J A N) :
    ∃ w : Keys M (expand a X), ∀ S ⊆ X, costOf N a X J A S = keyCost M a X w S := by
  let H := expand a X
  let I := Fin (cutRank M H)
  let r : I ≃ ↥J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans t.card)).symm
  let e : Aux M H → V := Sum.elim Subtype.val (fun i => (r i).val)
  have covers (x : V) : x ∈ H ∪ J ↔ ∃ i, e i = x := by
    constructor
    · intro m
      rcases mem_union.mp m with l | u
      · exact ⟨.inl ⟨x,l⟩,rfl⟩
      · exact ⟨.inr (r.symm ⟨x,u⟩),by simp [e]⟩
    · rintro ⟨(i|i),rfl⟩
      · exact mem_union_left _ i.property
      · exact mem_union_right _ (r i).property
  let cols (i : I) : Patterns M H := ⟨fun x => M x (r i),
    Pi.single (⟨r i,t.out (r i).property⟩ : ↥(Hᶜ)) 1,
    by rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]; rfl⟩
  let w : Keys M H := (cols,fun i j => N (r i) (r j),fun i => decide ((r i : V) ∈ A))
  have eq : N.submatrix e e = keyMatrix M H w := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact t.keep _ i.property _
    · exact t.keep _ i.property _
    · exact (t.sym _ _).trans (t.keep _ j.property _)
    · rfl
  refine ⟨w,?_⟩
  intro S s
  rw [costOf,induced_pull N e covers,eq,keyCost]
  congr 1
  ext i
  rw [mem_expand,mem_union,mem_filter]
  rcases i with x|i
  · have out : (x : V) ∉ A := fun m => mem_compl.mp (t.out (t.prescribed m)) x.property
    simp [e,mem_expand,out]
  · have out : (r i : V) ∉ expand a S :=
      fun z => mem_compl.mp (t.out (r i).property) (expand_mono a X s z)
    simp only [e,Sum.elim_inr,out,false_or,mem_univ,true_and,w,decide_eq_true_eq]

theorem marker_count (M : Matrix V V Bit) (a : V → D) (X : Finset D) :
    let b := cutRank M (expand a X)
    (markerFamily M a X).card ≤ 2^(2*b^2 + b) := by
  classical
  have key (Y : ↥(markerFamily M a X)) :
      ∃ w : Keys M (expand a X), LeastTest (keyCost M a X w) X Y := by
    obtain ⟨J,A,N,t,r⟩ := member_marker.mp Y.property
    obtain ⟨w,h⟩ := cost_compressed t
    refine ⟨w,r.sub,?_,?_⟩
    · intro Z z; rw [← h _ r.sub,← h _ z]; exact r.opt _ z
    · intro Z z l; rw [← h _ r.sub,← h _ z] at l; exact r.least _ z l
  choose name good using key
  have inj : Function.Injective name := by
    intro Y Z e
    have p := good Y
    have q := good Z
    rw [e] at p
    exact Subtype.ext (Subset.antisymm (p.least _ q.sub (q.opt _ p.sub))
      (q.least _ p.sub (p.opt _ q.sub)))
  have count := Nat.card_le_card_of_injective name inj
  rw [keys_count,Nat.card_eq_fintype_card,Fintype.card_coe] at count
  exact count

end Rankwidth
end
