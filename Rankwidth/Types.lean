module

public import Rankwidth.Extensions
public import Rankwidth.Markers

/-! Temporary types for the probe search. Here V is the vertex set of
the piece, and c gives the child of each vertex. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Matrix
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {b : ℕ}

def BoundedUnions (M : Matrix V V Bit) (c : V → D) (b : ℕ) :=
  ∀ S : Finset D, cutRank M (expand c S) ≤ b

namespace Minor

def separated (p : Minor M) (c : V → D) := ∀ i j, c (p.row i) ≠ c (p.col j)

def touched (p : Minor M) (c : V → D) :=
  univ.image (c ∘ p.row) ∪ univ.image (c ∘ p.col)

omit [Fintype V] [DecidableEq V] in
theorem touched_size (p : Minor M) (c : V → D) : (p.touched c).card ≤ 2*p.size := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp [size,two_mul]

theorem separated_bound {c : V → D} (h : BoundedUnions M c b)
    {p : Minor M} (sep : p.separated c) : p.size ≤ b := by
  let S := univ.image (c ∘ p.row)
  have rows (i) : p.row i ∈ expand c S := mem_expand.mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have cols (j) : p.col j ∈ (expand c S)ᶜ := by
    rw [mem_compl,mem_expand]
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact sep i j e
  have t := (rectangle M (expand c S) (expand c S)ᶜ).rank_submatrix_le
    (fun i => ⟨p.row i,rows i⟩) (fun j => ⟨p.col j,cols j⟩)
  change (M.submatrix p.row p.col).rank ≤ cutRank M (expand c S) at t
  rw [rank_of_det_ne_zero p.inv] at t
  exact t.trans (h S)

/-- We need only local maximality. It even suffices to try pairs
whose two children have not occurred in the lists so far. -/
theorem greedy {c : V → D} (h : BoundedUnions M c b) :
    ∃ p : Minor M, p.separated c ∧
      ∀ x y, c x ∉ p.touched c → c y ∉ p.touched c → c x ≠ c y → (p.border x y).det = 0 := by
  let z : Minor M := { L := Empty, row := Empty.elim, col := Empty.elim, inv := by rw [det_isEmpty]; exact one_ne_zero }
  suffices ∀ (r : ℕ) (u : Minor M), u.separated c → b ≤ u.size + r →
      ∃ p : Minor M, p.separated c ∧
        ∀ x y, c x ∉ p.touched c → c y ∉ p.touched c → c x ≠ c y → (p.border x y).det = 0 from
    this b z (by intro i; exact Empty.elim i) (by omega)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u sep bound
    by_cases stop : ∀ x y, c x ∉ u.touched c → c y ∉ u.touched c → c x ≠ c y →
        (u.border x y).det = 0
    · exact ⟨u,sep,stop⟩
    push Not at stop
    obtain ⟨x,y,hx,hy,ne,det⟩ := stop
    have next : (u.append x y det).separated c := by
      rintro (i|i) (j|j)
      · exact sep i j
      · intro e; exact hy (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
      · intro e; exact hx (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e.symm⟩))
      · exact ne
    have eq := (Adds.next (Adds.start (p := u)) x y det).size_eq
    have := separated_bound h next
    exact ih (r-1) (by omega) _ next (by omega)

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- On untouched children both factors of the decoding formula are
fixed by the two rows towards the touched children. -/
theorem same_entry (p : Minor M) {x y u v : V}
    (h : ∀ i, M x (p.col i) = M u (p.col i))
    (k : ∀ i, M (p.row i) y = M (p.row i) v)
    (a : (p.border x y).det = 0) (b' : (p.border u v).det = 0) : M x y = M u v := by
  have read (s t : V) (sing : (p.border s t).det = 0) :
      M s t = (M.submatrix (fun _ : Unit => s) p.col *
        (M.submatrix p.row p.col)⁻¹ * M.submatrix p.row (fun _ : Unit => t)) () () := by
    let r := fun _ : Unit => s
    let l := fun _ : Unit => t
    have e : fromBlocks (M.submatrix p.row p.col) (M.submatrix p.row l)
        (M.submatrix r p.col) (M.submatrix r l) = p.border s t := by
      ext i j; cases i <;> cases j <;> rfl
    rw [← e] at sing
    exact congrArg (fun N : Matrix Unit Unit Bit => N () ()) (decode _ _ _ _ p.inv sing)
  have r : M.submatrix (fun _ : Unit => x) p.col = M.submatrix (fun _ : Unit => u) p.col :=
    Matrix.ext fun _ i => h i
  have l : M.submatrix p.row (fun _ : Unit => y) = M.submatrix p.row (fun _ : Unit => v) :=
    Matrix.ext fun i _ => k i
  rw [read x y a,read u v b',r,l]

end Minor

/-- Group vertices according to a function of their child. Each group
has at most 2^b different rows to its outside. -/
theorem group_codes {c : V → D} (h : BoundedUnions M c b) [Fintype D]
    {U : Type} [DecidableEq U] (g : D → U) :
    ∃ code : V → Fin (2^b), ∀ x y, g (c x) = g (c y) → code x = code y →
      ∀ z, g (c x) ≠ g (c z) → M x z = M y z := by
  classical
  let X (i : U) := expand c (univ.filter fun d => g d = i)
  have mem (x : V) (i : U) : x ∈ X i ↔ g (c x) = i := by simp [X,mem_expand]
  have bounded (i : U) : Nonempty (Ports M (X i) ↪ Fin (2^b)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact (port_count M (X i)).trans (Nat.pow_le_pow_right (by decide) (h _))
  let enc := fun i => (bounded i).some
  let name (i : U) (x : V) (p : g (c x) = i) : Ports M (X i) :=
    ⟨_,⟨⟨x,(mem x i).mpr p⟩,rfl⟩⟩
  let code := fun x => enc (g (c x)) (name _ x rfl)
  have read (x : V) (i : U) (p : g (c x) = i) : code x = enc i (name i x p) := by
    subst i; rfl
  refine ⟨code,?_⟩
  intro x y e eq z diff
  rw [read x _ e,read y _ rfl] at eq
  have t := congrArg Subtype.val ((enc _).injective eq)
  have out : z ∈ (X (g (c y)))ᶜ := mem_compl.mpr fun m =>
    diff (e.trans ((mem z _).mp m).symm)
  exact congrFun t ⟨z,out⟩

/-- The temporary types are local names. Their only purpose is to give
the same edge bit for any two realizations in distinct children. -/
theorem temporary_types {c : V → D} [Fintype D] (sym : ∀ i j, M i j = M j i)
    (h : BoundedUnions M c b) :
    ∃ typ : V → Fin ((2*b+1)*2^b), ∀ x y u v,
      c x ≠ c y → c u ≠ c v → typ x = typ u → typ y = typ v → M x y = M u v := by
  classical
  obtain ⟨p,sep,stop⟩ := Minor.greedy h
  let T := p.touched c
  let g (i : D) : Option ↥T := if m : i ∈ T then some ⟨i,m⟩ else none
  have touched {i j : D} (m : i ∈ T) (e : g i = g j) : i = j := by
    by_cases n : j ∈ T
    · simpa [g,m,n] using e
    · simp [g,m,n] at e
  have outside {i j : D} (m : i ∉ T) (e : g i = g j) : j ∉ T := by
    intro n; exact m ((touched n e.symm) ▸ n)
  obtain ⟨code,read⟩ := group_codes h g
  have card : Fintype.card (Option ↥T × Fin (2^b)) ≤ Fintype.card (Fin ((2*b+1)*2^b)) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    have := p.touched_size c
    have := Minor.separated_bound h sep
    apply Nat.mul_le_mul_right
    dsimp [T]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  refine ⟨fun x => e (g (c x),code x),?_⟩
  intro x y u v xy uv xu yv
  obtain ⟨a,r⟩ := Prod.mk.inj (e.injective xu)
  obtain ⟨b',s⟩ := Prod.mk.inj (e.injective yv)
  by_cases diff : g (c x) = g (c y)
  · have hx : c x ∉ T := fun m => xy (touched m diff)
    have hy := outside hx diff
    apply p.same_entry _ _ (stop x y hx hy xy) (stop u v (outside hx a) (outside hy b') uv)
    · intro i
      exact read x u a r _ fun eq => (outside hx eq)
        (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    · intro i
      rw [sym _ y,sym _ v]
      exact read y v b' s _ fun eq => (outside hy eq)
        (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · rw [read x u a r y diff,sym u y,read y v b' s u (by rw [← a]; exact Ne.symm diff),sym v u]

end Rankwidth
end
