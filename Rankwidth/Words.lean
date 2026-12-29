module

public import Rankwidth.PortJoin

/-! Ordered bases of actual ports. Representatives are vertices.
Only their exterior rows enter the definition of a word. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Matrix
variable {V W C : Type} {G : Graph V C} {H : Graph W C}
  {X : Finset V} {q : ℕ} {p : Fin q → V}

/-- The coordinates express the entire exterior row. -/
def Expresses (G : Graph V C) (X : Finset V) (p : Fin q → V) (x : V)
    (u : Fin q → Bit) :=
  ∀ y ∉ X, (∑ i, u i * G.edge (p i) y) = G.edge x y

structure PortBasis (G : Graph V C) (X : Finset V) (p : Fin q → V) : Prop where
  inside : ∀ i, p i ∈ X
  basis : ∀ x ∈ X, ∃! u, Expresses G X p x u

theorem has_basis [Fintype V] [DecidableEq V] (G : Graph V C) (X : Finset V) :
    ∃ p : Fin (cutRank G.edge X) → V, PortBasis G X p := by
  let A := rectangle G.edge X Xᶜ
  obtain ⟨m,_,_,full⟩ := (Minor.zero A).complete
  let e := Fintype.equivFinOfCardEq (show Fintype.card m.L = cutRank G.edge X from full)
  let p := fun i => (m.row (e.symm i)).val
  let B := A.submatrix m.row m.col
  let T := A.submatrix id m.col * B⁻¹
  have fac : A = T * A.submatrix m.row id := reconstruct A _ _ m.inv full.ge
  refine ⟨p,fun i => (m.row _).property,?_⟩
  intro x hx
  let z : ↥X := ⟨x,hx⟩
  have convert (u : Fin (cutRank G.edge X) → Bit) (y : ↥(Xᶜ)) :
      (∑ i, u i * G.edge (p i) y) = ∑ i, u (e i) * A (m.row i) y := by
    rw [← e.sum_comp (fun i => u i * G.edge (p i) y)]
    simp only [p,Equiv.symm_apply_apply]
    rfl
  have ok : Expresses G X p x (fun i => T z (e.symm i)) := by
    intro y hy
    let l : ↥(Xᶜ) := ⟨y,mem_compl.mpr hy⟩
    rw [convert _ l]
    simp only [Equiv.symm_apply_apply]
    exact (congrArg (fun N => N z l) fac).symm.trans rfl
  refine ⟨_,ok,?_⟩
  intro u hu
  let : Invertible B := invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr m.inv)
  have read (v) (good : Expresses G X p x v) :
      vecMul (v ∘ e) B = fun i => G.edge x (m.col i) := by
    funext j
    exact (convert v (m.col j)).symm.trans (good _ (mem_compl.mp (m.col j).property))
  have same := vecMul_injective_of_invertible B ((read _ hu).trans (read _ ok).symm)
  funext i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun same (e.symm i)

open Classical in
def PortBasis.word (b : PortBasis G X p) (x : V) : Fin q → Bit :=
  if m : x ∈ X then (b.basis x m).choose else 0

theorem PortBasis.spec (b : PortBasis G X p) {x : V} (m : x ∈ X) :
    Expresses G X p x (b.word x) := by
  rw [word,dite_eq_left m]
  exact (b.basis x m).choose_spec.1

theorem PortBasis.names (b : PortBasis G X p) : PortNames G X b.word := by
  intro x hx y hy
  constructor
  · intro eq z hz
    rw [← b.spec hx z hz,← b.spec hy z hz,eq]
  · intro eq
    exact (b.basis y hy).unique (fun z hz => (b.spec hx z hz).trans (eq z hz)) (b.spec hy)

theorem expresses_iso {e : V ≃ W} (iso : Iso G H e) (x : V) (u : Fin q → Bit) :
    Expresses H (X.map e.toEmbedding) (e ∘ p) (e x) u ↔ Expresses G X p x u := by
  constructor
  · intro t y hy
    simpa [iso.edge] using t (e y) (by simpa using hy)
  · intro t z hz
    obtain ⟨y,rfl⟩ := e.surjective z
    simpa [iso.edge] using t y (by simpa using hz)

theorem PortBasis.transport {e : V ≃ W} (iso : Iso G H e) (b : PortBasis G X p) :
    PortBasis H (X.map e.toEmbedding) (e ∘ p) := by
  refine ⟨fun i => mem_map.mpr ⟨p i,b.inside i,rfl⟩,?_⟩
  intro z hz
  obtain ⟨x,m,rfl⟩ := mem_map.mp hz
  change ∃! u, Expresses H _ _ (e x) u
  simpa only [expresses_iso iso] using b.basis x m

theorem PortBasis.word_map {e : V ≃ W} (iso : Iso G H e) (b : PortBasis G X p)
    (x : V) (m : x ∈ X) : (b.transport iso).word (e x) = b.word x := by
  exact (b.basis x m).unique ((expresses_iso iso x _).mp
    ((b.transport iso).spec (mem_map.mpr ⟨x,m,rfl⟩))) (b.spec m)

end Rankwidth
