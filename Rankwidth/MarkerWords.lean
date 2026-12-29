module

public import Rankwidth.Series

/-! A common space of descriptions for a fixed exterior rank.
An exterior row is named by its values on the chosen ports. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}
namespace MarkerOrder
variable {X Y : Finset D} {q : ℕ}
  {i : Index G (expand a X) q} {j : Index H (expand b (X.map p.toEmbedding)) q}

abbrev Code (q : ℕ) := (Fin q → Fin q → Bit) × (Fin q → Fin q → Bit) × (Fin q → Bool)

theorem code_size (q : ℕ) : Fintype.card (Code q) = 2^(2*q^2+q) := by
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card,
    Fintype.card_bool,← pow_mul,← pow_add]
  exact congrArg (fun z : ℕ => 2^z) (by ring)

def bit (i : Index G (expand a X) q) (w : Code q) (x : ↥(expand a X)) (r : Fin q) :=
  ∑ t, i.basisOf.word x t * w.1 r t

abbrev Domain (a : V → D) (X : Finset D) (q : ℕ) := ↥(expand a X) ⊕ Fin q

def matrix (i : Index G (expand a X) q) (w : Code q) :
    Matrix (Domain a X q) (Domain a X q) Bit :=
  Matrix.of fun s t => match s,t with
    | .inl x,.inl y => G.edge x y
    | .inl x,.inr r => bit i w x r
    | .inr r,.inl x => bit i w x r
    | .inr r,.inr t => w.2.1 r t

def region (a : V → D) (X : Finset D) (w : Code q) (S : Finset D) :=
  univ.filter fun y : Domain a X q =>
    Sum.elim (fun x : ↥(expand a X) => decide (a x ∈ S)) w.2.2 y = true

def cost (i : Index G (expand a X) q) (w : Code q) (S : Finset D) :=
  cutRank (matrix i w) (region a X w S)

def Gives (i : Index G (expand a X) q) (w : Code q) (Y : Finset D) :=
  Y ∈ markerFamily G.edge a X ∧ LeastTest (cost i w) X Y

theorem unique {w : Code q} {T : Finset D} (h : Gives i w Y) (u : Gives i w T) : Y = T :=
  Subset.antisymm (h.2.least _ u.2.sub (u.2.opt _ h.2.sub)) (u.2.least _ h.2.sub (h.2.opt _ u.2.sub))

theorem covered (rank : cutRank G.edge (expand a X) = q)
    (i : Index G (expand a X) q) (m : Y ∈ markerFamily G.edge a X) :
    ∃ w, Gives i w Y := by
  subst q
  obtain ⟨J,A,N,t,r⟩ := member_marker.mp m
  obtain ⟨u,h⟩ := cost_compressed t
  let w : Code (cutRank G.edge (expand a X)) :=
    ⟨fun z => i.basisOf.values (u.1 z),u.2⟩
  have eq : matrix i w = keyMatrix G.edge (expand a X) u := by
    ext x y
    rcases x with x|s <;> rcases y with y|t
    · rfl
    · exact i.basisOf.evaluate (u.1 t) x
    · exact i.basisOf.evaluate (u.1 s) y
    · rfl
  have same (S) (sub : S ⊆ X) : cost i w S = costOf N a X J A S := by
    rw [h S sub,cost,eq]
    rfl
  refine ⟨w,m,r.sub,?_,?_⟩
  · intro Z z
    rw [same _ r.sub,same _ z]
    exact r.opt _ z
  · intro Z z l
    rw [same _ r.sub,same _ z] at l
    exact r.least _ z l

theorem cost_map (iso : Iso G H e) (atoms : ∀ x, b (e x) = p (a x)) (names : Across e i j)
    (w : Code q) (S : Finset D) :
    cost j w (S.map p.toEmbedding) = cost i w S := by
  let u : ↥(expand a X) ≃ ↥(expand b (X.map p.toEmbedding)) :=
    e.subtypeEquiv (by intro x; simp [mem_expand,atoms])
  let v : Domain a X q ≃ Domain b (X.map p.toEmbedding) q := Equiv.sumCongr u (Equiv.refl _)
  have region_eq : region b (X.map p.toEmbedding) w (S.map p.toEmbedding) =
      (region a X w S).map v.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := v.surjective y
    rw [mem_map_equiv,v.symm_apply_apply]
    rcases x with x|s
    · simp [region,v,u,atoms,Equiv.subtypeEquiv]
    · simp [region,v]
  have entry (x : ↥(expand a X)) (r) : bit j w (u x) r = bit i w x r := by
    unfold bit
    change (∑ t, j.basisOf.word (e x) t * w.1 r t) = _
    rw [names x x.property]
  have edge (s t) : matrix j w (v s) (v t) = matrix i w s t := by
    rcases s with x|s <;> rcases t with y|t
    · exact iso.edge x y
    · exact entry x t
    · exact entry y s
    · rfl
  rw [cost,region_eq,rank_transport v edge]
  rfl

end MarkerOrder
end Rankwidth
end
