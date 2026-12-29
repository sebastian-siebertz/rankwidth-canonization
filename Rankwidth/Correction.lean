module

public import Rankwidth.BallSplit
public import Rankwidth.MarkerCodes

/-! Prediction at a distance and the residual cut-rank bound. The
prediction data are the conclusion of Hexagon 2612.07401v1, Lemma 6.3.
No canonical ordering of the classes or vectors is needed. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Matrix Module
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {a : V → D} {M P Q : Matrix V V Bit} {L : List (Finset D)} {d k : ℕ}

def dist (L : List (Finset D)) (x y : D) := 256 * distance L x y

theorem dist_self (L : List (Finset D)) (x : D) : dist L x x = 0 := by
  simp [dist,distance_counts]

theorem dist_symm (L : List (Finset D)) (x y : D) : dist L x y = dist L y x := by
  simp only [dist,distance_counts,iff_comm (a := x ∈ _) (b := y ∈ _)]

theorem triangle (L : List (Finset D)) (x y z : D) :
    dist L x z ≤ dist L x y + dist L y z := by
  induction L with
  | nil => simp [dist,distance_counts]
  | cons S L ih =>
    have step (i j : D) : dist (S::L) i j =
        dist L i j + if i ∈ S ↔ j ∈ S then 0 else 256 := by
      by_cases u : i ∈ S <;> by_cases v : j ∈ S <;>
        simp [dist,distance_counts,u,v,Nat.mul_add]
    rw [step,step,step]
    by_cases u : x ∈ S <;> by_cases v : y ∈ S <;> by_cases w : z ∈ S <;>
      simp [u,v,w] <;> omega

structure Prediction (M : Matrix V V Bit) (a : V → D) (L : List (Finset D)) (d : ℕ) where
  cls : V → Fin d
  vec : V → Option (Fin d)
  read : Fin d → Fin d → Bit
  centers : Finset D
  few : centers.card ≤ 4*d
  exceptional : ∀ i, vec i = none → ∃ z ∈ centers, dist L z (a i) ≤ 2*L.length
  correct : ∀ i j t, vec i = some t → L.length ≤ dist L (a i) (a j) → read t (cls j) = M i j

namespace Prediction
variable (p : Prediction M a L d)

def atPair (x y : Fin d × Option (Fin d)) : Bit :=
  match x.2,y.2 with
  | none,none => 0
  | some t,none => p.read t y.1
  | none,some u => p.read u x.1
  | some t,some u => if p.read t y.1 = p.read u x.1 then p.read t y.1 else 0

def code (i : V) := (p.cls i,p.vec i)

def correction : Matrix V V Bit := Matrix.of fun i j => p.atPair (p.code i) (p.code j)

omit [Fintype V] [DecidableEq V] in
theorem symmetric (i j : V) : p.correction i j = p.correction j i := by
  simp only [correction,of_apply,atPair,code]
  cases p.vec i <;> cases p.vec j <;> simp
  rename_i t u
  by_cases e : p.read t (p.cls j) = p.read u (p.cls i)
  · simp [e]
  · simp [e,Ne.symm e]

omit [DecidableEq V] in
theorem rank_bound : p.correction.rank ≤ d*(d+1) := by
  let T : Matrix (Fin d × Option (Fin d)) V Bit :=
    Matrix.of fun x i => p.atPair x (p.code i)
  apply (T.rank_submatrix_le p.code id).trans
  simpa [Fintype.card_prod] using T.rank_le_card_height

omit [Fintype V] [DecidableEq V] in
theorem residual_local (sym : ∀ i j, M i j = M j i) (i j : V)
    (out : ∀ z ∈ p.centers, 2*L.length < dist L z (a i))
    (nz : (M + p.correction) i j ≠ 0) : dist L (a i) (a j) < L.length := by
  by_contra! far
  have zero : ∀ x : Bit, x+x = 0 := by decide
  apply nz
  rw [Matrix.add_apply,correction,of_apply]
  unfold atPair code
  dsimp only
  cases h : p.vec i with
  | none =>
    obtain ⟨z,m,le⟩ := p.exceptional i h
    exact False.elim ((out z m).not_ge le)
  | some t =>
    have eq := p.correct i j t h far
    cases l : p.vec j with
    | none => simpa [eq] using zero (M i j)
    | some u =>
      have e := (p.correct j i u l (by rwa [dist_symm])).trans (sym j i)
      simpa [eq,e] using zero (M i j)

end Prediction

theorem rank_sum {I J : Type} [Fintype I] [Fintype J] (A B : Matrix I J Bit) :
    (A+B).rank ≤ A.rank + B.rank := by
  let R (C : Matrix I J Bit) := Submodule.span Bit (Set.range C.row)
  have incl : R (A+B) ≤ R A ⊔ R B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A.row i,Submodule.subset_span ⟨i,rfl⟩,
      B.row i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  have le := Submodule.finrank_mono incl
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (R A) (R B)
  rw [← finrank_span_range_row,← finrank_span_range_row,← finrank_span_range_row]
  change finrank Bit (R (A+B)) ≤ finrank Bit (R A) + finrank Bit (R B)
  omega

theorem cut_sum (M P : Matrix V V Bit) (S : Finset V) :
    cutRank (M+P) S ≤ cutRank M S + P.rank := by
  apply (rank_sum (rectangle M S Sᶜ) (rectangle P S Sᶜ)).trans
  exact Nat.add_le_add_left (P.rank_submatrix_le _ _) _

/-- Distinct crossing entries with zero cross terms give a diagonal
submatrix even if the chosen vertices were initially arbitrary. -/
theorem independent_crossings {I : Type} [DecidableEq I] {S : Finset V}
    (Z : Finset I) (x y : ↥Z → V) (l : ∀ i, x i ∈ S) (r : ∀ i, y i ∉ S)
    (diag : ∀ i, Q (x i) (y i) ≠ 0)
    (off : ∀ i j, i ≠ j → Q (x i) (y j) = 0) : Z.card ≤ cutRank Q S := by
  let u := fun i => (⟨x i,l i⟩ : ↥S)
  let v := fun i => (⟨y i,mem_compl.mpr (r i)⟩ : ↥(Sᶜ))
  have eq : (rectangle Q S Sᶜ).submatrix u v = 1 := by
    ext i j
    rw [Matrix.one_apply]
    split
    · next e =>
      subst j
      exact (by decide : ∀ z : Bit, z ≠ 0 → z = 1) _ (diag i)
    · next e => exact off i j e
  have le := (rectangle Q S Sᶜ).rank_submatrix_le u v
  rw [eq,rank_one,Fintype.card_coe] at le
  exact le

end Rankwidth.Metric
end
