module

public import Rankwidth.GroundMap

/-! Evaluate every scheduled call. In a fork only the tables on the distinguishing sides are replaced before the central call. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

open PiecesOf

inductive Evaluation (rule : FarRule V k) (enc : C ↪ ℕ) (G : Graph V C) :
    ∀ {D : Type} [Fintype D] [DecidableEq D] {a : V → D}, Bank G a →
      (X : Finset D) → PieceTable G (expand a X) → Prop
  | finish {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      (stop : ∀ i ≤ k, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      {p : ℕ} (T : Terminal (cutRank G.edge ∘ expand a) k p) (height : p ≤ k+1)
      : Evaluation rule enc G A X (Terminal.evaluate rule enc X A T)
  | fork {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      {j : ℕ} (bound : j ≤ k) (first : ∀ i < j, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      (F : Finset (Finset D)) (live : F.Nonempty)
      (exactly : ∀ E, E ∈ F ↔ Chosen (cutRank G.edge ∘ expand a) j E ∧ E ⊆ X)
      (P : PiecesOf X (merged X F))
      (B : Bank G a) (out : PieceTable G (expand a X))
      (inside : ∀ U ∈ F, Evaluation rule enc G ((singles_partition U).lift A)
        (region U (singles U)) ((singles_partition U).push a (B U)))
      (other : ∀ U, U ∉ F → B U = A U)
      (middle : Evaluation rule enc G (P.lift B) (region X (merged X F)) (P.push a out)) :
      Evaluation rule enc G A X out

theorem Schedule.eval (rule : FarRule V k) (enc : C ↪ ℕ) {n : ℕ}
    (s : Schedule G k a X n) (A : Bank G a) : ∃ t, Evaluation rule enc G A X t := by
  classical
  induction s with
  | finish I stop T bd _ _ => exact ⟨_,.finish A I stop T bd⟩
  | @fork D _ _ a X I j bound first F live exactly P n m _ _ each mid =>
    choose tables spec using fun U h => each U h ((singles_partition U).lift A)
    let B : Bank G a := fun U => if h : U ∈ F then
      (singles_partition U).lower a (tables U h) else A U
    obtain ⟨result,done⟩ := mid (P.lift B)
    refine ⟨P.lower a result,.fork A I bound first F live exactly P B _ ?_ ?_ ?_⟩
    · intro U h
      simp only [B,dite_eq_left h,push_lower]
      exact spec U h
    · intro U h
      simp [B,h]
    · rwa [push_lower]

end Rankwidth
end
