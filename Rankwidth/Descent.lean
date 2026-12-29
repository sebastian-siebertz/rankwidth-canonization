module

public import Rankwidth.Survey
public import Rankwidth.Dispatch

/-! Every hierarchy node pays for its own survey and one contraction or dispatch. The middle call uses the completed child tables. Forgetting the charges gives an ordinary evaluation. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open PiecesOf

inductive Descent (rule : DistanceRule V k) (enc : C ↪ ℕ) (b : ℕ) (G : Graph V C) :
    ∀ {D : Type} [Fintype D] [DecidableEq D] {a : V → D}, Bank G a →
      (X : Finset D) → PieceTable G (expand a X) → ℕ → Prop
  | finish {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      {q : ℕ} (plan : Survey G a X k q)
      (stop : ∀ i ≤ k, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      {p : ℕ} (T : Terminal (cutRank G.edge ∘ expand a) k p) (height : p ≤ k+1)
      (budget : MarkerBudget G a k b)
      {r : ℕ} (runs : Dispatch rule enc A b T X (Terminal.evaluate rule.rule enc X A T) r) :
      Descent rule enc b G A X (Terminal.evaluate rule.rule enc X A T) ((1+q)+r)
  | fork {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      {q : ℕ} (plan : Survey G a X k q)
      {j : ℕ} (bound : j ≤ k) (first : ∀ i < j, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      (F : Finset (Finset D)) (live : F.Nonempty)
      (exactly : ∀ E, E ∈ F ↔ Chosen (cutRank G.edge ∘ expand a) j E ∧ E ⊆ X)
      (P : PiecesOf X (merged X F))
      (B : Bank G a) (out : PieceTable G (expand a X))
      (n : Finset D → ℕ) (m : ℕ)
      (inside : ∀ U ∈ F, Descent rule enc b G ((singles_partition U).lift A)
        (region U (singles U)) ((singles_partition U).push a (B U)) (n U))
      (other : ∀ U, U ∉ F → B U = A U)
      (middle : Descent rule enc b G (P.lift B) (region X (merged X F)) (P.push a out) m) :
      Descent rule enc b G A X out ((1+q) + (m + ∑ U ∈ F, n U))


variable {rule : DistanceRule V k} {enc : C ↪ ℕ} {n : ℕ}
  {A : Bank G a} {out : PieceTable G (expand a X)}

theorem Descent.forget (run : Descent rule enc b G A X out n) : Evaluation rule.rule enc G A X out := by
  induction run with
  | finish A I _ stop T height _ _ => exact .finish A I stop T height
  | fork A I _ bd first F live exactly P B out _ _ _ other _ ih im =>
    exact .fork A I bd first F live exactly P B out ih other im

theorem descend (rule : DistanceRule V k) (enc : C ↪ ℕ)
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (fit : Fits k (Fintype.card V) b) (large : scale k (Fintype.card V) ≤ b)
    (s : Schedule G k a X n) (A : Bank G a) :
    ∃ t r, Descent rule enc b G A X t r ∧ r ≤ n * b^15 := by
  classical
  induction s with
  | finish I stop T bd _ _ =>
    obtain ⟨q,plan,u⟩ := survey_run fit tree I
    obtain ⟨r,h,le⟩ := dispatch rule enc A fit tree I pos T bd
    have low := fit.plus (fit.line fit.large (by decide)) u
    exact ⟨_,_,.finish A I plan stop T bd (markers G _ large) h,
      by rw [one_mul]; exact fit.plus (fit.up low (by decide)) le⟩
  | @fork D _ _ a X I j bound first F live exactly P n m _ _ each mid =>
    obtain ⟨q,plan,u⟩ := survey_run fit tree I
    have low := fit.plus (fit.line fit.large (by decide)) u
    let cap := b^15
    choose tables cost spec le using fun U h => each U h ((singles_partition U).lift A)
    let B : Bank G a := fun U => if h : U ∈ F then
      (singles_partition U).lower a (tables U h) else A U
    let r : Finset D → ℕ := fun U => if h : U ∈ F then cost U h else 0
    obtain ⟨result,z,done,l⟩ := mid (P.lift B)
    refine ⟨P.lower a result,_,.fork A I plan bound first F live exactly P B _ r z ?_ ?_ ?_,?_⟩
    · intro U h
      simp only [B,r,dite_eq_left h,push_lower]
      exact spec U h
    · intro U h
      simp [B,h]
    · rwa [push_lower]
    have sum : ∑ U ∈ F, r U ≤ (∑ U ∈ F, n U) * cap := by
      rw [sum_mul]
      exact sum_le_sum fun U h => by simpa only [r,dite_eq_left h] using le U h
    rw [add_mul,one_mul,add_mul]
    exact Nat.add_le_add (fit.up low (by decide)) (Nat.add_le_add l sum)
end High

end Rankwidth
end
