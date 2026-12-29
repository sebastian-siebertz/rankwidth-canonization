module

public import Rankwidth.TerminalSum

/-! Count calls in the hierarchy and all shared suitable-set evaluations. The middle call reads the finished inner tables. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

open PiecesOf

inductive Meter (rule : FarRule V k) (enc : C ↪ ℕ) (G : Graph V C) :
    ∀ {D : Type} [Fintype D] [DecidableEq D] {a : V → D}, Bank G a →
      (X : Finset D) → PieceTable G (expand a X) → ℕ → Prop
  | finish {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      (stop : ∀ i ≤ k, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      {p : ℕ} (T : Terminal (cutRank G.edge ∘ expand a) k p) (height : p ≤ k+1)
      {r : ℕ} (runs : Terminal.Tally rule enc A X (Terminal.evaluate rule enc X A T) r) :
      Meter rule enc G A X (Terminal.evaluate rule enc X A T) (1+r)
  | fork {D : Type} [Fintype D] [DecidableEq D] {a : V → D} {X : Finset D}
      (A : Bank G a) (I : Instance (cutRank G.edge) k a X)
      {j : ℕ} (bound : j ≤ k) (first : ∀ i < j, ∀ U, ¬ Distinguishes (cutRank G.edge ∘ expand a) i U)
      (F : Finset (Finset D)) (live : F.Nonempty)
      (exactly : ∀ E, E ∈ F ↔ Chosen (cutRank G.edge ∘ expand a) j E ∧ E ⊆ X)
      (P : PiecesOf X (merged X F))
      (B : Bank G a) (out : PieceTable G (expand a X))
      (n : Finset D → ℕ) (m : ℕ)
      (inside : ∀ U ∈ F, Meter rule enc G ((singles_partition U).lift A)
        (region U (singles U)) ((singles_partition U).push a (B U)) (n U))
      (other : ∀ U, U ∉ F → B U = A U)
      (middle : Meter rule enc G (P.lift B) (region X (merged X F)) (P.push a out) m) :
      Meter rule enc G A X out (1 + (m + ∑ U ∈ F, n U))


variable {rule : FarRule V k} {enc : C ↪ ℕ} {n : ℕ}
  {A : Bank G a} {out : PieceTable G (expand a X)}

theorem Meter.forget (run : Meter rule enc G A X out n) : Evaluation rule enc G A X out := by
  induction run with
  | finish A I stop T height _ => exact .finish A I stop T height
  | fork A I bd first F live exactly P B out _ _ _ other _ ih im =>
    exact .fork A I bd first F live exactly P B out ih other im

theorem Schedule.meter (rule : FarRule V k) (enc : C ↪ ℕ)
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (s : Schedule G k a X n) (A : Bank G a) :
    ∃ t r, Meter rule enc G A X t r ∧ r ≤ n * (1 + Trial.allowance k (Fintype.card V)) := by
  classical
  induction s with
  | finish I stop T bd _ _ =>
    obtain ⟨r,h,le⟩ := Terminal.tally rule enc A tree I pos T bd
    exact ⟨_,_,.finish A I stop T bd h,by simpa using Nat.add_le_add_left le 1⟩
  | @fork D _ _ a X I j bound first F live exactly P n m _ _ each mid =>
    let cap := 1 + Trial.allowance k (Fintype.card V)
    choose tables cost spec le using fun U h => each U h ((singles_partition U).lift A)
    let B : Bank G a := fun U => if h : U ∈ F then
      (singles_partition U).lower a (tables U h) else A U
    let r : Finset D → ℕ := fun U => if h : U ∈ F then cost U h else 0
    obtain ⟨result,z,done,l⟩ := mid (P.lift B)
    refine ⟨P.lower a result,_,.fork A I bound first F live exactly P B _ r z ?_ ?_ ?_,?_⟩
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
    exact Nat.add_le_add (by omega) (Nat.add_le_add l sum)

end Rankwidth
end
