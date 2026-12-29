module

public import Rankwidth.OptimalWalk

/-! For each winning pair obtain all balls by counting, call the prediction rule once and visit every padded row tuple. The order test on unions of classes follows from the span bound. -/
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

open Trial CutDP.Joint Classical

def MetricBatch (F : DistanceRule V k) (G : Graph V C) (a : V → D)
    (Y : Finset D) (w : D → ℕ) (r : ℕ) :=
  ∃ (T : Counter V) (R : D → D → Counter V),
    Run G.edge a (tracked (mass Y w) (indicator fun _ _ => True)) k (4*k) univ T ∧
    (∀ x y, Run G.edge a (tracked (mass Y w) (indicator (apart x y))) k (4*k) univ (R x y)) ∧
    let m := queryValue T G.edge k (total Y w)
    let u := fun x y => queryValue (R x y) G.edge k (total Y w) +
      queryValue (R y x) G.edge k (total Y w)
    let P := F.fromCounts G.edge a m u
    (∀ x y, ball (sample G.edge a Y w k) x (distance (sample G.edge a Y w k) x y) =
      univ.filter (fun z => u x z ≤ u x y)) ∧
    matrix F.rule G a Y w = P ∧ rowSets F.rule G a Y w = subsets (reps P) (2*k) ∧
    (∀ B : Finset V, B.card ≤ 2*k → (Bank.CanJoin G a Y (shade G.edge P a B) (2*k) ↔
      (expand a Y).Nonempty)) ∧
    r = (2 + 2*(Fintype.card D)^2) + (Y.card + ((reps P).card+1)^(2*k))

theorem metric_run (F : DistanceRule V k) (s : Fits k (Fintype.card V) b)
    (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (Y : Finset D) (w : D → ℕ) :
    ∃ r, MetricBatch F G a Y w r ∧ r ≤ b^5 := by
  obtain ⟨T,R,run,ok,len,eq⟩ := distances G.sym (atom_branch tree s.pos I) Y w k
  let P := matrix F.rule G a Y w
  refine ⟨(2+2*(Fintype.card D)^2)+(Y.card+((reps P).card+1)^(2*k)),
    ⟨T,R,run,ok,?_⟩,?_⟩
  · dsimp only
    constructor
    · intro x y; simp [ball,eq]
    rw [← len,← funext (fun x => funext (eq x)),← F.read]
    refine ⟨rfl,rfl,?_,rfl⟩
    exact fun B bd => ⟨fun h => h.1,join_of_rows F.rule G a Y w bd⟩
  have nr : (reps P).card ≤ Metric.limit k := by
    apply card_image_le.trans
    simpa using (sample_bounds F.rule G a Y w).2
  have row : ((reps P).card+1)^(2*k) ≤ b := by
    apply (Nat.pow_le_pow_left ((Nat.succ_le_succ nr).trans (limit_bound s.pos)) _).trans
    rw [← pow_mul]
    exact s.exp (by nlinarith)
  have size := Fintype.card_le_of_surjective a I.onto
  have sz := s.size
  have four := s.four
  have v : 2*(Fintype.card D)^2 ≤ b^3 := by
    rw [pow_succ b 2,mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  exact s.plus (s.plus (s.line (by omega) (by decide)) v)
    (s.up (s.plus (s.line ((card_le_univ Y).trans (by omega)) (i := 1)) (s.line row)) (by decide))

end High

end Rankwidth
end
