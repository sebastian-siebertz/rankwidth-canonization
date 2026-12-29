module

public import Rankwidth.OptimalWalk

/-! One enumeration of tied pairs and one stopping test with a possible weight update per round. Early stopping saves the unused rounds. -/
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

variable {f : Finset D → ℕ} {t : Tangle f j} {w : D → ℕ}

inductive Votes (t : Tangle f j) (k : ℕ) (X : Finset D) :
    ℕ → (D → ℕ) → (D → ℕ) → ℕ → Prop
  | zero (w : D → ℕ) : Votes t k X 0 w w 0
  | done {w : D → ℕ} {r l : ℕ} (run : Enumerate pairBit (best t k (4^(j+1)) X w) r)
      (stop : Stop (4^(j+1)) X w (best t k (4^(j+1)) X w)) :
      Votes t k X (l+1) w w (1+r)
  | step {w u : D → ℕ} {r l m : ℕ} (run : Enumerate pairBit (best t k (4^(j+1)) X w) r)
      (again : ¬ Stop (4^(j+1)) X w (best t k (4^(j+1)) X w))
      (next : Votes t k X l (update (best t k (4^(j+1)) X w) w) u m) :
      Votes t k X (l+1) w u ((1+r)+m)

theorem vote_run (s : Fits k n b) (sz : Fintype.card D ≤ n) (bd : j ≤ k)
    (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty) (p : Positive X w) (l : ℕ) :
    ∃ r, Votes t k X l w (iterate t k (4^(j+1)) X l w) r ∧ r ≤ l*b^6 := by
  induction l generalizing w with
  | zero => exact ⟨_,.zero _,Nat.zero_le _⟩
  | succ l ih =>
    have cap : (best t k (4^(j+1)) X w).card ≤ b := by
      apply (best_bound t h (p.total_pos ne) (by positivity) p.2).trans
      apply (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)).trans
      exact (vote_cap s.pos bd).trans (s.exp (by unfold bitsPer; nlinarith))
    obtain ⟨r,run,le⟩ := pair_walk s sz cap
    have q : 1+r ≤ b^6 := s.plus (s.line s.large (by decide)) le
    rw [Weight.iterate,Nat.succ_mul,add_comm (l*b^6)]
    dsimp only
    split
    · rename_i done
      exact ⟨_,.done run done,q.trans (Nat.le_add_right ..)⟩
    rename_i again
    obtain ⟨m,next,cap⟩ := ih (p.step (best_live t small X w k (4^(j+1))))
    exact ⟨_,.step run again next,Nat.add_le_add q cap⟩

def Distribution (t : Tangle f j) (k : ℕ) (X : Finset D) (w : D → ℕ) (r : ℕ) :=
  ∃ u c, Votes t k X (fuel X (4^(j+1))) (ones X) u c ∧
    w = round X.card X u ∧ r = 1+c

theorem distribute (s : Fits k n b) (sz : Fintype.card D ≤ n) (bd : j ≤ k)
    (h : Connectivity f) (small : t.small ∅) (ne : X.Nonempty) :
    ∃ r, Distribution t k X (distribution t k X.card X) r ∧ r ≤ b^8 := by
  have p : Positive X (ones X) := ⟨fun x m => by simp [ones,m],fun x m => by simp [ones,m]⟩
  obtain ⟨c,run,le⟩ := vote_run s sz bd h small ne p (fuel X (4^(j+1)))
  have cap := (bits_bound s.pos bd X).trans
    ((Nat.mul_le_mul_left _ (Nat.succ_le_succ ((card_le_univ X).trans sz))).trans s.rounds)
  have bd' : fuel X (4^(j+1)) ≤ b :=
    (Nat.le_mul_of_pos_left _ (show 0 < bitsPer k by unfold bitsPer; have := s.pos; positivity)).trans
      ((Nat.le_succ _).trans cap)
  refine ⟨_,⟨_,_,run,rfl,rfl⟩,s.plus (s.line s.large (by decide)) ?_⟩
  rw [pow_succ b 6,mul_comm]
  exact le.trans (Nat.mul_le_mul_right _ bd')

end High

end Rankwidth
end
