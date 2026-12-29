module

public import Rankwidth.JointDP

/-! Specialize the simultaneous recurrence to ordinary counting under arbitrary restrictions on the membership pattern at each atom. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {D : Type} [DecidableEq D] [DecidableEq I] {a : V → D} {L H : Finset D}
  {cost : D → Finset I → K}

variable [Fintype D]
open Classical

def indicator (P : D → Finset I → Prop) (x : D) (S : Finset I) : ℕ := if P x S then 1 else 0

def accepts (M : Matrix V V Bit) (a : V → D) (j : I → ℕ)
    (P : D → Finset I → Prop) (U : I → Finset D) :=
  (fun t => cutRank M (expand a (U t))) = j ∧ ∀ x, P x (pattern U x)

def tally (M : Matrix V V Bit) (a : V → D) (j : I → ℕ) (P : D → Finset I → Prop) :=
  (univ.filter (accepts M a j P)).card

omit [DecidableEq I] in
theorem indicator_prod (P : D → Finset I → Prop) (U : I → Finset D) :
    ∏ x, indicator P x (pattern U x) = if ∀ x, P x (pattern U x) then 1 else 0 := by
  split
  next v => exact prod_eq_one fun x _ => ite_eq_left (v x)
  next bad =>
    push Not at bad
    obtain ⟨x,n⟩ := bad
    exact prod_eq_zero (mem_univ x) (ite_eq_right n)

theorem tally_answer (M : Matrix V V Bit) (a : V → D) (j : I → ℕ)
    (P : D → Finset I → Prop) : answer M a (indicator P) j = tally M a j P := by
  have eq : tally M a j P = ∑ U, if accepts M a j P U then 1 else 0 := by simp [tally]
  rw [eq]
  apply sum_congr rfl
  intro U _
  rw [indicator_prod,accepts]
  split <;> simp_all

theorem tally_cap (M : Matrix V V Bit) (a : V → D) (j : I → ℕ) (P : D → Finset I → Prop) :
    tally M a j P ≤ 2^(Fintype.card D * Fintype.card I) := by
  apply (card_filter_le _ _).trans
  simp [pow_mul]

theorem Run.tally_eq {T : Bag I V ℕ} {P : D → Finset I → Prop} {j : I → ℕ}
    (sym : ∀ i j, M i j = M j i) (run : Run M a (indicator P) b w univ T)
    (hj : ∀ t, j t ≤ b) : count T M (blank I V) j = tally M a j P :=
  (run.answer_eq sym hj).trans (tally_answer ..)

end Joint

end Rankwidth.CutDP
end
