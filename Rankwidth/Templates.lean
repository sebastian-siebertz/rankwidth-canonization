module

public import Rankwidth.Types
public import Mathlib.Tactic.Linarith

/-! A direct count of the possible probe specifications and the passage
from a feasible assignment of roles back to actual vertices. -/
@[expose] public section
namespace Rankwidth

/-- One length for the first lists and one per possible role, followed
by up to 6b pairs of role and temporary type. Unused slots can be padded. -/
abbrev Template (b : ℕ) :=
  (Fin (2*b+1) → Fin (b+1)) ×
  (Fin (6*b) → Fin (2*b+1) × Fin ((2*b+1)*2^b))

theorem template_count (b : ℕ) : Fintype.card (Template b) ≤ 2 ^ (36*b^2) := by
  have roles : 2*b+1 ≤ 2^(2*b) := by
    have := Nat.lt_two_pow_self (n := 2*b)
    omega
  have len : b+1 ≤ 2^(2*b) := by omega
  have pair : (2*b+1)*((2*b+1)*2^b) ≤ 2^(5*b) := by
    apply (Nat.mul_le_mul roles (Nat.mul_le_mul_right (2^b) roles)).trans
    rw [← pow_add,← pow_add]
    exact le_of_eq (congrArg (fun n : ℕ => 2^n) (by omega))
  simp only [Template,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left len _) (Nat.pow_le_pow_left pair _)).trans
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.le_mul_self b]

variable {V D R P T : Type}

/-- Repetitions are permitted. Independent witnesses at all positions
realize every prescribed bit between different roles simultaneously. -/
theorem realize {M : Matrix V V Bit} {child : V → D} {typ : V → T}
    (consistent : ∀ x y u v, child x ≠ child y → child u ≠ child v →
      typ x = typ u → typ y = typ v → M x y = M u v)
    (assign : R ↪ D) (role : P → R) (want : P → T)
    (feasible : ∀ i, ∃ x, child x = assign (role i) ∧ typ x = want i) :
    ∃ probe : P → V, (∀ i, child (probe i) = assign (role i) ∧ typ (probe i) = want i) ∧
      ∀ i j, role i ≠ role j → ∀ u v, child u ≠ child v →
        typ u = want i → typ v = want j → M (probe i) (probe j) = M u v := by
  choose probe h using feasible
  refine ⟨probe,h,?_⟩
  intro i j ne u v diff hu hv
  apply consistent _ _ _ _ _ diff ((h i).2.trans hu.symm) ((h j).2.trans hv.symm)
  rw [(h i).1,(h j).1]
  exact assign.injective.ne ne

end Rankwidth
