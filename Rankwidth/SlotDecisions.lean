module

public import Rankwidth.SlotSteps

/-! The same closure computation decides the width test and extension of prescribed small sides. On a small ground set both the number of slots and the number of effective updates fit the required bound. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
variable {P : Finset V → Prop} {T U : Table V j} {i : Key V j}

theorem saturate (h : Connectivity f) (j : ℕ) (P : Finset V → Prop) :
    ∃ (T : Table V j) (n : ℕ), Steps f P (fun _ => none) T n ∧ n ≤ cap V j ∧
      (closure f j P univ ↔ Stored T univ) := by
  have empty : Sound f P (fun _ : Key V j => none) := fun _ _ e => nomatch e
  obtain ⟨T,n,p,le⟩ := terminate h empty
  obtain ⟨stable,ok,_⟩ := p.result h empty
  refine ⟨T,n,p,by omega,?_⟩
  constructor
  · intro d
    obtain ⟨S,m,inc⟩ := (stable.complete h ok d.choose_spec.order).mp d
    rwa [Subset.antisymm (subset_univ S) inc] at m
  · rintro ⟨i,m⟩
    exact (ok i _ m).2

theorem width_test (h : Connectivity f) (j : ℕ) :
    ∃ (T : Table V j) (n : ℕ), Steps f (fun S => S.card ≤ 1) (fun _ => none) T n ∧
      n ≤ cap V j ∧ (Tree f j univ ↔ Stored T univ) := by
  obtain ⟨T,n,p,le,eq⟩ := saturate h j (fun S => S.card ≤ 1)
  exact ⟨T,n,p,le,(exact_width h j).symm.trans eq⟩

theorem feasibility (h : Connectivity f) (zero : f ∅ = 0) (low : ∀ S, P S → f S ≤ j) :
    ∃ (T : Table V j) (n : ℕ), Steps f (starting f j P) (fun _ => none) T n ∧
      n ≤ cap V j ∧ ((∃ t : Tangle f j, ∀ S, P S → t.small S) ↔ ¬ Stored T univ) := by
  obtain ⟨T,n,p,le,eq⟩ := saturate h j (starting f j P)
  exact ⟨T,n,p,le,(tangle_duality h zero low).trans (not_congr eq)⟩

omit [DecidableEq V] in
theorem small_cost {k : ℕ} (size : Fintype.card V ≤ 3^(4*k+1)) (bd : j ≤ k+1) (pos : 0 < k) :
    cap V j ≤ 2^(55*k^2) := by
  have le : Fintype.card V + 1 ≤ 2^(11*k) := by
    have e : 3^(4*k+1) ≤ 2^(10*k) := by
      apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have one := Nat.one_le_pow (10*k) 2 (by decide)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10*k+1 ≤ 11*k by omega))
    rw [pow_succ]
    omega
  apply (Nat.pow_le_pow_left le (2*j+1)).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_left k (show 2*j+1 ≤ 5*k by omega)]

end Slots

end Rankwidth
end
