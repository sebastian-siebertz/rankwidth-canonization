module

public import Rankwidth.ShortWitness

/-! Apply the binary question tree to every low cut. Its small side cannot contain a certificate, so the certificate must be on the big side. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

theorem ClosedSides.list {P : Finset V → Prop} (h : Connectivity f) (c : ClosedSides f D j P) :
    ∃ W : Finset (Finset V), W.card ≤ 4^(j+1) ∧ (∀ U ∈ W, Certificate P D j U) ∧
      ∀ S : Finset V, ∃ U ∈ W, U ⊆ S ∨ U ⊆ Sᶜ := by
  have start : Progress f P ∅ := by intro S _ _; simp
  obtain ⟨W,le,ok,hit⟩ := ask h c (2*j+1) start start (empty_subset _) (empty_subset _)
    (by omega) (by simp) (by simp)
  refine ⟨W,le.trans ?_,ok,fun S => hit S (empty_subset _) (empty_subset _)⟩
  rw [show 4 = 2^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Tangle.witness_list (t : Tangle f j) (h : Connectivity f) (zero : f ∅ = 0) :
    ∃ W, Witnesses t W ∧ W.card ≤ 4^(j+1) ∧ ∀ U ∈ W, U.card ≤ j+1 := by
  have c : ClosedSides f univ j t.small := by
    refine ⟨t.tiny (by simp) (by rw [zero]; omega),t.low,
      fun _ _ _ a b => t.cover a b,?_⟩
    intro S T u v sub
    apply t.three S T T u v v
    exact Subset.antisymm (subset_univ _) (sub.trans subset_union_left)
  obtain ⟨W,cap,ok,hit⟩ := c.list h
  refine ⟨W,?_,cap,fun U m => (ok U m).2.1⟩
  intro S low
  constructor
  · intro big
    obtain ⟨U,m,one⟩ := hit S
    exact ⟨U,m,one.resolve_right ((ok U m).2.2 _ ((t.orient S low).mpr big))⟩
  · rintro ⟨U,m,u⟩ small
    exact (ok U m).2.2 _ small u

end Rankwidth
end
