module

public import Rankwidth.Derivations
public import Rankwidth.ShortWitness
public import Rankwidth.Tree

/-! If a closed family leaves a cut undecided, add a minimal undecided side. An exact derivation could use that new side on only one branch. The complements along that branch exclude a derivation of the whole ground set. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

def closure (f : Finset V → ℕ) (j : ℕ) (P : Finset V → Prop) (S : Finset V) :=
  ∃ n, Derivation f j P S n

variable {P : Finset V → Prop}

theorem close_base (m : P X) (low : f X ≤ j) : closure f j P X :=
  ⟨_,.leaf m (Subset.refl _) low⟩

theorem close_join (a : closure f j P A) (b : closure f j P B)
    (low : f X ≤ j) (sub : X ⊆ A ∪ B) : closure f j P X := by
  obtain ⟨_,l⟩ := a
  obtain ⟨_,r⟩ := b
  exact ⟨_,.node l r sub low⟩

theorem close_closed (small : closure f j P ∅) (top : f univ ≤ j)
    (omitTop : ¬ closure f j P univ) : ClosedSides f univ j (closure f j P) := by
  refine ⟨small,fun _ m => m.choose_spec.order,fun _ _ _ a b => close_join a b,?_⟩
  exact fun _ _ a b sub => omitTop (close_join a b top sub)

omit [Fintype V] in
theorem ExactTree.low {S : Finset V} (t : ExactTree f j P S) : f S ≤ j := by cases t <;> assumption

theorem ClosedSides.extend (h : Connectivity f) (c : ClosedSides f univ j P)
    (ne : X.Nonempty) (no : ¬ P Xᶜ) (minimal : ∀ S ⊂ X, f S ≤ j → P S) :
    ¬ closure f j (fun S => P S ∨ S = X) univ := by
  rintro ⟨_,t⟩
  obtain ⟨Y,sub,exactY⟩ := t.exact_superset h
  have eq := Subset.antisymm (subset_univ Y) sub
  have invariant (U) (e : ExactTree f j (fun S => P S ∨ S = X) U) :
      P U ∨ X ⊆ U ∧ ¬ P Uᶜ := by
    induction e with
    | @leaf S U base inc low =>
      rcases base with p|equal
      · exact .inl (c.close U U S p p low (inc.trans subset_union_left))
      subst U
      by_cases m : X ⊆ S
      · exact .inr ⟨m,by rwa [Subset.antisymm inc m]⟩
      exact .inl (minimal S ⟨inc,m⟩ low)
    | @node L R t u d low l r =>
      rcases l with l|⟨a,b⟩ <;> rcases r with r|⟨s,v⟩
      · exact .inl (c.close L R _ l r low (Subset.refl _))
      · refine .inr ⟨s.trans subset_union_right,fun n => v ?_⟩
        exact c.close _ _ _ n l (by rw [h.symm]; exact u.low) (by intro x m; simp only [mem_union,mem_compl] at m ⊢; tauto)
      · refine .inr ⟨a.trans subset_union_left,fun n => b ?_⟩
        exact c.close _ _ _ n r (by rw [h.symm]; exact t.low) (by intro x m; simp only [mem_union,mem_compl] at m ⊢; tauto)
      · obtain ⟨x,m⟩ := ne
        exact False.elim (disjoint_left.mp d (a m) (s m))
  rw [eq] at exactY
  rcases invariant _ exactY with full|⟨_,miss⟩
  · exact c.miss _ _ full full subset_union_left
  · exact miss (by rw [compl_univ]; exact c.empty)

theorem exact_width (h : Connectivity f) (j : ℕ) :
    closure f j (fun S => S.card ≤ 1) univ ↔ Tree f j univ := by
  constructor
  · rintro ⟨_,t⟩
    obtain ⟨Y,sub,g⟩ := t.exact_superset h
    suffices build : ∀ U, ExactTree f j (fun S => S.card ≤ 1) U → Tree f j U by
      rw [← Subset.antisymm sub (subset_univ Y)] at g
      exact build _ g
    intro U e
    induction e with
    | leaf tiny i low => exact .leaf ((card_le_card i).trans tiny) low
    | node _ _ d low l r => exact .fork l r d low
  · intro t
    suffices aux : ∀ U, Tree f j U → closure f j (fun S => S.card ≤ 1) U from aux _ t
    intro U u
    induction u with
    | leaf size low => exact close_base size low
    | fork _ _ _ low l r => exact close_join l r low (Subset.refl _)

end Rankwidth
end
