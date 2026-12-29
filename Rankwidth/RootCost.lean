module

public import Rankwidth.Meter

/-! The schedule bound applies to the actual numbered result. On at most one vertex the starting table already suffices. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

theorem mark_width {U : Type} (G : Graph V C) (tags : V → Option U) :
    width (mark G tags) = width G :=
  le_antisymm (width_le (width_spec G).1 (width_spec G).2)
    (width_le (width_spec (mark G tags)).1 (width_spec (mark G tags)).2)

theorem RootTables.only (A : RootTables V C) (enc : C ↪ ℕ) (G : Graph V C) :
    (A.family.canonizer enc).run G = (A.build G).output :=
  mem_singleton.mp ((A.family.pool G).exists_min_image (key enc) (A.family.nonempty G)).choose_spec.1

def rootLimit (k n : ℕ) := 1 + 2*n*(1 + Trial.allowance k n)

def RootCost (rules : ∀ i, FarRule V i) (enc : C ↪ ℕ) (G : Graph V C)
    (out : Graph (Fin (Fintype.card V)) C) (r : ℕ) :=
  ∃ (A : RootEntry G) (z : ℕ), out = A.finish.output ∧ r = 1+z ∧
    ((Fintype.card V ≤ 1 ∧ A = start G univ ∧ z = 0) ∨
      Meter (rules (width G)) enc G (start G) univ A z)

theorem root_cost (rules : ∀ i, FarRule V i) (enc : C ↪ ℕ) (G : Graph V C) :
    ∃ r, RootCost rules enc G (((hierarchy rules enc).family.canonizer enc).run G) r ∧
      r ≤ rootLimit (width G) (Fintype.card V) := by
  rw [RootTables.only]
  have pos := (width_spec G).1
  have tree := (width_spec G).2
  have eq (A : RootEntry G) (ok : Computed (rules (width G)) enc G A) :
      ((hierarchy rules enc).build G).output = A.finish.output := by
    have h := computed_map (Iso.refl G) pos tree (rootRun_spec rules enc G) ok
    apply Table.output_eq (e := Equiv.refl V)
    exact (Aligned.castSet (expand_id univ) (expand_id univ) h).resize (root_rank G) card_univ (root_rank G) card_univ
  by_cases large : 2 ≤ Fintype.card V
  · have far : FarLemma G.edge id (width G) := by
      intro L ne low
      obtain ⟨pred,_⟩ := (rules (width G)).onAtoms_sound G.sym L ne low
      exact ⟨pred⟩
    obtain ⟨n,s,bd⟩ := root_schedule G tree pos large far
    obtain ⟨A,z,run,u⟩ := s.meter (rules (width G)) enc tree pos (start G)
    refine ⟨1+z,⟨A,z,eq A (fun _ => run.forget),rfl,.inr run⟩,?_⟩
    unfold rootLimit
    exact Nat.add_le_add_left (u.trans (Nat.mul_le_mul_right _ (by omega))) 1
  exact ⟨1+0,⟨start G univ,0,eq _ (fun h => False.elim (large h)),rfl,
    .inl ⟨by omega,rfl,rfl⟩⟩,by unfold rootLimit; omega⟩

end Rankwidth
end
