module

public import Rankwidth.Descent

/-! A root run starts with width testing and the singleton tables. It ends with the numbered graph computed by the same hierarchy. The empty and one-vertex graphs need no descent. -/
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

def Root (rules : ∀ i, DistanceRule V i) (enc : C ↪ ℕ) (G : Graph V C)
    (out : Graph (Fin (Fintype.card V)) C) (r : ℕ) :=
  ∃ (A : RootEntry G) (p z : ℕ), Start G (width G) p ∧ out = A.finish.output ∧ r = (Fintype.card V+1+p)+z ∧
    ((Fintype.card V ≤ 1 ∧ A = start G univ ∧ z = 0) ∨
      Descent (rules (width G)) enc (scale (width G) (Fintype.card V)) G (start G) univ A z)

theorem root (rules : ∀ i, DistanceRule V i) (enc : C ↪ ℕ) (G : Graph V C) :
    ∃ r, Root rules enc G (((hierarchy (fun i => (rules i).rule) enc).family.canonizer enc).run G) r ∧
      r ≤ scale (width G) (Fintype.card V) ^ 18 := by
  rw [RootTables.only]
  have pos := (width_spec G).1
  let b := scale (width G) (Fintype.card V)
  have f : Fits (width G) (Fintype.card V) b := fits pos _
  obtain ⟨p,check,pc⟩ := start_run G f
  have tree := check.1
  have init : Fintype.card V+1+p ≤ b^17 :=
    f.up (f.plus (f.line f.size (by decide)) pc) (by decide)
  have eq (A : RootEntry G) (ok : Computed (rules (width G)).rule enc G A) :
      ((hierarchy (fun i => (rules i).rule) enc).build G).output = A.finish.output := by
    have h := computed_map (Iso.refl G) pos tree (rootRun_spec (fun i => (rules i).rule) enc G) ok
    apply Table.output_eq (e := Equiv.refl V)
    exact (Aligned.castSet (expand_id univ) (expand_id univ) h).resize (root_rank G) card_univ (root_rank G) card_univ
  by_cases large : 2 ≤ Fintype.card V
  · have far : FarLemma G.edge id (width G) := by
      intro L ne low
      obtain ⟨pred,_⟩ := (rules (width G)).rule.onAtoms_sound G.sym L ne low
      exact ⟨pred⟩
    obtain ⟨n,s,bd⟩ := root_schedule G tree pos large far
    obtain ⟨A,z,run,u⟩ := descend (rules (width G)) enc tree pos f le_rfl s (start G)
    refine ⟨_,⟨A,p,z,check,eq A (fun _ => run.forget),rfl,.inr run⟩,f.plus init ?_⟩
    have cap : n ≤ b^2 := by nlinarith [f.size,f.four]
    exact u.trans (Fits.times cap le_rfl)
  exact ⟨_,⟨start G univ,p,0,check,eq _ (fun h => False.elim (large h)),rfl,
    .inl ⟨by omega,rfl,rfl⟩⟩,f.plus init (Nat.zero_le _)⟩

end High

end Rankwidth
end
