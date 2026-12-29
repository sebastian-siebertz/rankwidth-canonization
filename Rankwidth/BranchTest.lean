module

public import Rankwidth.Scale

/-! The size of the computed catalogue decides whether to branch. At the last occupied order its sole witness list answers every orientation query. -/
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

open Titanic
variable {f : Finset D → ℕ} {L : Lists D}

def Reads (f : Finset D → ℕ) (j : ℕ) (L : Lists D) :=
  (L.Nonempty ↔ Nonempty (Tangle f j)) ∧
  (L.card ≤ 1 ↔ ∀ U, ¬ Distinguishes f j U) ∧
  ∀ t : Tangle f j, code t ∈ L ∧ Witnesses t (code t)

theorem read_catalog (h : Connectivity f) (zero : f ∅ = 0)
    (ok : Full f j L) : Reads f j L := by
  have data (t : Tangle f j) : code t ∈ L ∧ Witnesses t (code t) :=
    ⟨(ok _).mpr ⟨t,rfl⟩,(Slots.shorten h zero t).1⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,data⟩
  · rintro ⟨W,m⟩
    obtain ⟨t,_⟩ := (ok _).mp m
    exact ⟨t⟩
  · rintro ⟨t⟩
    exact ⟨_,(data t).1⟩
  · rintro le U ⟨⟨t,m⟩,u,n⟩
    have low := t.low U m
    have hit := ((data u).2 U low).mp n
    rw [card_le_one.mp le _ (data u).1 _ (data t).1] at hit
    exact ((data t).2 U low).mpr hit m
  intro no
  apply card_le_one.mpr
  intro W w Z z
  obtain ⟨t,rfl⟩ := (ok W).mp w
  obtain ⟨u,rfl⟩ := (ok Z).mp z
  have eq : Slots.allSmall t = Slots.allSmall u := by
    ext A
    simp only [Slots.allSmall,mem_filter,mem_univ,true_and]
    exact ⟨fun m => Classical.byContradiction fun n => no A ⟨⟨t,m⟩,u,n⟩,
      fun m => Classical.byContradiction fun n => no A ⟨⟨u,m⟩,t,n⟩⟩
  rw [Titanic.code,Titanic.code,eq]

end High

end Rankwidth
end
