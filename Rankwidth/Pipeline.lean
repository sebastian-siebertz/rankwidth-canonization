module

public import Rankwidth.Canon

/-! Composition of the two reductions in Section 9. There is one family
for the original colors and one for the graphs with extra vertex tags. -/
@[expose] public section
noncomputable section
namespace Rankwidth.RootFamily
open Equiv
variable {n : ℕ} {C : Type} (F : RootFamily (Fin n) C) (enc : C ↪ ℕ)

def numbered (G : Graph (Fin n) C) : Graph (Fin n) C :=
  renumber ((F.canonizer enc).run G) (finCongr (Fintype.card_fin n))

theorem numbered_copy (G : Graph (Fin n) C) : ∃ e, Iso G (F.numbered enc G) e := by
  obtain ⟨e,he⟩ := (F.canonizer enc).copy G
  exact ⟨_,he.trans (renumber_iso _ _)⟩

/-- The selected graph is a complete invariant. The map and generators
describe exactly the labelings to that graph, even if some vertices are
indistinguishable. No bound on computing either family is assumed here. -/
theorem canonization (T : RootFamily (Fin n) (C × Option (Fin n)))
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let H := F.numbered enc G
    let D := T.canonizer tag
    let π := witness (isoTest D G H) ∅ 1
    let S := generators (isoTest D G G)
    (∀ K, H = F.numbered enc K ↔ ∃ e, Iso G K e) ∧
    Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Perm (Fin n))), a.trans π = d := by
  refine ⟨?_, full_labelings (T.canonizer tag) G _ (F.numbered_copy enc G)⟩
  intro K
  constructor
  · intro eq
    obtain ⟨e,he⟩ := F.numbered_copy enc G
    obtain ⟨d,hd⟩ := F.numbered_copy enc K
    rw [eq] at he
    exact ⟨_,he.trans hd.symm⟩
  · rintro ⟨_,i⟩
    unfold numbered
    rw [(F.canonizer enc).invariant i]

end Rankwidth.RootFamily
end
