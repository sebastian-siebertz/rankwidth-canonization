module

public import Rankwidth.LiftTangle

/-! At least one side contains no low big set. On contracting that side we may recover every orientation by lifting, even if the order of the contracted side exceeds the order of the tangle. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

def Quiet (t : Tangle f j) (B : Finset V) := ∀ S ⊆ B, f S ≤ j → t.small S

theorem quiet_side (zero : f ∅ = 0) (t : Tangle f j) (B : Finset V) :
    Quiet t B ∨ Quiet t Bᶜ := by
  by_contra! no
  unfold Quiet at no
  push Not at no
  obtain ⟨⟨L,l,a,m⟩,R,r,b,n⟩ := no
  have empty : L ∩ R = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun _ u v => mem_compl.mp (r v) (l u)
  exact t.inter_big m n a b (by rw [empty]; exact t.tiny (by simp) (by omega))

def project (t : Tangle f j) (quiet : Quiet t B) : Tangle (f ∘ expand (collapse B)) j where
  small S := t.small (expand (collapse B) S)
  low _ m := t.low _ m
  orient S le := by
    rw [show expand (collapse B) Sᶜ = (expand (collapse B) S)ᶜ by ext; simp [mem_expand]]
    exact t.orient _ le
  single z le := by
    simp only [Function.comp_apply] at le
    cases z with
    | none =>
      rw [fiber_none] at le ⊢
      exact quiet _ (Subset.refl _) le
    | some i =>
      rw [fiber_some] at le ⊢
      exact t.single _ le
  three X Y Z x y z eq := by
    apply t.three _ _ _ x y z
    ext v
    have m : collapse B v ∈ X ∪ Y ∪ Z := eq.symm ▸ mem_univ _
    simpa [mem_expand] using m


variable (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
  (t : Tangle f j) (q : Quiet t B)

include h a q in
theorem dropped (low : f X ≤ j) (m : f B ≤ f (Xᶜ ∩ B)) :
    t.small (X \ B) ↔ t.small X := by
  have l := (negative m).order h
  change f (expand (collapse B) (drop B X)) ≤ f X at l
  rw [expand_drop] at l
  refine ⟨?_,fun u => t.down u (l.trans low) sdiff_subset⟩
  intro small
  by_cases bd : f B ≤ j
  · exact t.cover small (q _ (Subset.refl _) bd) low (by grind)
  have short := other_low h a (X := Xᶜ) (by rw [h.symm]; omega) m
  rw [compl_compl,h.symm X] at short
  exact t.cover small (q _ inter_subset_right (short.trans low)) low (by grind)

theorem recover (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
    (t : Tangle f j) (q : Quiet t B) : lift h g a (project t q) = t := by
  apply Tangle.ext_small
  intro S
  by_cases low : f S ≤ j
  · change orientation (project t q) S ↔ _
    rcases g.firm S with m|m
    · have l := (h.symm S).le.trans low
      have n : f B ≤ f (Sᶜᶜ ∩ B) := by rwa [compl_compl]
      have eq : (lift h g a (project t q)).small Sᶜ ↔ t.small Sᶜ := by
        apply (reads h a _ l (negative n)).trans
        change t.small (expand (collapse B) (drop B Sᶜ)) ↔ _
        rw [expand_drop]
        exact dropped h a t q l n
      rw [(lift h g a (project t q)).orient S low,t.orient S low,not_iff_not] at eq
      exact eq
    · apply (reads h a _ low (negative m)).trans
      change t.small (expand (collapse B) (drop B S)) ↔ _
      rw [expand_drop]
      exact dropped h a t q low m
  exact iff_of_false (fun m => low m.1) (fun m => low (t.low _ m))

theorem all_lifts (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) (a : Titanic f Bᶜ)
    (t : Tangle f j) :
    (∃ u, lift h g a u = t) ∨ (∃ v, lift h a (by rwa [compl_compl]) v = t) := by
  rcases quiet_side zero t B with l|r
  · exact .inl ⟨_,recover h g a t l⟩
  exact .inr ⟨_,recover h a (by rwa [compl_compl]) t r⟩

end Titanic

end Rankwidth
end
