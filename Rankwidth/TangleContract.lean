module

public import Rankwidth.WitnessLists
public import Rankwidth.Contractions

/-! Contract one small side to a single marker. Two tangles choosing it small can still be distinguished if each bipartition of that side has a part of at least its order. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Tangle

def collapse (B : Finset V) (x : V) : Option ↥(Bᶜ) :=
  if h : x ∈ B then none else some ⟨x,mem_compl.mpr h⟩

theorem fiber_none (B : Finset V) : expand (collapse B) {none} = B := by
  ext x
  by_cases m : x ∈ B <;> simp [mem_expand,collapse,m]

theorem fiber_some (B : Finset V) (z : ↥(Bᶜ)) :
    expand (collapse B) {some z} = {z.val} := by
  ext x
  by_cases m : x ∈ B
  · have ne : x ≠ z.val := fun h => mem_compl.mp z.property (h ▸ m)
    simp [mem_expand,collapse,m,ne]
  · simp [mem_expand,collapse,m,Subtype.ext_iff]

theorem pull_large (inc : B ⊆ X) :
    expand (collapse B) (X.image (collapse B)) = X := by
  ext x
  rw [mem_expand]
  constructor
  · intro h
    obtain ⟨y,m,eq⟩ := mem_image.mp h
    by_cases a : x ∈ B
    · exact inc a
    by_cases b : y ∈ B
    · simp [collapse,a,b] at eq
    simp [collapse,a,b,Subtype.ext_iff] at eq
    exact eq ▸ m
  exact mem_image_of_mem _

def restrict (t : Tangle f j) (small : t.small B) : Tangle (f ∘ expand (collapse B)) j where
  small S := t.small (expand (collapse B) S)
  low _ m := t.low _ m
  orient S le := by
    rw [show expand (collapse B) Sᶜ = (expand (collapse B) S)ᶜ by ext; simp [mem_expand]]
    exact t.orient _ le
  single z le := by
    simp only [Function.comp_apply] at le
    cases z with
    | none => rwa [fiber_none]
    | some i =>
      rw [fiber_some] at le ⊢
      exact t.single _ le
  three X Y Z x y z eq := by
    apply t.three _ _ _ x y z
    ext v
    have m : collapse B v ∈ X ∪ Y ∪ Z := eq.symm ▸ mem_univ _
    simpa [mem_expand] using m

def Firm (f : Finset V → ℕ) (B : Finset V) :=
  ∀ S, f B ≤ f (S ∩ B) ∨ f B ≤ f (Sᶜ ∩ B)

theorem ext_small {t u : Tangle f j} (eq : ∀ S, t.small S ↔ u.small S) : t = u := by
  cases t
  cases u
  congr
  exact funext fun S => propext (eq S)

theorem restrict_injective (h : Connectivity f) (firm : Firm f B) {t u : Tangle f j}
    (l : t.small B) (r : u.small B) (eq : t.restrict l = u.restrict r) : t = u := by
  have move (S : Finset V) (low : f S ≤ j) (meet : f B ≤ f (S ∩ B)) :
      t.small S ↔ u.small S := by
    have cap : f (S ∪ B) ≤ j := by have := h.submod S B; omega
    let W := (S ∪ B).image (collapse B)
    have agree : (t.restrict l).small W ↔ (u.restrict r).small W := by rw [eq]
    change t.small (expand (collapse B) W) ↔ u.small (expand (collapse B) W) at agree
    rw [show expand (collapse B) W = S ∪ B from pull_large subset_union_right] at agree
    exact ⟨fun m => u.down (agree.mp (t.cover m l cap (Subset.refl _))) low subset_union_left,
      fun m => t.down (agree.mpr (u.cover m r cap (Subset.refl _))) low subset_union_left⟩
  apply ext_small
  intro S
  by_cases low : f S ≤ j
  · rcases firm S with a|b
    · exact move S low a
    · have z := move Sᶜ (by rwa [h.symm]) b
      rwa [t.orient S low,u.orient S low,not_iff_not] at z
  exact iff_of_false (fun m => low (t.low _ m)) (fun m => low (u.low _ m))

end Tangle

end Rankwidth
end
