module

public import Rankwidth.Titanic

/-! A side in a contraction agrees with the original side away from the marker. It receives the marker precisely when that placement is chosen, and either permitted placement can only decrease the cut order. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle
abbrev Ground (B : Finset V) := Option ↥(Bᶜ)
abbrev contracted (f : Finset V → ℕ) (B : Finset V) := f ∘ expand (collapse B)

def Place (f : Finset V → ℕ) (B S : Finset V) (U : Finset (Ground B)) :=
  (∀ x : ↥(Bᶜ), some x ∈ U ↔ x.val ∈ S) ∧
  (none ∈ U → f B ≤ f (S ∩ B)) ∧ (none ∉ U → f B ≤ f (Sᶜ ∩ B))

open Classical in
def drop (B S : Finset V) : Finset (Ground B) :=
  univ.filter (fun z => match z with | none => False | some x => x.val ∈ S)

def mark (B S : Finset V) : Finset (Ground B) := insert none (drop B S)

@[simp] theorem none_drop (B S : Finset V) : none ∉ drop B S := by simp [drop]
@[simp] theorem some_drop {x : ↥(Bᶜ)} : some x ∈ drop B X ↔ x.val ∈ X := by simp [drop]

theorem expand_drop (B X : Finset V) : expand (collapse B) (drop B X) = X \ B := by
  ext x
  by_cases m : x ∈ B <;> simp [mem_expand,collapse,m]

theorem expand_mark (B X : Finset V) : expand (collapse B) (mark B X) = X ∪ B := by
  ext x
  by_cases m : x ∈ B <;> simp [mem_expand,collapse,m,mark]

variable {U W : Finset (Ground B)}

theorem positive (m : f B ≤ f (X ∩ B)) : Place f B X (mark B X) :=
  ⟨fun _ => by simp [mark],fun _ => m,fun n => False.elim (n (mem_insert_self ..))⟩

theorem negative (m : f B ≤ f (Xᶜ ∩ B)) : Place f B X (drop B X) :=
  ⟨fun _ => some_drop,fun h => False.elim (none_drop _ _ h),fun _ => m⟩

theorem place_exists (g : Titanic f B) (X : Finset V) : ∃ U, Place f B X U := by
  rcases g.firm X with l|r
  · exact ⟨_,positive l⟩
  exact ⟨_,negative r⟩

theorem Place.flip (p : Place f B X U) : Place f B Xᶜ Uᶜ := by
  refine ⟨fun i => by rw [mem_compl,mem_compl,p.1],fun m => p.2.2 (mem_compl.mp m),?_⟩
  intro n
  rw [compl_compl]
  exact p.2.1 (by simpa using n)

theorem Place.present (p : Place f B X U) (m : none ∈ U) : U = mark B X := by
  ext z
  cases z with
  | none => simp [mark,m]
  | some x => simp [mark,p.1]

theorem Place.absent (p : Place f B X U) (m : none ∉ U) : U = drop B X := by
  ext z
  cases z with
  | none => simp [m]
  | some x => simp [p.1]

theorem Place.order (h : Connectivity f) (p : Place f B X U) :
    contracted f B U ≤ f X := by
  change f (expand (collapse B) U) ≤ f X
  by_cases m : none ∈ U
  · rw [p.present m,expand_mark]
    have := p.2.1 m
    have := h.submod X B
    omega
  rw [p.absent m,expand_drop]
  have := p.2.2 m
  have cmp := h.posi X B
  rw [sdiff_eq_inter_compl B X,inter_comm B Xᶜ] at cmp
  omega

theorem other_low (h : Connectivity f) (g : Titanic f Bᶜ)
    (low : f X < f B) (meet : f B ≤ f (X ∩ B)) : f (Xᶜ ∩ B) ≤ f X := by
  have bound : f (X ∪ B) ≤ f X := by have := h.submod X B; omega
  have g' := g.firm X
  rw [h.symm B,← compl_union, h.symm (X ∪ B)] at g'
  have one : f B ≤ f (X ∩ Bᶜ) := g'.resolve_right (by omega)
  have := h.submod X Bᶜ
  have e := h.symm (X ∪ Bᶜ)
  rw [compl_union,compl_compl] at e
  rw [h.symm B] at this
  omega

theorem unique_if_low (h : Connectivity f) (g : Titanic f Bᶜ) (low : f X < f B)
    (p : Place f B X U) (q : Place f B X W) : U = W := by
  have forced (m : none ∈ U) (n : none ∉ W) : False :=
    low.not_ge ((q.2.2 n).trans (other_low h g low (p.2.1 m)))
  by_cases m : none ∈ U
  · exact (p.present m).trans (q.present (Classical.byContradiction fun n => forced m n)).symm
  have n : none ∉ W := fun n => low.not_ge ((p.2.2 m).trans (other_low h g low (q.2.1 n)))
  exact (p.absent m).trans (q.absent n).symm

end Titanic

end Rankwidth
end
