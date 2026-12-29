module

public import Rankwidth.Placement

/-! Lift a tangle from a contraction. Any permitted placement gives the same answer. In a hypothetical cover by three small sets one of them can receive the marker, contradicting the contracted tangle. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

variable (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
  (t : Tangle (contracted f B) j) {U W : Finset (Ground B)}

include h a in
theorem agree (low : f X ≤ j) (p : Place f B X U) (q : Place f B X W)
    (sm : t.small U) : t.small W := by
  by_cases less : f X < f B
  · rwa [← unique_if_low h a less p q]
  have marker : t.small {none} := by
    apply t.single
    change f (expand (collapse B) {none}) ≤ j
    rw [fiber_none]
    omega
  apply t.cover sm marker ((q.order h).trans low)
  intro z m
  cases z with
  | none => exact mem_union_right _ (mem_singleton_self _)
  | some x => exact mem_union_left _ ((p.1 x).mpr ((q.1 x).mp m))

def orientation (X : Finset V) := f X ≤ j ∧ ∃ U, Place f B X U ∧ t.small U

include h a in
theorem reads (low : f X ≤ j) (p : Place f B X U) : orientation t X ↔ t.small U := by
  constructor
  · rintro ⟨_,W,q,s⟩
    exact agree h a t low q p s
  exact fun m => ⟨low,U,p,m⟩

theorem drop_tiny (x : V) : (drop B {x}).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (_|y) m (_|z) n <;> simp only [none_drop,some_drop,mem_singleton] at m n
  exact congrArg some (Subtype.ext (m.trans n.symm))

include h g in
theorem single (x : V) (low : f {x} ≤ j) : orientation t {x} := by
  by_cases m : x ∈ B
  · obtain ⟨U,p⟩ := g.place_exists {x}
    have sub : U ⊆ {none} := by
      rintro (_|z) n
      · exact mem_singleton_self _
      have eq := mem_singleton.mp ((p.1 z).mp n)
      exact False.elim (mem_compl.mp z.property (by rwa [eq]))
    exact ⟨low,U,p,t.tiny ((card_le_card sub).trans (card_singleton _).le) ((p.order h).trans low)⟩
  have eq : {x}ᶜ ∩ B = B := inter_eq_right.mpr (by
    intro y n
    exact mem_compl.mpr (fun z => m ((mem_singleton.mp z) ▸ n)))
  have p := negative (show f B ≤ f ({x}ᶜ ∩ B) by rw [eq])
  exact ⟨low,_,p,t.tiny (drop_tiny _) ((p.order h).trans low)⟩

include h g a in
theorem not_cover {S T Z : Finset V} (s : orientation t S) (u : orientation t T)
    (z : orientation t Z) (eq : S ∪ T ∪ Z = univ) : False := by
  have one (A C D : Finset V) (l : orientation t A) (m : orientation t C) (r : orientation t D)
      (cover : A ∪ C ∪ D = univ) (hi : f B ≤ f (A ∩ B)) : False := by
    obtain ⟨_,L,p,x⟩ := m
    obtain ⟨_,R,q,y⟩ := r
    apply t.three _ _ _ ((reads h a t l.1 (positive hi)).mp l) x y
    ext i
    cases i with
    | none => simp [mark]
    | some i =>
      have hit : i.val ∈ A ∪ C ∪ D := by rw [cover]; exact mem_univ _
      simpa [mark,p.1,q.1] using hit
  have inc : B ⊆ (S ∩ B) ∪ (T ∩ B) ∪ (Z ∩ B) := by
    rw [← union_inter_distrib_right,← union_inter_distrib_right,eq,univ_inter]
  rcases g _ inter_subset_right _ inter_subset_right _ inter_subset_right inc with l|m|r
  · exact one S T Z s u z eq l
  · exact one T S Z u s z (by rwa [union_comm T S]) m
  · exact one Z S T z s u (by rwa [union_assoc,union_comm]) r

def lift (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
    (t : Tangle (contracted f B) j) : Tangle f j where
  small := orientation t
  low _ m := m.1
  orient S low := by
    obtain ⟨U,p⟩ := g.place_exists S
    rw [reads h a t ((h.symm S).le.trans low) p.flip,reads h a t low p]
    exact t.orient _ ((p.order h).trans low)
  single := single h g t
  three _ _ _ := not_cover h g a t

end Titanic

end Rankwidth
end
