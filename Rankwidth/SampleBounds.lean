module

public import Rankwidth.RowChoices
public import Rankwidth.TrialsLive

/-! The correction on a metric sample has few distinct rows. The span test automatically certifies the cut bound on every union of colors. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
variable (F : FarRule V k) (G : Graph V C) (a : V → D) (Y : Finset D) (w : D → ℕ)

def matrix := F.onAtoms G.edge a (sample G.edge a Y w k)

omit [DecidableEq V] in
theorem row_bound {I : Type} [Fintype I] (P : Matrix V V Bit) (row : I → V → Bit)
    (code : V → I) (same : ∀ i, row (code i) = P i) :
    (different P).card ≤ Fintype.card I := by
  have sub : different P ⊆ univ.image row := by
    intro r m
    obtain ⟨x,_,eq⟩ := mem_image.mp m
    exact mem_image.mpr ⟨code x,mem_univ _,(same x).trans eq⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_univ.le))

theorem sample_bounds :
    let P := matrix F G a Y w
    (∀ i j, P i j = P j i) ∧ (different P).card ≤ limit k := by
  let L := sample G.edge a Y w k
  change (∀ i j, F.onAtoms G.edge a L i j = F.onAtoms G.edge a L j i) ∧
    (different (F.onAtoms G.edge a L)).card ≤ limit k
  by_cases ne : 0 < L.length
  · have low (U) (m : U ∈ L) : cutRank G.edge (expand a U) ≤ k := by
      simp only [L,sample,mem_toList,mem_filter] at m
      exact m.2.1
    obtain ⟨p,h⟩ := F.onAtoms_sound G.sym L ne low
    rw [h]
    refine ⟨p.symmetric,?_⟩
    let row (z : Fin (types k) × Option (Fin (types k))) (i : V) := p.atPair z (p.code i)
    simpa [limit] using row_bound p.correction row p.code (fun _ => rfl)
  · rw [FarRule.onAtoms,ite_eq_right ne]
    refine ⟨fun _ _ => rfl,?_⟩
    have le : (different (0 : Matrix V V Bit)).card ≤ 1 := by
      apply card_le_one.mpr
      intro r m s n
      unfold different at m n
      obtain ⟨_,_,rfl⟩ := mem_image.mp m
      obtain ⟨_,_,rfl⟩ := mem_image.mp n
      rfl
    exact le.trans ((by decide : 1 ≤ 1032).trans (Metric.sizes k).1)

def rowSets := subsets (reps (matrix F G a Y w)) (2*k)

theorem rowSets_bound : (rowSets F G a Y w).card ≤ (limit k + 1)^(2*k) := by
  apply (subsets_bound _ _).trans
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply card_image_le.trans
  simpa using (sample_bounds F G a Y w).2

theorem join_of_rows {B : Finset V} (bd : B.card ≤ 2*k) (ne : (expand a Y).Nonempty) :
    Bank.CanJoin G a Y (coloring F G a Y w B) (2*k) := by
  refine ⟨ne,?_⟩
  let c := coloring F G a Y w B
  intro U
  have eq : expand (fun x : ↥(expand a Y) => c (a x)) U =
      expand (fun x : ↥(expand a Y) => a x) (expand c U) := by ext; simp [mem_expand]
  rw [eq]
  have sym (x y) : (G.edge + matrix F G a Y w) x y = (G.edge + matrix F G a Y w) y x := by
    rw [Matrix.add_apply,Matrix.add_apply,G.sym x y,(sample_bounds F G a Y w).1 x y]
  exact (atom_input _).trans (part_order G.sym (classes sym) bd U)

end Trial

end Rankwidth
end
