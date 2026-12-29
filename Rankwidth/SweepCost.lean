module

public import Rankwidth.RepairCost

/-! In the first sweep the trace is the whole current part. In later sweeps the trace is settled, so ordinary tests cannot cut it again. Each repair contributes additively to the cost. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

variable {m : Families D} {l : ∀ S, Listings D (m S)} {p : ℕ}

def stepCost (b z d : ℕ) := 1 + b*overhead z d

omit [Fintype D] in
theorem side_trace (sub : U ⊆ S) (T : Finset D) (x : D) :
    side U T x = U ∩ side S T x := by
  ext y
  simp only [side_spec,mem_inter]
  exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem trace_bound (h : Connectivity f) (T : Finset D) (x : D) (hit : x ∈ U)
    (low : f U ≤ b) (bd : f S ≤ p) (le : p + f T ≤ b)
    (mode : U = S ∨ U ⊆ T ∨ Disjoint U T) :
    f (side S T x) ≤ b ∧ f (side U T x) ≤ b := by
  have one : f (side S T x) ≤ b := by
    have := h.submod S T
    have := h.posi S T
    rcases side_shape S T x with e|e <;> rw [e] <;> omega
  refine ⟨one,?_⟩
  rcases mode with rfl|sub|dis
  · exact one
  · rwa [side,ite_eq_left (sub hit),inter_eq_left.mpr sub]
  rw [side,ite_eq_right (disjoint_left.mp dis hit),sdiff_eq_self_of_disjoint dis]
  exact low

theorem run_cost (sizes : Sizes f b l z d) (safe : Repairs f p X m)
    (h : Connectivity f) (L : List (Finset D)) (sub : U ⊆ S) (inc : S ⊆ X)
    {g : ℕ} (low : f U ≤ b) (bd : f S ≤ g) (level : p ≤ g)
    (bounds : ∀ T ∈ L, g + f T ≤ b)
    (mode : U = S ∨ Settled L.toFinset U)
    (ok : ∀ x ∈ U, let P := U ∩ sweep f p m x L S
      Circuit enc f b A F P (B P) (P.card*r)) :
    Circuit enc f b A F U (run enc f p l B L S U) (U.card*(r+L.length*stepCost b z d)) := by
  induction L generalizing U S with
  | nil =>
    rcases U.eq_empty_or_nonempty with h|⟨x,h⟩
    · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
    have v := ok x h
    dsimp only at v
    rw [sweep,inter_eq_left.mpr sub] at v
    simpa [run] using v
  | cons T L ih =>
    rw [run,List.length_cons,Nat.succ_mul,← add_assoc,stepCost,
      show ∀ a c : ℕ, a + (1+c) = 1 + (a+c) by intros; omega]
    apply divide_cost low
    intro x hit
    let P := side S T x
    have into : P ⊆ S := fun _ h => ((side_spec ..).mp h).1
    have sides := trace_bound h T x hit low bd (bounds T (by simp))
      (mode.imp_right (fun v => v T (by simp)))
    rw [side_trace sub] at sides ⊢
    rw [follow_at (side S T) _ (U := U ∩ P) (x := x)
      (mem_inter.mpr ⟨hit,(side_spec ..).mpr ⟨sub hit,Iff.rfl⟩⟩)
      (fun _ m => side_same (mem_inter.mp m).2)]
    apply Circuit.relax _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ sides.1) _))
    apply repairs_cost sizes safe _ _ inter_subset_right (into.trans inc) sides.2 sides.1
    intro y hy
    obtain ⟨yU,yP⟩ := mem_inter.mp hy
    let R := repair f p m y (f P) P
    have data := repair_leaf (F := ∅) safe (f P) (into.trans inc) le_rfl yP
    have tr : f (U ∩ R) ≤ b := by
      have g := data.2.2.1.trace (S := U ∩ P) (by intro Z m; simp at m)
        inter_subset_right ⟨y,mem_inter.mpr ⟨hy,data.1⟩⟩
      rw [inter_assoc,inter_eq_right.mpr data.2.1] at g
      exact g.trans sides.2
    dsimp only
    rw [inter_assoc,inter_eq_right.mpr (repair_part ..)]
    apply ih inter_subset_right (data.2.1.trans (into.trans inc)) tr (data.2.2.2.1.trans level)
      (fun Z m => bounds Z (List.mem_cons_of_mem _ m))
    · rcases mode with rfl|v
      · exact .inl (inter_eq_right.mpr (data.2.1.trans into))
      exact .inr (fun Z m => (v.mono inter_subset_left) Z (by simp [m]))
    intro u hu
    obtain ⟨uU,uR⟩ := mem_inter.mp hu
    have g := ok u uU
    dsimp only at g
    have eq := repair_same uR
    unfold P at eq
    rw [sweep,side_same (data.2.1 uR)] at g
    dsimp only at g
    rw [eq] at g
    dsimp only
    rw [inter_assoc,inter_eq_right.mpr (sweep_part ..)]
    exact g

end Bank

end Rankwidth
end
