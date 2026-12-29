module

public import Rankwidth.TestSharing

/-! Use the cell tables once per repair level. A trace uses the intersection with its current cell. Safety bounds both the original and the traced ranks. -/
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

def Sizes (f : Finset D → ℕ) (b : ℕ) (l : ∀ S, Listings D (m S)) (z d : ℕ) :=
  ∀ S, f S ≤ b → (l S).orders.card ≤ z ∧ ∀ P ∈ (l S).orders, P.length ≤ d

omit [Fintype D] in
theorem marker_sizes (G : Graph V C) (a : V → D) (b : ℕ) :
    Sizes (cutRank G.edge ∘ expand a) b (MarkerOrder.family G a) (2^(b^2)) (2^(2*b^2+b)) := by
  intro S h
  change cutRank G.edge (expand a S) ≤ b at h
  constructor
  · exact (MarkerOrder.lists_bound rfl).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _))
  intro P hit
  obtain ⟨i,rfl⟩ := (MarkerOrder.mem_lists _).mp hit
  exact (MarkerOrder.sequence_size i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) h))

omit [Fintype D] in
theorem cell_trace (sub : U ⊆ S) (J : Finset (Finset D)) (x : D) :
    cell U J x = U ∩ cell S J x := by
  ext y
  simp only [cell,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

omit [Fintype D] in
theorem repairs_cost (sizes : Sizes f b l z d) (safe : Repairs f p X m)
    (K : Finset D → Bank G a) (t : ℕ) (sub : U ⊆ S) (inc : S ⊆ X)
    (low : f U ≤ b) (bd : f S ≤ b)
    (ok : ∀ x ∈ U, let P := repair f p m x t S
      Circuit enc f b A F (U ∩ P) (K P (U ∩ P)) ((U ∩ P).card*r)) :
    Circuit enc f b A F U (repairs enc f p l K t S U) (U.card*(r+t*overhead z d)) := by
  induction t generalizing S U with
  | zero =>
    rcases U.eq_empty_or_nonempty with h|⟨x,h⟩
    · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
    have v := ok x h
    simp only [repair] at v
    rw [inter_eq_left.mpr sub] at v
    simpa [repairs] using v
  | succ t ih =>
    rw [repairs]
    by_cases large : p < f S
    swap
    · rw [ite_eq_right large]
      rcases U.eq_empty_or_nonempty with h|⟨x,h⟩
      · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
      have v := ok x h
      dsimp only at v
      rw [repair,ite_eq_right large] at v
      rw [inter_eq_left.mpr sub] at v
      exact v.relax (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    rw [ite_eq_left large,Nat.succ_mul,← add_assoc]
    have h := (safe S inc large).1
    have sm : ∀ T ∈ m S, Safe f U T := fun T m Y y => h T m Y (y.trans sub)
    apply all_cost _ low sm _ (sizes S bd).1 (sizes S bd).2
    intro x hit
    have u := (cell_shrink (F := ∅) x sm).2.trans low
    have v := (cell_shrink (F := ∅) x h).2.trans bd
    rw [cell_trace sub] at u ⊢
    rw [follow_at (cell S (m S)) (repairs enc f p l K t) (U := U ∩ cell S (m S) x) (x := x) (mem_inter.mpr ⟨hit,mem_filter.mpr ⟨sub hit,fun _ _ => Iff.rfl⟩⟩)
      (fun _ m => cell_same (mem_inter.mp m).2)]
    apply ih inter_subset_right ((cell_sub ..).trans inc) u v
    intro y hy
    obtain ⟨yU,yS⟩ := mem_inter.mp hy
    have g := ok y yU
    dsimp only at g
    rw [repair,ite_eq_left large,cell_same yS] at g
    dsimp only
    rw [inter_assoc,inter_eq_right.mpr (repair_part ..)]
    exact g

end Bank

end Rankwidth
end
