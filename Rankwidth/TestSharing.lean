module

public import Rankwidth.Circuits

/-! The cells partition the atoms even when tests repeat. Compute their tables first, and then charge each order only for the binary operations above them. -/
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

omit [Fintype D] in
theorem cells_sum (U : Finset D) (J : Finset (Finset D)) :
    ∑ S ∈ U.image (cell U J), S.card = U.card := by
  have maps : Set.MapsTo (cell U J) (↑U) (↑(U.image (cell U J))) :=
    fun _ m => mem_image_of_mem _ m
  apply Eq.trans _ (card_eq_sum_card_fiberwise maps).symm
  apply sum_congr rfl
  intro S m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  apply congrArg Finset.card
  ext y
  rw [mem_filter]
  exact ⟨fun h => ⟨cell_sub _ _ _ h,cell_same h⟩,fun h =>
    h.2 ▸ (show y ∈ cell U J y from mem_filter.mpr ⟨h.1,fun _ _ => Iff.rfl⟩)⟩

def overhead (p l : ℕ) := 1+p*(1+l)

omit [Fintype D] [DecidableEq D] in
theorem spread (p l : ℕ) (ne : U.Nonempty) :
    1+p*(1+U.card*l) ≤ U.card*overhead p l := by
  unfold overhead
  have := Nat.mul_le_mul_right (1+p) (card_pos.mpr ne)
  nlinarith

omit [Fintype D] in
theorem all_cost (L : Listings D J) (low : f U ≤ b)
    (safe : ∀ T ∈ J, Safe f U T)
    (ok : ∀ x ∈ U, Circuit enc f b A F (cell U J x) (B (cell U J x)) ((cell U J x).card*r))
    (num : L.orders.card ≤ z) (len : ∀ P ∈ L.orders, P.length ≤ d) :
    Circuit enc f b A F U (allTests enc L B U) (U.card*(r+overhead z d)) := by
  classical
  rcases U.eq_empty_or_nonempty with h|ne
  · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
  let : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
  let C := U.image (cell U J)
  have each (S) (m : S ∈ C) : Circuit enc f b A F S (B S) (S.card*r) := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    exact ok x h
  have body : Circuit enc f b B C U (allTests enc L B U) (U.card*overhead z d) := by
    unfold allTests
    apply (Circuit.best ↥L.orders (fun i => tests enc i.val B U) (U.card*d) low _).relax
    · rw [Fintype.card_coe]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1).trans (spread _ _ ne)
    intro i
    apply Circuit.relax _ (Nat.mul_le_mul_left U.card (len i.val i.property))
    apply test_cost _ low
    · intro T t
      apply safe
      rw [← L.full _ i.property]
      exact List.mem_toFinset.mpr t
    intro x h
    apply Circuit.input
    rw [L.full _ i.property]
    exact mem_image_of_mem _ h
  have c := Circuit.store B C (fun S => S.card*r) each body
  rw [← sum_mul,show ∑ S ∈ C, S.card = U.card from cells_sum _ _,← mul_add] at c
  exact c

end Bank

end Rankwidth
end
