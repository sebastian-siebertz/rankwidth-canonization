module

public import Rankwidth.Scale

/-! A prefix query asks whether an optimum with the prescribed membership bits exists. Charge one initial optimization, each prefix query, and one visit per output. -/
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

open Listing
def Enumerate {α β : Type} [DecidableEq α] [Fintype β]
    (bit : α → β → Prop) (F : Finset α) (r : ℕ) :=
  ∃ t, Walk bit F univ.toList t ∧ t.out.Nodup ∧ (∀ x, x ∈ t.out ↔ x ∈ F) ∧
    r = (1 + t.out.length) + t.calls

theorem enumerate {α β : Type} [DecidableEq α] [Fintype β]
    {bit : α → β → Prop} {F : Finset α}
    (s : Fits k n b) (sz : Fintype.card β ≤ 2*n) (le : F.card ≤ b)
    (ok : Split bit F univ.toList) :
    ∃ r, Enumerate bit F r ∧ r ≤ b^5 := by
  obtain ⟨t,h⟩ := split_walk ok
  have eq : t.out.toFinset = F := by ext; simp [h.exact.2]
  have len : t.out.length ≤ b := by
    rwa [← List.toFinset_card_of_nodup h.exact.1,eq]
  have u := s.size
  have v := s.four
  have q : 1 + t.out.length ≤ b^2 := by nlinarith
  have c := h.total
  rw [length_toList,card_univ] at c
  have m : 2*t.out.length*Fintype.card β ≤ b^3 := by
    calc
      _ ≤ 2*b*(2*b) := Nat.mul_le_mul (Nat.mul_le_mul_left _ len) (sz.trans (by omega))
      _ = b^2*4 := by ring
      _ ≤ _ := by rw [pow_succ b 2]; exact Nat.mul_le_mul_left _ v
  exact ⟨_,⟨t,h,h.exact.1,h.exact.2,rfl⟩,s.plus (s.up q (by decide))
    (c.trans (s.plus (s.line s.large (by decide)) m))⟩

def pairBit (z : Pair D) (p : D × Bool) : Prop :=
  if p.2 then p.1 ∈ z.1 else p.1 ∈ z.2

theorem pair_walk (s : Fits k n b) (sz : Fintype.card D ≤ n)
    {F : Finset (Pair D)} (le : F.card ≤ b) :
    ∃ r, Enumerate pairBit F r ∧ r ≤ b^5 := by
  apply enumerate s (by simp [Fintype.card_prod]; omega) le
  intro u _ v _ h
  apply Prod.ext
  · ext x; simpa [pairBit] using h (x,true) (by simp)
  · ext x; simpa [pairBit] using h (x,false) (by simp)

theorem side_walk (s : Fits k n b) (sz : Fintype.card D ≤ n)
    {F : Finset (Finset D)} (le : F.card ≤ b) :
    ∃ r, Enumerate (fun S x => x ∈ S) F r ∧ r ≤ b^5 := by
  apply enumerate s (by omega) le
  intro U _ V _ h
  ext x
  exact h x (by simp)

end High

end Rankwidth
end
