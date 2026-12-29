module

public import Rankwidth.Tangles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Section 7.1. Clear the common denominator of all the rational
weights. The threshold is m / (sum of all weights). -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] {F : Finset (Finset V)}

inductive Shrinks (F : Finset (Finset V)) : ℕ → Finset V → Prop
  | start {A} : A ∈ F → Shrinks F 0 A
  | next {A B d} : Shrinks F d A → B ∈ F → ¬ A ⊆ B → Shrinks F (d+1) (A ∩ B)

theorem shrink_fiber (x : V) {A : Finset V} {d : ℕ}
    (h : Shrinks (F.filter (x ∈ ·)) d A) : Shrinks F d A ∧ x ∈ A := by
  induction h with
  | start s => exact ⟨.start (mem_filter.mp s).1,(mem_filter.mp s).2⟩
  | next _ b ne ih => exact ⟨.next ih.1 (mem_filter.mp b).1 ne,
      mem_inter.mpr ⟨ih.2,(mem_filter.mp b).2⟩⟩

variable [Fintype V]

theorem packing (w : V → ℕ) {m : ℕ} (total : m ≤ ∑ x, w x)
    (sep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → m ≤ ∑ x ∈ A \ B, w x)
    (d : ℕ) (depth : ∀ i A, Shrinks F i A → i ≤ d) :
    F.card * m^d ≤ (∑ x, w x)^d := by
  classical
  induction d generalizing F with
  | zero =>
    simp only [pow_zero,mul_one]
    by_contra! h
    obtain ⟨A,a,B,b,ne⟩ := one_lt_card.mp h
    have l : A ⊆ B := by
      by_contra z
      exact Nat.not_succ_le_zero _ (depth _ _ (.next (.start a) b z))
    have r : B ⊆ A := by
      by_contra z
      exact Nat.not_succ_le_zero _ (depth _ _ (.next (.start b) a z))
    exact ne (Subset.antisymm l r)
  | succ d ih =>
    by_cases small : F.card ≤ 1
    · exact (Nat.mul_le_mul_right _ small).trans (by rw [one_mul]; exact Nat.pow_le_pow_left total _)
    let T := univ.filter (fun x => ∃ A ∈ F, x ∉ A)
    have col (x) (hx : x ∈ T) :
        (F.filter (x ∈ ·)).card * m^d ≤ (∑ z, w z)^d := by
      obtain ⟨A,a,no⟩ := (mem_filter.mp hx).2
      apply ih (fun B b C c => sep B (mem_filter.mp b).1 C (mem_filter.mp c).1)
      intro i B chain
      obtain ⟨ch,inB⟩ := shrink_fiber x chain
      exact Nat.le_of_succ_le_succ (depth _ _ (.next ch a (fun h => no (h inB))))
    have row (A) (a : A ∈ F) : m ≤ ∑ x ∈ T, if x ∈ A then w x else 0 := by
      obtain ⟨B,b,ne⟩ := exists_mem_ne (lt_of_not_ge small) A
      rw [← sum_filter]
      apply (sep A a B b ne.symm).trans
      apply sum_le_sum_of_subset
      intro x hx
      obtain ⟨l,r⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,B,b,r⟩,l⟩
    have both := sum_le_sum row
    rw [sum_const,nsmul_eq_mul,sum_comm] at both
    calc
      F.card * m^(d+1) = F.card * m * m^d := by rw [pow_succ', mul_assoc]
      _ ≤ (∑ x ∈ T, ∑ A ∈ F, if x ∈ A then w x else 0) * m^d :=
        Nat.mul_le_mul_right _ both
      _ ≤ (∑ x ∈ T, w x) * (∑ z, w z)^d := by
        rw [sum_mul,sum_mul]
        apply sum_le_sum
        intro x hx
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (w x),mul_assoc]
        exact Nat.mul_le_mul_left _ (col x hx)
      _ ≤ (∑ z, w z)^(d+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (subset_univ _))

/-- The order bounds the length of strict intersection chains for the
maximal small sides in a single order class. -/
theorem penalty_depth {f : Finset V → ℕ} {j i : ℕ} (h : Connectivity f)
    (t : Tangle f j) (good : ∀ A ∈ F, t.small A ∧ f A = i)
    (maxi : ∀ A ∈ F, ∀ B, A ⊂ B → t.small B → i < f B)
    {d : ℕ} {A : Finset V} (chain : Shrinks F d A) :
    t.small A ∧ f A + d ≤ i := by
  induction chain with
  | start a => exact ⟨(good _ a).1, (good _ a).2.le⟩
  | @next A B d _ b strict prev =>
    obtain ⟨sb,eq⟩ := good B b
    have le := t.low B sb
    have up : i < f (A ∪ B) := by
      by_contra! low
      have sub : B ⊂ A ∪ B := ⟨subset_union_right, fun bad =>
        strict (subset_union_left.trans bad)⟩
      exact (not_lt.mpr low) (maxi B b _ sub
        (t.cover prev.1 sb (by omega) (Subset.refl _)))
    have := h.submod A B
    have := prev.2
    exact ⟨t.down sb (by omega) inter_subset_right,by omega⟩

/-- It suffices that replacing a side by a low subset loses at most
the removed mass after accounting for the saved penalty. -/
theorem penalty_packing {f : Finset V → ℕ} {j i m : ℕ} (h : Connectivity f)
    (t : Tangle f j) (good : ∀ A ∈ F, t.small A ∧ f A = i)
    (maxi : ∀ A ∈ F, ∀ B, A ⊂ B → t.small B → i < f B)
    (w : V → ℕ) (total : m ≤ ∑ x, w x)
    (saving : ∀ A ∈ F, ∀ B ⊆ A, t.small B →
      m*i ≤ (∑ x ∈ A \ B, w x) + m * f B) :
    F.card * m^i ≤ (∑ x, w x)^i := by
  apply packing w total
  · intro A a B b ne
    have notsub : ¬ A ⊆ B := by
      intro sub
      have := maxi A a B (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (good B b).1
      exact (not_lt.mpr (good B b).2.le) this
    obtain ⟨smaller,less⟩ := penalty_depth h t good maxi
      (Shrinks.next (Shrinks.start a) b notsub)
    have lost := saving A a _ inter_subset_left smaller
    have eq : A \ (A ∩ B) = A \ B := by ext; simp
    rw [eq] at lost
    have q := Nat.mul_le_mul_left m less
    rw [Nat.mul_add,Nat.mul_one] at q
    omega
  · intro d A chain
    exact (Nat.le_add_left _ _).trans (penalty_depth h t good maxi chain).2

end Rankwidth
