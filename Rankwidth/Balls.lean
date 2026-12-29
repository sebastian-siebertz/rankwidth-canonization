module

public import Rankwidth.Cuts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A discrete proof of (9), without integrals. Orient each cut away
from the chosen center. Membership counts are distances multiplied
by the number of cuts. Insert one side into a nested chain at a time. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ}

def level (c : V → ℕ) (i : ℕ) := univ.filter (fun v => i < c v)

def addSide (c : V → ℕ) (S : Finset V) (x : V) := c x + if x ∈ S then 1 else 0

def carry (c : V → ℕ) (S : Finset V) (i : ℕ) := S.filter (fun x => i ≤ c x)

theorem level_step (c : V → ℕ) (S : Finset V) (i : ℕ) :
    level (addSide c S) i = level c i ∪ carry c S i ∧
    carry c S (i+1) = level c i ∩ carry c S i := by
  constructor
  · ext v
    rw [level, mem_filter,mem_union,level,mem_filter,carry,mem_filter]
    by_cases h : v ∈ S <;> simp [addSide,h]; omega
  · ext v
    by_cases h : v ∈ S <;> simp [level,carry,h]; omega

theorem uncross (h : Connectivity f) (c : V → ℕ) (S : Finset V) (n : ℕ) :
    (∑ i ∈ range n, f (level (addSide c S) i)) + f (carry c S n) ≤
    (∑ i ∈ range n, f (level c i)) + f S := by
  induction n with
  | zero => simp [carry]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ, (level_step c S n).1, (level_step c S n).2]
    have := h.submod (level c n) (carry c S n)
    omega

def counts : List (Finset V) → V → ℕ
  | [] => fun _ => 0
  | S :: L => addSide (counts L) S

omit [Fintype V] in
theorem counts_le (L : List (Finset V)) (x : V) : counts L x ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons S L ih => simp only [counts,addSide,List.length_cons]; split <;> omega

/-- Sorting by repeated submodularity cannot increase total order.
The input may contain repeated cuts. -/
theorem sum_levels (h : Connectivity f) (L : List (Finset V)) :
    (∑ i ∈ range L.length, f (level (counts L) i)) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons S L ih =>
    have step := uncross h (counts L) S (L.length+1)
    have old : level (counts L) L.length = ∅ := by
      ext v; simp [level,counts_le L v]
    have last : carry (counts L) S (L.length+1) = ∅ := by
      ext v; have := counts_le L v
      simp only [carry,mem_filter,notMem_empty,iff_false]
      omega
    rw [last, sum_range_succ (f := fun i => f (level (counts L) i)), old] at step
    simp only [List.length_cons,counts,List.map_cons,List.sum_cons]
    omega

/-- Count cuts separating a vertex from x by first complementing every
side containing x. The result is independent of the input orientations. -/
def away (x : V) (S : Finset V) := if x ∈ S then Sᶜ else S

def distance (L : List (Finset V)) (x : V) := counts (L.map (away x))

def ball (L : List (Finset V)) (x : V) (i : ℕ) :=
  univ.filter fun y => distance L x y ≤ i

theorem distance_counts (L : List (Finset V)) (x y : V) :
    distance L x y = (L.filter (fun S => decide (¬ (x ∈ S ↔ y ∈ S)))).length := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    unfold distance at *
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
      simp [away,counts,addSide,a,b,ih]

theorem sum_balls (h : Connectivity f) (L : List (Finset V)) (x : V) :
    (∑ i ∈ range L.length, f (ball L x i)) ≤ (L.map f).sum := by
  have eq (i) : ball L x i = (level (counts (L.map (away x))) i)ᶜ := by
    ext v
    rw [ball,mem_filter,mem_compl,level,mem_filter]
    simp [distance]
  have same : f ∘ away x = f := by
    funext S; unfold Function.comp away; split
    · exact h.symm _
    · rfl
  simp only [eq,h.symm]
  simpa only [List.length_map,List.map_map,same] using sum_levels h (L.map (away x))

/-- A radius in a given nonempty interval of thresholds has low order. -/
theorem cheap_ball (h : Connectivity f) (L : List (Finset V)) (x : V)
    (I : Finset ℕ) (inside : I ⊆ range L.length) (nonempty : I.Nonempty) :
    ∃ i ∈ I, I.card * f (ball L x i) ≤ (L.map f).sum := by
  obtain ⟨i,hi,low⟩ := I.exists_min_image (fun j => f (ball L x j)) nonempty
  have small := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at small
  exact ⟨i,hi,small.trans ((sum_le_sum_of_subset inside).trans (sum_balls h L x))⟩

end Rankwidth
