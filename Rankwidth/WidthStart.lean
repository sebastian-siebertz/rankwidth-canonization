module

public import Rankwidth.InstanceQueries

/-! Reveal one vertex at a time, keeping all other vertices isolated. The current tree remains a certificate at width one larger. Failure on a prefix certifies failure on every larger induced subgraph. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

variable {M : Matrix V V Bit} {k : ℕ}

omit [Fintype V] in
theorem Tree.relax {g : Finset V → ℕ} (t : Tree f k X) (c : ℕ)
    (bound : ∀ S, g S ≤ f S + c) : Tree g (k+c) X := by
  induction t with
  | leaf size low => exact .leaf size ((bound _).trans (Nat.add_le_add_right low _))
  | fork _ _ d low l r => exact .fork l r d ((bound _).trans (Nat.add_le_add_right low _))

theorem induced_mono (M : Matrix V V Bit) (inc : X ⊆ Y)
    (t : Tree (inducedOrder M Y) k univ) : Tree (inducedOrder M X) k univ :=
  t.relax 0 (fun _ => rectangle_mono M (inter_subset_inter inc (Subset.refl _))
    (inter_subset_inter inc (Subset.refl _)))

theorem induced_grow (sym : ∀ i j, M i j = M j i) (x : V)
    (t : Tree (inducedOrder M X) k univ) : Tree (inducedOrder M (insert x X)) (k+1) univ := by
  apply t.relax
  have one (S : Finset V) (m : x ∈ S) :
      inducedOrder M (insert x X) S ≤ inducedOrder M X S + 1 := by
    have rows : insert x X ∩ S = (X ∩ S) ∪ {x} := by ext; simp; grind
    have cols : insert x X ∩ Sᶜ = X ∩ Sᶜ := by ext; simp; grind
    rw [inducedOrder,rows,cols]
    apply (rows_rank_union M _ _ _).trans
    apply Nat.add_le_add_left
    exact (rectangle M {x} _).rank_le_card_height.trans (by simp)
  intro S
  by_cases m : x ∈ S
  · exact one S m
  have le := one Sᶜ (mem_compl.mpr m)
  rwa [(induced_connectivity M _ sym).symm,(induced_connectivity M _ sym).symm] at le

theorem induced_zero (M : Matrix V V Bit) (X : Finset V) : inducedOrder M X ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (rectangle M _ _).rank_le_card_height.trans
  simp

theorem start_empty (M : Matrix V V Bit) (k : ℕ) : Tree (inducedOrder M ∅) k univ := by
  have low (S : Finset V) : inducedOrder M ∅ S ≤ k := by
    apply (rectangle M _ _).rank_le_card_height.trans
    simp
  suffices all : ∀ S, Tree (inducedOrder M ∅) k S from all _
  intro S
  induction S using Finset.induction_on with
  | empty => exact .leaf (by simp) (low _)
  | @insert x S h ih =>
    rw [← singleton_union]
    exact .fork (.leaf (by simp) (low _)) ih (by simpa) (low _)

namespace WidthTest
open Titanic

inductive Try (M : Matrix V V Bit) (k : ℕ) : Finset V → Prop → ℕ → Prop
  | empty : Try M k ∅ True 0
  | fail {X : Finset V} {q : Prop} {n : ℕ} (x : V) (fresh : x ∉ X)
      (prior : Try M k X q n) (no : ¬ q) : Try M k (insert x X) False n
  | grow {X : Finset V} {q answer : Prop} {n m : ℕ} {L : Lists V} (x : V) (fresh : x ∉ X)
      (prior : Try M k X q n) (yes : q) (tree : Tree (inducedOrder M (insert x X)) (k+1) univ)
      (run : Titanic.Plan (k+1) k 0 (inducedOrder M (insert x X)) L answer m) :
      Try M k (insert x X) answer (n+m)

theorem Try.correct (sym : ∀ i j, M i j = M j i) {answer : Prop} {n : ℕ}
    (t : Try M k X answer n) :
    (answer ↔ Tree (inducedOrder M X) k univ) ∧ n ≤ X.card * max 1 (2 * Fintype.card V - 5) := by
  induction t with
  | empty => exact ⟨iff_of_true trivial (start_empty _ _),Nat.zero_le _⟩
  | fail x fresh _ no ih =>
    rw [card_insert_of_notMem fresh,add_mul,one_mul]
    exact ⟨iff_of_false id (fun m => no (ih.1.mpr (induced_mono M (subset_insert ..) m))),
      ih.2.trans (Nat.le_add_right ..)⟩
  | grow x fresh _ _ _ run ih =>
    obtain ⟨_,eq,le⟩ := run.correct (induced_connectivity M _ sym) (induced_zero _ _)
    rw [card_insert_of_notMem fresh,add_mul,one_mul]
    exact ⟨eq,Nat.add_le_add ih.2 le⟩

theorem exists_try (sym : ∀ i j, M i j = M j i) (k : ℕ) (X : Finset V) :
    ∃ answer n, Try M k X answer n := by
  induction X using Finset.induction_on with
  | empty => exact ⟨_,_,.empty⟩
  | @insert x X fresh ih =>
    obtain ⟨q,n,prior⟩ := ih
    by_cases ok : q
    · have tree := induced_grow sym x ((prior.correct sym).1.mp ok)
      obtain ⟨_,_,_,run⟩ := plan_exists (induced_connectivity M _ sym) (induced_zero _ _) tree k 0
      exact ⟨_,_,.grow x fresh prior ok tree run⟩
    exact ⟨_,_,.fail x fresh prior ok⟩

theorem decide_width {C : Type} (G : Graph V C) (pos : 0 < k) :
    ∃ answer n, Try G.edge k univ answer n ∧ (answer ↔ width G ≤ k) ∧
      n ≤ Fintype.card V * max 1 (2 * Fintype.card V - 5) := by
  obtain ⟨q,n,t⟩ := exists_try G.sym k univ
  obtain ⟨eq,le⟩ := t.correct G.sym
  rw [card_univ] at le
  have all : inducedOrder G.edge univ = cutRank G.edge := by
    funext S
    rw [inducedOrder,univ_inter,univ_inter,cutRank]
  rw [all] at eq
  refine ⟨q,n,t,eq.trans ⟨width_le pos,?_⟩,le⟩
  intro l
  have u := (width_spec G).2.relax (g := cutRank G.edge) (k-width G) (fun _ => Nat.le_add_right ..)
  rwa [Nat.add_sub_of_le l] at u

end WidthTest

end Rankwidth
end
