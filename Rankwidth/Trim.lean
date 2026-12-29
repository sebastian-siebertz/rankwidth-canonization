module

public import Rankwidth.Rows

/-! Shorten a partial cut by choosing actual pivot rows and columns. Equality of rank persists under every completion outside the current node. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

abbrev Pair (V : Type) := Finset V × Finset V

def Inside (X : Finset V) (p : Pair V) := p.1 ⊆ X ∧ p.2 ⊆ X

def Same (M : Matrix V V Bit) (X : Finset V) (p q : Pair V) :=
  ∀ R ⊆ Xᶜ, ∀ S ⊆ Xᶜ, (rectangle M (p.1 ∪ R) (p.2 ∪ S)).rank =
    (rectangle M (q.1 ∪ R) (q.2 ∪ S)).rank

theorem Same.internal {p q : Pair V} (h : Same M X p q) :
    (rectangle M p.1 p.2).rank = (rectangle M q.1 q.2).rank := by
  have ok := h ∅ (empty_subset _) ∅ (empty_subset _)
  rw [union_empty,union_empty,union_empty,union_empty] at ok
  exact ok

theorem Same.trans {p q r : Pair V} (h : Same M X p q) (g : Same M X q r) : Same M X p r :=
  fun _ a _ b => (h _ a _ b).trans (g _ a _ b)

theorem Same.swap (sym : ∀ i j, M i j = M j i) {p q : Pair V} (h : Same M X p q) :
    Same M X p.swap q.swap := by
  intro R r S s
  exact (rectangle_swap M _ _ sym).trans ((h S s R r).trans (rectangle_swap M _ _ sym))

theorem shorten (sym : ∀ i j, M i j = M j i) (width : cutRank M X ≤ w)
    (low : (rectangle M A B).rank ≤ b) (sub : A ⊆ X) :
    ∃ U ⊆ A, U.card ≤ b+w ∧ Same M X (A,B) (U,B) := by
  have cap : (rectangle M A (B ∪ Xᶜ)).rank ≤ b + w := by
    rw [rectangle_swap M _ _ sym]
    apply (rows_rank_union M B A Xᶜ).trans
    rw [rectangle_swap M B A sym,rectangle_swap M Xᶜ A sym]
    exact Nat.add_le_add low ((rectangle_mono M sub (Subset.refl _)).trans width)
  obtain ⟨U,u,size,span⟩ := select_rows M A (B ∪ Xᶜ) _ le_rfl
  refine ⟨U,u,size.le.trans cap,?_⟩
  intro R _ S s
  have eq := restrict_rows M A (B ∪ Xᶜ) u span (union_subset_union (Subset.refl B) s)
  have both := Submodule.eq_of_le_of_finrank_le (rows_mono M (B ∪ S) u)
    (by rw [rows_dim,rows_dim,eq])
  change (rectangle M (A ∪ R) (B ∪ S)).rank = (rectangle M (U ∪ R) (B ∪ S)).rank
  rw [← rows_dim,← rows_dim,rows_union,rows_union,both]

structure Short (X : Finset V) (m : ℕ) (p : Pair V) : Prop where
  inside : Inside X p
  left : p.1.card ≤ m
  right : p.2.card ≤ m

theorem trim (sym : ∀ i j, M i j = M j i) (width : cutRank M X ≤ w)
    (p : Pair V) (inside : Inside X p) (low : (rectangle M p.1 p.2).rank ≤ b) :
    ∃ q, Short X (b+w) q ∧ Same M X p q := by
  obtain ⟨U,u,n,h⟩ := shorten sym width low inside.1
  have bound : (rectangle M p.2 U).rank ≤ b := by
    rw [rectangle_swap M _ _ sym]
    exact h.internal.ge.trans low
  obtain ⟨T,t,l,g⟩ := shorten sym width bound inside.2
  exact ⟨(U,T),⟨⟨u.trans inside.1,t.trans inside.2⟩,n,l⟩,h.trans (g.swap sym)⟩

end Rankwidth.CutDP
end
