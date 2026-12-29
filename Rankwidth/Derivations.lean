module

public import Rankwidth.Branches

/-! A derivation starts with low subsets of prescribed sides. Charge each node for its order first and its cardinality second. In a cheapest derivation covering a fixed target the children always partition their parent. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

def chargeNode (f : Finset V → ℕ) (X : Finset V) := f X * (Fintype.card V + 1) + X.card

inductive Derivation (f : Finset V → ℕ) (j : ℕ) (P : Finset V → Prop) : Finset V → ℕ → Prop
  | leaf {S U : Finset V} (base : P U) (sub : S ⊆ U) (low : f S ≤ j) :
      Derivation f j P S (chargeNode f S)
  | node {L R S : Finset V} {l r : ℕ} (left : Derivation f j P L l)
      (right : Derivation f j P R r) (sub : S ⊆ L ∪ R) (low : f S ≤ j) :
      Derivation f j P S (chargeNode f S + l + r)

inductive ExactTree (f : Finset V → ℕ) (j : ℕ) (P : Finset V → Prop) : Finset V → Prop
  | leaf {S U : Finset V} (base : P U) (sub : S ⊆ U) (low : f S ≤ j) : ExactTree f j P S
  | node {L R : Finset V} (left : ExactTree f j P L) (right : ExactTree f j P R)
      (d : Disjoint L R) (low : f (L ∪ R) ≤ j) : ExactTree f j P (L ∪ R)

namespace Derivation
variable {P : Finset V → Prop} {n : ℕ}

theorem order (t : Derivation f j P X n) : f X ≤ j := by cases t <;> assumption

omit [DecidableEq V] in
theorem cheaper (low : f Y < f X) : chargeNode f Y < chargeNode f X := by
  have cmp := Nat.mul_le_mul_right (Fintype.card V + 1) (show f Y + 1 ≤ f X from low)
  unfold chargeNode
  rw [Nat.add_mul,one_mul] at cmp
  have := card_le_univ Y
  omega

theorem shrink (t : Derivation f j P X n) (sub : Y ⊂ X) (low : f Y ≤ f X) :
    ∃ m < n, Derivation f j P Y m := by
  have less : chargeNode f Y < chargeNode f X :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ low) (card_lt_card sub)
  cases t with
  | leaf base inc cap => exact ⟨_,less,.leaf base (sub.1.trans inc) (low.trans cap)⟩
  | node l r inc cap =>
    exact ⟨_,Nat.add_lt_add_right (Nat.add_lt_add_right less _) _,.node l r (sub.1.trans inc) (low.trans cap)⟩

def Minimal (f : Finset V → ℕ) (j : ℕ) (P : Finset V → Prop) (X : Finset V) (n : ℕ) :=
  ∀ Y m, X ⊆ Y → Derivation f j P Y m → n ≤ m

theorem exact_of_minimal (h : Connectivity f) (t : Derivation f j P X n)
    (best : Minimal f j P X n) : ExactTree f j P X := by
  induction t with
  | leaf base sub low => exact .leaf base sub low
  | @node L R S l r lt rt sub low ih jh =>
    have stableL {U : Finset V} (inc : S ⊆ U ∪ R) {m} (t : Derivation f j P U m) : l ≤ m := by
      have := best S _ (Subset.refl _) (.node t rt inc low)
      omega
    have stableR {U : Finset V} (inc : S ⊆ L ∪ U) {m} (t : Derivation f j P U m) : r ≤ m := by
      have := best S _ (Subset.refl _) (.node lt t inc low)
      omega
    have upper (Y) (left : S ⊆ Y) (right : Y ⊆ L ∪ R) : f S ≤ f Y := by
      by_contra! less
      have := best Y _ left (.node lt rt right (less.le.trans low))
      have := cheaper less
      omega
    have dl : Disjoint L R := by
      by_contra m
      obtain ⟨x,a,b⟩ := not_disjoint_iff.mp m
      have diff := h.posi L R
      by_cases good : f (L \ R) ≤ f L
      · obtain ⟨s,v,t⟩ := lt.shrink
          ⟨sdiff_subset,fun e => (mem_sdiff.mp (e a)).2 b⟩ good
        exact v.not_ge (stableL (by grind) t)
      obtain ⟨s,v,t⟩ := rt.shrink (Y := R \ L)
        ⟨sdiff_subset,fun e => (mem_sdiff.mp (e b)).2 a⟩ (by omega)
      exact v.not_ge (stableR (by grind) t)
    have insideL : L ⊆ S := by
      by_contra bad
      have := upper (S ∪ L) subset_union_left (union_subset sub subset_union_left)
      have := h.submod S L
      obtain ⟨m,v,t⟩ := lt.shrink (Y := S ∩ L)
        ⟨inter_subset_right,fun i => bad (i.trans inter_subset_left)⟩ (by omega)
      exact v.not_ge (stableL (by grind) t)
    have insideR : R ⊆ S := by
      by_contra bad
      have := upper (S ∪ R) subset_union_left (union_subset sub subset_union_right)
      have := h.submod S R
      obtain ⟨m,v,t⟩ := rt.shrink (Y := S ∩ R)
        ⟨inter_subset_right,fun i => bad (i.trans inter_subset_left)⟩ (by omega)
      exact v.not_ge (stableR (by grind) t)
    have eq := Subset.antisymm sub (union_subset insideL insideR)
    rw [eq]
    exact .node (ih (fun _ _ i => stableL (sub.trans (union_subset_union i (Subset.refl _)))))
      (jh (fun _ _ i => stableR (sub.trans (union_subset_union (Subset.refl _) i)))) dl (eq ▸ low)

theorem exact_superset (h : Connectivity f) (t : Derivation f j P X n) :
    ∃ Y, X ⊆ Y ∧ ExactTree f j P Y := by
  classical
  have existsCost : ∃ m, ∃ Y, X ⊆ Y ∧ Derivation f j P Y m := ⟨n,X,Subset.refl _,t⟩
  obtain ⟨Y,sub,run⟩ := Nat.find_spec existsCost
  exact ⟨Y,sub,run.exact_of_minimal h (fun Z _ i r => Nat.find_min' existsCost ⟨Z,sub.trans i,r⟩)⟩

end Derivation

end Rankwidth
end
