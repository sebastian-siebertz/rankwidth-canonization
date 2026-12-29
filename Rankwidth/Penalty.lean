module

public import Rankwidth.Packing
public import Mathlib.Data.Fintype.Prod

/-! Section 7.1. We minimize the uncovered integer mass plus the
penalties. For the one-side problem U is fixed. For the pair problem
U is the other side, which may depend on the solution. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ} {j : ℕ}

def missing (X : Finset V) (w : V → ℕ) (S : Finset V) := ∑ x ∈ X \ S, w x
def loss (X : Finset V) (w : V → ℕ) (m : ℕ) (f : Finset V → ℕ) (U A : Finset V) :=
  missing X w (U ∪ A) + m * f A

def Optimal (t : Tangle f j) (X : Finset V) (w : V → ℕ) (m : ℕ) (U A : Finset V) :=
  t.small A ∧ ∀ B, t.small B →
    loss X w m f U A ≤ loss X w m f U B ∧
    (loss X w m f U B ≤ loss X w m f U A → B.card ≤ A.card)

variable {t : Tangle f j} {X A B U : Finset V} {w : V → ℕ} {m L : ℕ}

theorem Optimal.strict (o : Optimal t X w m U A) (s : A ⊂ B) (small : t.small B) :
    f A < f B := by
  by_contra! h
  have le : missing X w (U ∪ B) ≤ missing X w (U ∪ A) :=
    sum_le_sum_of_subset (sdiff_subset_sdiff (Subset.refl _) (union_subset_union (Subset.refl _) s.1))
  have tie := (o.2 B small).2 (Nat.add_le_add le (Nat.mul_le_mul_left m h))
  exact (card_lt_card s).not_ge tie

theorem Optimal.saving (o : Optimal t X w m U A) (s : B ⊆ A) (small : t.small B) :
    m*f A ≤ (∑ x ∈ A \ B, w x) + m*f B := by
  have sub : X \ (U ∪ A) ⊆ X \ (U ∪ B) :=
    sdiff_subset_sdiff (Subset.refl _) (union_subset_union (Subset.refl _) s)
  have diff : (X \ (U ∪ B)) \ (X \ (U ∪ A)) ⊆ A \ B := by
    intro x h
    simp only [mem_sdiff,mem_union] at *
    tauto
  have eq := sum_sdiff (f := w) sub
  have le := sum_le_sum_of_subset (f := w) diff
  have opt := (o.2 _ small).1
  unfold loss missing at opt
  omega

theorem position_bound (h : Connectivity f) (pos : 0 < m) (total : m ≤ ∑ x, w x)
    (cap : ∑ x, w x ≤ L*m) (F : Finset (Finset V))
    (ok : ∀ A ∈ F, ∃ U, Optimal t X w m U A) :
    F.card ≤ (j+1)*L^j := by
  classical
  let P (i : ℕ) := F.filter fun A => f A = i
  have cover : F ⊆ (range (j+1)).biUnion P := by
    intro A a
    obtain ⟨_,u⟩ := ok A a
    exact mem_biUnion.mpr ⟨f A,mem_range.mpr (Nat.lt_succ_of_le (t.low A u.1)),mem_filter.mpr ⟨a,rfl⟩⟩
  have bound (i) (hi : i ∈ range (j+1)) : (P i).card ≤ L^j := by
    have le : (P i).card * m^i ≤ (∑ x, w x)^i := by
      apply penalty_packing h t _ _ w total
      · intro A a B s sm
        obtain ⟨m,e⟩ := mem_filter.mp a
        obtain ⟨_,o⟩ := ok _ m
        rw [← e]
        exact o.saving s sm
      · intro A a
        obtain ⟨m,e⟩ := mem_filter.mp a
        obtain ⟨_,o⟩ := ok _ m
        exact ⟨o.1,e⟩
      · intro A a B s sm
        obtain ⟨m,e⟩ := mem_filter.mp a
        obtain ⟨_,o⟩ := ok _ m
        rw [← e]
        exact o.strict s sm
    have p : 0 < L := by
      by_contra! x
      rw [Nat.eq_zero_of_le_zero x,zero_mul] at cap
      omega
    have q := le.trans (Nat.pow_le_pow_left cap i)
    rw [mul_pow] at q
    exact (Nat.le_of_mul_le_mul_right q (Nat.pow_pos pos)).trans
      (Nat.pow_le_pow_right p (Nat.le_of_lt_succ (mem_range.mp hi)))
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum bound

abbrev Pair (V : Type) := Finset V × Finset V
def covered (z : Pair V) := z.1 ∪ z.2
def charge (X : Finset V) (w : V → ℕ) (m : ℕ) (f : Finset V → ℕ) (z : Pair V) :=
  missing X w (covered z) + m * (f z.1 + f z.2)
def weightSize (z : Pair V) := z.1.card + z.2.card
def allowed (t : Tangle f j) (z : Pair V) := t.small z.1 ∧ t.small z.2

def winners (t : Tangle f j) (X : Finset V) (w : V → ℕ) (m : ℕ) : Finset (Pair V) := by
  classical
  exact univ.filter fun z : Pair V => allowed t z ∧ ∀ y, allowed t y →
    charge X w m f z ≤ charge X w m f y ∧
    (charge X w m f y ≤ charge X w m f z → weightSize y ≤ weightSize z)

theorem winners_live (empty : t.small ∅) (X : Finset V) (w : V → ℕ) (m : ℕ) :
    (winners t X w m).Nonempty := by
  classical
  let F := univ.filter (allowed t)
  have any : F.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,empty,empty⟩⟩
  let c := charge X w m f
  obtain ⟨y,a,low⟩ := F.exists_min_image c any
  obtain ⟨z,r,hi⟩ := (F.filter fun x => c x = c y).exists_max_image weightSize
    ⟨y,mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨b,e⟩ := mem_filter.mp r
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2,?_⟩⟩
  intro u h
  have v : u ∈ F := mem_filter.mpr ⟨mem_univ _,h⟩
  exact ⟨e.trans_le (low u v),fun le => hi u
    (mem_filter.mpr ⟨v,le_antisymm (le.trans_eq e) (low u v)⟩)⟩

theorem slots {z : Pair V} (good : z ∈ winners t X w m) :
    Optimal t X w m z.2 z.1 ∧ Optimal t X w m z.1 z.2 := by
  classical
  obtain ⟨_,⟨a,b⟩,best⟩ := mem_filter.mp good
  constructor
  · refine ⟨a,?_⟩
    intro B h
    have q := best (B,z.2) ⟨h,b⟩
    simp only [charge,covered,weightSize,Nat.mul_add,← Nat.add_assoc] at q
    unfold loss
    rw [union_comm z.2 z.1,union_comm z.2 B]
    omega
  · refine ⟨b,?_⟩
    intro B h
    have q := best (z.1,B) ⟨a,h⟩
    simp only [charge,covered,weightSize,Nat.mul_add] at q
    unfold loss
    omega

theorem winners_bound (t : Tangle f j) (X : Finset V) (h : Connectivity f) (pos : 0 < m)
    (total : m ≤ ∑ x, w x) (cap : ∑ x, w x ≤ L*m) :
    (winners t X w m).card ≤ ((j+1)*L^j)^2 := by
  let F := winners t X w m
  have l := position_bound (t := t) (X := X) h pos total cap (F.image Prod.fst) (by
    intro A a; obtain ⟨z,m,rfl⟩ := mem_image.mp a; exact ⟨_,(slots m).1⟩)
  have r := position_bound (t := t) (X := X) h pos total cap (F.image Prod.snd) (by
    intro A a; obtain ⟨z,m,rfl⟩ := mem_image.mp a; exact ⟨_,(slots m).2⟩)
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z m =>
    mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩
  apply (card_le_card sub).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul l r

end Rankwidth.Weight
end
