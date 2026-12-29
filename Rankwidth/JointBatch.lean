module

public import Rankwidth.CutDP

/-! Count a tuple of simultaneous cuts. Coefficients in a commutative semiring support both counting and weighted sums of products of local scores. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

abbrev State (I V : Type) := I → Pair V

def Fits (X : Finset V) (p : State I V) := ∀ t, Inside X (p t)
def glue (p q : State I V) : State I V :=
  fun i => ((p i).1 ∪ (q i).1,(p i).2 ∪ (q i).2)

def orders (M : Matrix V V Bit) (p : State I V) (i : I) := (rectangle M (p i).1 (p i).2).rank

def test (M : Matrix V V Bit) (p r : State I V) (j : I → ℕ) (u : K) : K :=
  if orders M (glue p r) = j then u else 0

structure Bag (I V K : Type) where
  Index : Type
  ids : Finset Index
  states : Index → State I V
  weight : Index → K

variable {T U W Z : Bag I V K} {j : I → ℕ}

def Within (T : Bag I V K) (X : Finset V) := ∀ i ∈ T.ids, Fits X (T.states i)

def count (T : Bag I V K) (M : Matrix V V Bit) (r : State I V) (j : I → ℕ) :=
  ∑ i ∈ T.ids, test M (T.states i) r j (T.weight i)

def Agrees (M : Matrix V V Bit) (X : Finset V) (b : ℕ) (T U : Bag I V K) :=
  ∀ r, Fits Xᶜ r → ∀ j, (∀ t, j t ≤ b) → count T M r j = count U M r j

theorem Agrees.trans (h : Agrees M X b T U) (g : Agrees M X b U W) :
    Agrees M X b T W := fun _ a _ l => (h _ a _ l).trans (g _ a _ l)

structure Encode (M : Matrix V V Bit) (X : Finset V) (b w : ℕ) (T : Bag I V K) where
  val : T.Index → I → Key M X (b+w)
  pair : T.Index → State I V
  spec : ∀ i ∈ T.ids, (∀ t, orders M (T.states i) t ≤ b) → ∀ t,
    Short X (b+w) (pair i t) ∧ Same M X (pair i t) (T.states i t) ∧ Realizes M X (pair i t) (val i t)

omit [CommSemiring K] in
theorem encoding (sym : ∀ i j, M i j = M j i) (width : cutRank M X ≤ w)
    (b : ℕ) (within : Within T X) : Nonempty (Encode M X b w T) := by
  classical
  have step (i : T.Index) (t : I) : ∃ q, ∃ c : Key M X (b+w), i ∈ T.ids →
      (∀ s, orders M (T.states i) s ≤ b) →
      Short X (b+w) q ∧ Same M X q (T.states i t) ∧ Realizes M X q c := by
    by_cases h : i ∈ T.ids ∧ (∀ s, orders M (T.states i) s ≤ b)
    · obtain ⟨q,sz,same⟩ := trim sym width _ (within i h.1 t) (h.2 t)
      obtain ⟨c,ok⟩ := sz.code M
      exact ⟨q,c,fun _ _ => ⟨sz,fun _ r _ s => (same _ r _ s).symm,ok⟩⟩
    exact ⟨(∅,∅),(fun _ => none,fun _ => none,fun _ _ => 0),
      fun a b => False.elim (h ⟨a,b⟩)⟩
  choose q c good using step
  exact ⟨⟨c,q,fun i h l t => good i t h l⟩⟩

def low (T : Bag I V K) (M : Matrix V V Bit) (b : ℕ) :=
  T.ids.filter fun i => ∀ t, orders M (T.states i) t ≤ b

theorem low_count (T : Bag I V K) (M : Matrix V V Bit) (r : State I V) (hj : ∀ t, j t ≤ b) :
    count T M r j = ∑ i ∈ low T M b, test M (T.states i) r j (T.weight i) := by
  unfold count low
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rfl
  next h =>
    apply ite_eq_right
    intro eq
    apply h
    intro t
    apply (rectangle_mono M subset_union_left subset_union_left).trans
    exact (congrFun eq t).le.trans (hj t)

end Joint

end Rankwidth.CutDP
end
