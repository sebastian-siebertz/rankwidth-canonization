module

public import Rankwidth.CutRead

/-! Count partial two-colorings with multiplicities. Only rows with internal rank at most the query bound need a valid code. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

structure Batch (V : Type) where
  Index : Type
  ids : Finset Index
  showPair : Index → Pair V
  weight : Index → ℕ

namespace Batch
variable {T U W : Batch V}

def Within (T : Batch V) (X : Finset V) := ∀ i ∈ T.ids, Inside X (T.showPair i)

def score (M : Matrix V V Bit) (R S : Finset V) (j : ℕ) (p : Pair V) :=
  if (rectangle M (p.1 ∪ R) (p.2 ∪ S)).rank = j then 1 else 0

def count (T : Batch V) (M : Matrix V V Bit) (R S : Finset V) (j : ℕ) :=
  ∑ i ∈ T.ids, T.weight i * score M R S j (T.showPair i)

def Agrees (M : Matrix V V Bit) (X : Finset V) (b : ℕ) (T U : Batch V) :=
  ∀ R ⊆ Xᶜ, ∀ S ⊆ Xᶜ, ∀ j ≤ b, T.count M R S j = U.count M R S j

theorem Agrees.trans (h : Agrees M X b T U) (g : Agrees M X b U W) :
    Agrees M X b T W := fun _ r _ s _ l => (h _ r _ s _ l).trans (g _ r _ s _ l)

structure Encode (M : Matrix V V Bit) (X : Finset V) (b w : ℕ) (T : Batch V) where
  val : T.Index → Key M X (b+w)
  pair : T.Index → Pair V
  spec : ∀ i ∈ T.ids, (rectangle M (T.showPair i).1 (T.showPair i).2).rank ≤ b →
    Short X (b+w) (pair i) ∧ Same M X (pair i) (T.showPair i) ∧ Realizes M X (pair i) (val i)

theorem encoding (sym : ∀ i j, M i j = M j i) (width : cutRank M X ≤ w)
    (b : ℕ) (within : T.Within X) : Nonempty (Encode M X b w T) := by
  classical
  have step (i : T.Index) : ∃ q, ∃ c : Key M X (b+w), i ∈ T.ids →
      (rectangle M (T.showPair i).1 (T.showPair i).2).rank ≤ b →
      Short X (b+w) q ∧ Same M X q (T.showPair i) ∧ Realizes M X q c := by
    by_cases h : i ∈ T.ids ∧ (rectangle M (T.showPair i).1 (T.showPair i).2).rank ≤ b
    · obtain ⟨q,sz,same⟩ := trim sym width _ (within i h.1) h.2
      obtain ⟨c,ok⟩ := sz.code M
      exact ⟨q,c,fun _ _ => ⟨sz,fun _ r _ s => (same _ r _ s).symm,ok⟩⟩
    exact ⟨(∅,∅),(fun _ => none,fun _ => none,fun _ _ => 0),
      fun a b => False.elim (h ⟨a,b⟩)⟩
  choose q c good using step
  exact ⟨⟨c,q,good⟩⟩

def low (T : Batch V) (M : Matrix V V Bit) (b : ℕ) :=
  T.ids.filter fun i => (rectangle M (T.showPair i).1 (T.showPair i).2).rank ≤ b

theorem low_count (T : Batch V) (M : Matrix V V Bit) (R S : Finset V) {j : ℕ} (hj : j ≤ b) :
    T.count M R S j = ∑ i ∈ T.low M b, T.weight i * score M R S j (T.showPair i) := by
  unfold count low
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rfl
  next h =>
    have ne : (rectangle M ((T.showPair i).1 ∪ R) ((T.showPair i).2 ∪ S)).rank ≠ j :=
      fun eq => h ((rectangle_mono M subset_union_left subset_union_left).trans (eq.le.trans hj))
    simp [score,ne]

end Batch

end Rankwidth.CutDP
end
