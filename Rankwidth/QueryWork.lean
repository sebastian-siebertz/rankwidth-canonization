module

public import Rankwidth.JointDP

/-! Count the raw rows and ordered pairs of rows in a direct grouping implementation. Empty branches can be removed before running the recurrence. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {D : Type} [DecidableEq D] [DecidableEq I] {a : V → D} {L H : Finset D}
  {cost : D → Finset I → K}

def rows (I : Type) [Fintype I] (b w : ℕ) := 2^((10*(b+w)^2+1)*Fintype.card I)

def scanRows (n : ℕ) := 1 + n + n*n

inductive Work (M : Matrix V V Bit) (a : V → D) (cost : D → Finset I → K) (b w : ℕ) :
    Finset D → Bag I V K → ℕ → Prop
  | leaf {L : Finset D} (small : L.card ≤ 1) (width : cutRank M (expand a L) ≤ w)
      (e : Encode M (expand a L) b w (raw a cost L)) :
      Work M a cost b w L e.group (scanRows (raw a cost L).ids.card)
  | node {L H : Finset D} {T U : Bag I V K} {s z : ℕ}
      (left : Work M a cost b w L T s) (right : Work M a cost b w H U z)
      (d : Disjoint L H) (width : cutRank M (expand a (L ∪ H)) ≤ w)
      (e : Encode M (expand a (L ∪ H)) b w (join T U)) :
      Work M a cost b w (L ∪ H) e.group (s + z + scanRows (join T U).ids.card)

theorem Work.run {T : Bag I V K} {s : ℕ} (h : Work M a cost b w L T s) : Run M a cost b w L T := by
  induction h with
  | leaf l t e => exact .leaf l t e
  | node _ _ d u e l r => exact .node l r d u e

theorem work_exists (sym : ∀ i j, M i j = M j i) (cost : D → Finset I → K) (b : ℕ)
    (tree : Tree (cutRank M ∘ expand a) w L) :
    ∃ T n, Work M a cost b w L T n ∧ n ≤ (2*L.card-1+if L = ∅ then 1 else 0)*scanRows (rows I b w) := by
  have monotone : Monotone scanRows := by
    intro i j le
    unfold scanRows
    gcongr
  induction tree with
  | @leaf L small width =>
    obtain ⟨e⟩ := encoding sym width b (raw_within a cost L)
    refine ⟨_,_,.leaf small width e,?_⟩
    have le : (raw a cost L).ids.card ≤ rows I b w := by
      apply (raw_size _ _ small).trans
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    apply (monotone le).trans
    apply Nat.le_mul_of_pos_left
    split
    · omega
    next ne =>
      have := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
      omega
  | @fork L H _ _ d width l r =>
    by_cases x : L = ∅
    · rwa [x,empty_union]
    by_cases y : H = ∅
    · rwa [y,union_empty]
    obtain ⟨T,s,tl,p⟩ := l
    obtain ⟨U,z,ur,q⟩ := r
    have inside := tl.run.within.join ur.run.within
    rw [← Batch.spread_union] at inside
    obtain ⟨e⟩ := encoding sym width b inside
    refine ⟨_,_,.node tl ur d width e,?_⟩
    have le : (join T U).ids.card ≤ rows I b w := (tl.run.work ur.run).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have eq : L ∪ H ≠ ∅ := by simp [x]
    have a1 := card_pos.mpr (ne_empty_iff_nonempty.mp x)
    have a2 := card_pos.mpr (ne_empty_iff_nonempty.mp y)
    simp only [ite_eq_right x,ite_eq_right y,ite_eq_right eq,add_zero] at p q ⊢
    rw [card_union_of_disjoint d,show 2*(L.card+H.card)-1 =
      (2*L.card-1)+(2*H.card-1)+1 by omega,add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add p q) (monotone le)

end Joint

end Rankwidth.CutDP
end
