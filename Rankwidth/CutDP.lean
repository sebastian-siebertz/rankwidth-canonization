module

public import Rankwidth.CutColor

/-! A complete bottom-up count for one cut on a supplied tree. Each leaf inspects at most two rows and each fork combines pairs of occupied keys. Every choice of valid pivots gives the same answer. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Batch
variable {D : Type} [DecidableEq D] {a : V → D} {L H : Finset D}

variable {T U : Batch V}

inductive Run (M : Matrix V V Bit) (a : V → D) (b w : ℕ) : Finset D → Batch V → Prop
  | leaf {L : Finset D} (small : L.card ≤ 1) (width : cutRank M (expand a L) ≤ w)
      (e : Encode M (expand a L) b w (raw a L)) : Run M a b w L e.group
  | node {L H : Finset D} {T U : Batch V} (left : Run M a b w L T) (right : Run M a b w H U)
      (d : Disjoint L H) (width : cutRank M (expand a (L ∪ H)) ≤ w)
      (e : Encode M (expand a (L ∪ H)) b w (T.join U)) : Run M a b w (L ∪ H) e.group

theorem Run.size (run : Run M a b w L T) : T.ids.card ≤ 2^(5*(b+w)^2) := by
  cases run with
  | leaf _ width e | node _ _ _ width e => exact e.size width

theorem Run.work (l : Run M a b w L T) (r : Run M a b w H U) :
    (T.join U).ids.card ≤ 2^(10*(b+w)^2) := by
  rw [join_size]
  apply (Nat.mul_le_mul l.size r.size).trans
  rw [← pow_add,show 5*(b+w)^2+5*(b+w)^2 = 10*(b+w)^2 by ring]

theorem Run.within (run : Run M a b w L T) : T.Within (expand a L) := by
  cases run with
  | leaf _ _ e | node _ _ _ _ e => exact e.within

theorem run_exists (sym : ∀ i j, M i j = M j i) (b : ℕ)
    (tree : Tree (cutRank M ∘ expand a) w L) : ∃ T, Run M a b w L T := by
  induction tree with
  | @leaf L small width =>
    obtain ⟨e⟩ := encoding sym width b (raw_within a L)
    exact ⟨_,.leaf small width e⟩
  | @fork L H _ _ d width l r =>
    obtain ⟨T,tl⟩ := l
    obtain ⟨U,ur⟩ := r
    have inside := tl.within.join ur.within
    rw [← spread_union] at inside
    obtain ⟨e⟩ := encoding sym width b inside
    exact ⟨_,.node tl ur d width e⟩

theorem Run.correct (sym : ∀ i j, M i j = M j i) (run : Run M a b w L T) :
    Agrees M (expand a L) b T (raw a L) := by
  induction run with
  | leaf _ _ e => exact e.correct sym
  | node tl _ d _ e l r =>
    apply (e.correct sym).trans
    apply Agrees.trans _ (raw_join M a d b)
    rw [spread_union]
    exact Agrees.join (spread_disjoint a d) tl.within (raw_within _ _) l r

variable [Fintype D]

theorem Run.answer (sym : ∀ i j, M i j = M j i) (run : Run M a b w univ T)
    {j : ℕ} (hj : j ≤ b) :
    T.count M ∅ ∅ j = (univ.filter fun A => cutRank M (expand a A) = j).card := by
  rw [run.correct sym ∅ (empty_subset _) ∅ (empty_subset _) j hj]
  have all : (univ : Finset D).powerset = univ := by ext; simp
  simp only [count,raw,all,one_mul]
  have ct : (univ.filter fun A => cutRank M (expand a A) = j).card =
      ∑ A : Finset D, if cutRank M (expand a A) = j then 1 else 0 := by simp
  rw [ct]
  apply sum_congr rfl
  intro A _
  have eq : expand a (univ \ A) = (expand a A)ᶜ := by ext; simp [mem_expand]
  rw [score,union_empty,union_empty,eq,cutRank]

omit [Fintype D] in
theorem Run.count_bound (sym : ∀ i j, M i j = M j i) (run : Run M a b w L T)
    (r : R ⊆ (expand a L)ᶜ) (s : S ⊆ (expand a L)ᶜ) {j : ℕ} (hj : j ≤ b) :
    T.count M R S j ≤ 2^L.card := by
  rw [run.correct sym R r S s j hj]
  simp only [count,raw,one_mul]
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simp
  · intros; unfold score; split <;> decide

end Batch

end Rankwidth.CutDP
end
