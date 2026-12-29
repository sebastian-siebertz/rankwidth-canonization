module

public import Rankwidth.JointColor
public import Rankwidth.AtomTree

/-! Run the simultaneous cut query on the atom tree of any instance. The answer is the requested sum of products at every vector of final orders. -/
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

variable {T U W Z : Bag I V K} {j : I → ℕ}

inductive Run (M : Matrix V V Bit) (a : V → D) (cost : D → Finset I → K) (b w : ℕ) :
    Finset D → Bag I V K → Prop
  | leaf {L : Finset D} (small : L.card ≤ 1) (width : cutRank M (expand a L) ≤ w)
      (e : Encode M (expand a L) b w (raw a cost L)) : Run M a cost b w L e.group
  | node {L H : Finset D} {T U : Bag I V K}
      (left : Run M a cost b w L T) (right : Run M a cost b w H U)
      (d : Disjoint L H) (width : cutRank M (expand a (L ∪ H)) ≤ w)
      (e : Encode M (expand a (L ∪ H)) b w (join T U)) : Run M a cost b w (L ∪ H) e.group

theorem Run.size (run : Run M a cost b w L T) :
    T.ids.card ≤ 2^(5*(b+w)^2*Fintype.card I) := by
  cases run with
  | leaf _ _ e | node _ _ _ _ e => exact e.size (by assumption)

theorem Run.work (l : Run M a cost b w L T) (r : Run M a cost b w H U) :
    (join T U).ids.card ≤ 2^(10*(b+w)^2*Fintype.card I) := by
  rw [join_size]
  apply (Nat.mul_le_mul l.size r.size).trans
  rw [← pow_add]
  exact le_of_eq (congrArg (fun z : ℕ => 2^z) (by ring))

theorem Run.within (run : Run M a cost b w L T) : Within T (expand a L) := by
  cases run with
  | leaf _ _ e | node _ _ _ _ e => exact e.within

theorem run_exists (sym : ∀ i j, M i j = M j i) (cost : D → Finset I → K) (b : ℕ)
    (tree : Tree (cutRank M ∘ expand a) w L) : ∃ T, Run M a cost b w L T := by
  induction tree with
  | @leaf L small width =>
    obtain ⟨e⟩ := encoding sym width b (raw_within a cost L)
    exact ⟨_,.leaf small width e⟩
  | @fork L H _ _ d width l r =>
    obtain ⟨T,tl⟩ := l
    obtain ⟨U,ur⟩ := r
    have inside := tl.within.join ur.within
    rw [← Batch.spread_union] at inside
    obtain ⟨e⟩ := encoding sym width b inside
    exact ⟨_,.node tl ur d width e⟩

theorem Run.correct (sym : ∀ i j, M i j = M j i) (run : Run M a cost b w L T) :
    Agrees M (expand a L) b T (raw a cost L) := by
  induction run with
  | leaf _ _ e => exact e.correct sym
  | node tl _ d _ e l r =>
    apply (e.correct sym).trans
    apply Agrees.trans _ (raw_join M a cost d b)
    rw [Batch.spread_union]
    exact Agrees.join (Batch.spread_disjoint a d) tl.within (raw_within _ _ _) l r

variable [Fintype D]

def answer (M : Matrix V V Bit) (a : V → D) (cost : D → Finset I → K) (j : I → ℕ) :=
  ∑ U : I → Finset D, if (fun t => cutRank M (expand a (U t))) = j then
    ∏ x, cost x (pattern U x) else 0

def blank (I V : Type) : State I V := fun _ => (∅,∅)

theorem Run.answer_eq (sym : ∀ i j, M i j = M j i) (run : Run M a cost b w univ T)
    (hj : ∀ t, j t ≤ b) : count T M (blank I V) j = answer M a cost j := by
  rw [run.correct sym _ (fun _ => ⟨empty_subset _,empty_subset _⟩) j hj]
  have all : choices I (univ : Finset D) = univ := by ext; simp [choice_iff]
  simp only [count,raw,all,answer]
  apply sum_congr rfl
  intro U _
  have eq : orders M (glue (fun t => (expand a (U t),expand a (univ \ U t))) (blank I V)) =
      (fun t => cutRank M (expand a (U t))) := by
    funext t
    change (rectangle M (expand a (U t) ∪ ∅) (expand a (univ \ U t) ∪ ∅)).rank = _
    rw [union_empty,union_empty,show expand a (univ \ U t) = (expand a (U t))ᶜ by ext; simp [mem_expand]]
    rfl
  rw [test,eq]

theorem query {C : Type} {G : Graph V C} {S : Finset D} {k : ℕ}
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (inst : Instance (cutRank G.edge) k a S) (cost : D → Finset I → K) (b : ℕ) :
    ∃ T, Run G.edge a cost b (4*k) univ T ∧ T.ids.card ≤ 2^(5*(b+4*k)^2*Fintype.card I) ∧
      ∀ j, (∀ t, j t ≤ b) → count T G.edge (blank I V) j = answer G.edge a cost j := by
  obtain ⟨T,run⟩ := run_exists G.sym cost b (atom_branch tree pos inst)
  exact ⟨T,run,run.size,fun _ hj => run.answer_eq G.sym hj⟩

end Joint

end Rankwidth.CutDP
end
