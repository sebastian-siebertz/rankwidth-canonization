module

public import Rankwidth.SuitableTree
public import Rankwidth.Contractions

/-! Fill every suitable part of a terminal plan with its recursive
tree. Count all the suitable-set calls made for one alternative.
The disjointness of the pieces keeps their total linear. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V C : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {G : Graph V C} {a : V → D} {X Y : Finset D} {k j : ℕ}

inductive TerminalTree (T : Terminal (cutRank G.edge ∘ expand a) k j) :
    Finset D → ℕ → Prop
  | empty : TerminalTree T ∅ 0
  | atom (x) : TerminalTree T {x} 0
  | ready {S n} (tree : SuitableTree T S n) : TerminalTree T S n
  | split {S A l r} (order : cutRank G.edge (expand a S) ≤ 3*k)
      (left : TerminalTree T (S ∩ A) l) (right : TerminalTree T (S \ A) r) :
      TerminalTree T S (l+r)
  | many {S} {I : Type} [DecidableEq I] (order : cutRank G.edge (expand a S) ≤ 3*k)
      (color : D → I) (cut : Metric.Split T S color (2*k)) (n : I → ℕ)
      (sub : ∀ i ∈ S.image color, SuitableTree T (S ∩ expand color {i}) (n i)) :
      TerminalTree T S (∑ i ∈ S.image color, n i)

theorem Instance.initial_order (I : Instance (cutRank G.edge) k a X) :
    cutRank G.edge (expand a X) ≤ k := by
  have eq := ((cutRank_connectivity G.edge G.sym).contract a).symm X
  apply eq.ge.trans
  rcases Nat.eq_zero_or_pos Xᶜ.card with z | m
  · rw [card_eq_zero.mp z,show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    exact (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height.trans (by simp)
  · have := I.passive
    obtain ⟨x,e⟩ := card_eq_one.mp (show Xᶜ.card = 1 by omega)
    rw [e]; exact I.low x

variable (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
  (I : Instance (cutRank G.edge) k a X)
include tree pos I

theorem fill_plan {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
    (plan : Plan T Y) (sub : Y ⊆ X) :
    ∃ n, TerminalTree T Y n ∧ n ≤ 2*Y.card := by
  classical
  have h := cutRank_connectivity G.edge G.sym
  induction plan with
  | @ready S good order =>
    rcases eq_empty_or_nonempty S with rfl | ne
    · exact ⟨0,.empty,by simp⟩
    obtain ⟨n,t,le⟩ := suitable_recursion T tree I.onto (I.moves h)
      (fun x hx => I.active x (sub hx)) pos ne good order
    exact ⟨n,.ready t,by omega⟩
  | atom x => exact ⟨0,.atom x,Nat.zero_le _⟩
  | @split S A order _ _ il ir =>
    obtain ⟨l,u,b⟩ := il (inter_subset_left.trans sub)
    obtain ⟨r,v,c⟩ := ir (sdiff_subset.trans sub)
    have := card_sdiff_add_card_inter S A
    exact ⟨_,.split order u v,by omega⟩
  | @many S J _ order color cut =>
    let part := fun i => S ∩ expand color {i}
    have each (i) (m : i ∈ S.image color) : ∃ n, SuitableTree T (part i) n ∧ n ≤ 2*(part i).card := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      have ne : (part (color x)).Nonempty := ⟨x,mem_inter.mpr ⟨hx,by simp [mem_expand]⟩⟩
      obtain ⟨strict,suitable,low⟩ := cut.children (color x)
      have cap : cutRank G.edge (expand a (part (color x))) ≤ 35*k :=
        low.trans (by omega)
      obtain ⟨n,t,le⟩ := suitable_recursion T tree I.onto (I.moves h)
        (fun z hz => I.active z (sub (strict.1 hz))) pos ne suitable cap
      exact ⟨n,t,(Nat.le_succ n).trans le⟩
    choose! n children using each
    refine ⟨_,.many order color cut n (fun i m => (children i m).1),?_⟩
    apply (sum_le_sum (fun i m => (children i m).2)).trans
    have eq (i) : part i = S.filter (fun x => color x = i) := by ext; simp [part,mem_expand]
    simp only [← mul_sum,eq,sum_card_fiberwise_eq_card_filter]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)

theorem fill_terminal (T : Terminal (cutRank G.edge ∘ expand a) k j)
    (plan : T.Suitable X ∨ ∃ i, ∃ eq : j = i+1,
      Plan (eq ▸ T : Terminal (cutRank G.edge ∘ expand a) k (i+1)) X) :
    ∃ n, TerminalTree T X n ∧ n ≤ 2*X.card := by
  rcases plan with good | ⟨i,rfl,ready⟩
  · rcases eq_empty_or_nonempty X with rfl | ne
    · exact ⟨0,.empty,by simp⟩
    obtain ⟨n,u,le⟩ := suitable_recursion T tree I.onto (I.moves (cutRank_connectivity G.edge G.sym))
      I.active pos ne good (I.initial_order (G := G) |>.trans (by omega))
    exact ⟨n,.ready u,by omega⟩
  · exact fill_plan tree pos I ready (Subset.refl _)

end Rankwidth
end
