module

public import Rankwidth.TrialsMap

/-! The optimization and metric arguments produce an admissible
trial using the prescribed correction matrix. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {R : Terminal (cutRank H.edge ∘ expand b) k (j+1)} {w : D → ℕ} {u : E → ℕ}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {s : Tangle (cutRank H.edge ∘ expand b) j}

theorem light_pass (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (sub : Y ⊆ X) (pos : 0 < k) (mass : 0 < total Y w)
    (order : cutRank G.edge (expand a Y) ≤ 3*k)
    (light : Light t Y w ((limit k)^5)) (z : Pair D) :
    ∃ v, Pass F T t X Y w z v := by
  classical
  by_cases tiny : ∀ x ∈ Y, 6*k*w x ≤ total Y w
  · have inside : Disjoint Y Xᶜ := disjoint_left.mpr fun _ m n => mem_compl.mp n (sub m)
    have split := metric_split_for G.sym tree I.onto Xᶜ I.passive
      (fun x hx => I.active x (by simpa using hx)) (fun x hx => I.outside x (mem_compl.mp hx))
      inside T t same light order pos mass tiny
      (fun L P => F.onAtoms G.edge a L = P) (F.onAtoms_sound G.sym)
    rcases split with ⟨x,i,_,_,left,right,l,r,_⟩ | ⟨q,eq,B,bd,cut⟩
    · obtain ⟨y,e⟩ := ball_threshold (sample G.edge a Y w k) x i
      exact ⟨.inl _,.inr (.inr ⟨x,y,e⟩),.inr ⟨left,l⟩,.inr ⟨right,r⟩⟩
    · have ne : (expand a Y).Nonempty := by
        obtain ⟨x,hx⟩ : Y.Nonempty := by
          by_contra! h
          simp [h,total] at mass
        obtain ⟨v,rfl⟩ := I.onto x
        exact ⟨v,mem_expand.mpr hx⟩
      refine ⟨.inr B,?_⟩
      simp only [Pass,coloring,eq]
      refine ⟨bd,⟨ne,cut.input⟩,fun i _ => .inr ⟨(cut.children i).2.1,?_⟩⟩
      exact (cut.children i).2.2.trans (by omega)
  push Not at tiny
  obtain ⟨x,m,big⟩ := tiny
  have no (R) (sm : t.small R) : x ∉ R := by
    intro inR
    have le : w x ≤ total (Y ∩ R) w :=
      single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨m,inR⟩)
    obtain ⟨large,kr⟩ := Rankwidth.Metric.sizes k
    have cap : 6*k ≤ Rankwidth.Metric.limit k ^ 5 := by
      have c : 6 ≤ Metric.limit k ^ 4 :=
        (show 6 ≤ Metric.limit k by omega).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
      rw [pow_succ]
      exact Nat.mul_le_mul c kr
    exact (light R sm).not_ge (big.le.trans (Nat.mul_le_mul cap le))
  refine ⟨.inl {x},.inr (.inl ⟨x,m,rfl⟩),.inl ?_,.inr ⟨.inr ?_,?_⟩⟩
  · exact (card_le_card inter_subset_right).trans (card_singleton x).le
  · intro A B smA smB cover
    rw [same] at smA smB
    exact (mem_union.mp (cover (show x ∈ (Y \ {x})ᶜ by simp))).elim (no A smA) (no B smB)
  · have l := ((cutRank_connectivity G.edge G.sym).contract a).posi Y {x}
    simp only [Function.comp_apply] at l ⊢
    have := I.low x
    omega

theorem valid_exists (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) (same : T.small = t.small)
    (pos : 0 < k) (ne : X.Nonempty) (bound : j ≤ k) (miss : ¬ T.Suitable X) :
    ∃ v, Valid F T t X (distribution t k X.card X) v := by
  classical
  let f := cutRank G.edge ∘ expand a
  have h : Connectivity f := (cutRank_connectivity G.edge G.sym).contract a
  have zero : f ∅ = 0 := by
    change cutRank G.edge (expand a ∅) = 0
    rw [show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    simpa using (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height
  have empty : t.small ∅ := t.tiny (by simp) (zero.le.trans (Nat.zero_le _))
  have start : f X ≤ k := I.initial_order
  have uncovered : ∀ U W, t.small U → t.small W → ¬ X ⊆ U ∪ W := by
    obtain ⟨i,e,r,eq,m⟩ := T.outside I.passive miss
    have ij : i = j := by omega
    subst i
    rw [← same,eq]
    exact m
  let w := distribution t k X.card X
  let w' := scaled k j w
  have guarantee := distribution_correct t h empty ne (le_refl X.card) bound uncovered
  have mass : 0 < total X w := guarantee.1.total_pos ne
  obtain ⟨z,o⟩ := winners_live empty X w' (total X w)
  have allow : allowed t z := (mem_filter.mp o).2.1
  obtain ⟨U,third⟩ := optimal_exists empty X (covered z) w' (total X w)
  have yes := enter T same bound pos (B := 4^(j+1)) (E := (limit k)^5)
    (pow_pos (by decide : 0 < 4) _) mass guarantee.2.2 o third
  have low : f (X \ covered z) ≤ 3*k := order_after h start allow bound
  have mid : f (X \ z.1) ≤ 3*k := by
    have := h.posi X z.1
    have : f z.1 ≤ j := t.low _ allow.1
    omega
  have part (Y Z : Finset D) (cap : f Y ≤ 3*k) (small : t.small Z) : Ready T (Y ∩ Z) := by
    have := h.submod Y Z
    have : f Z ≤ j := t.low _ small
    exact .inr ⟨.inl ⟨Z,by rwa [same],inter_subset_right⟩,show f _ ≤ _ by omega⟩
  suffices ∃ v, Pass F T t X (X \ covered z) w z v by
    obtain ⟨v,m⟩ := this
    exact ⟨(z,v),o,part _ _ (by omega) allow.1,part _ _ mid allow.2,m⟩
  obtain ⟨positive,alt⟩ := yes
  split at alt
  · refine ⟨.inl U,.inl third,part _ _ low third.1,.inr ⟨alt,?_⟩⟩
    have := h.posi (X \ covered z) U
    have : f U ≤ j := t.low _ third.1
    change f _ ≤ _
    omega
  · exact light_pass F tree I same sdiff_subset pos positive low alt z

end Trial
end Rankwidth
end
