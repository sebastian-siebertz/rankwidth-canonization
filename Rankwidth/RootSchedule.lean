module

public import Rankwidth.Schedule

/-! From the input graph to a linear-size hierarchy with terminal
plans, using the far prediction only on the original vertex set. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M : Matrix V V Bit} {k : ℕ}

theorem expand_id (S : Finset V) : expand id S = S := by ext; simp [mem_expand]

theorem dist_lift (a : V → D) (L : List (Finset D)) (x y : V) :
    Metric.dist (L.map (expand a)) x y = Metric.dist L (a x) (a y) := by
  simp only [Metric.dist,distance_counts,List.filter_map]
  simp [Function.comp_def,mem_expand]

theorem lift_prediction (far : FarLemma M id k) : Predictions M k := by
  intro D _ _ a L ne low
  obtain ⟨p⟩ := far (L.map (expand a)) (by simpa using ne) (by
    intro S m
    obtain ⟨U,u,rfl⟩ := List.mem_map.mp m
    rw [expand_id]; exact low U u)
  refine ⟨⟨p.cls,p.vec,p.read,p.centers.image a,card_image_le.trans p.few,?_,?_⟩⟩
  · intro i e
    obtain ⟨z,m,bd⟩ := p.exceptional i e
    exact ⟨a z,mem_image_of_mem _ m,by simpa [dist_lift] using bd⟩
  · intro i j t e ge
    exact p.correct i j t e (by simpa [dist_lift] using ge)

theorem initial_instance (M : Matrix V V Bit) (pos : 0 < k) :
    Instance (cutRank M) k id univ := by
  refine ⟨Function.surjective_id,by simp,?_,by simp,?_⟩
  · intro x _
    rw [expand_id]
    exact .point x
  · intro x
    rw [expand_id,cutRank]
    apply (rectangle M {x} {x}ᶜ).rank_le_card_height.trans
    simpa using (show 1 ≤ k by omega)

theorem root_schedule {C : Type} (G : Graph V C)
    (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k) (large : 2 ≤ Fintype.card V)
    (far : FarLemma G.edge id k) :
    ∃ n, Schedule G k id univ n ∧ n + 3 ≤ 2 * Fintype.card V := by
  obtain ⟨n,sch,tree⟩ := schedule_exists G tree pos (lift_prediction far)
    (initial_instance G.edge pos) (by simpa using large)
  have := tree.linear
  rw [card_univ] at this
  exact ⟨n,sch,by omega⟩

end Rankwidth
end
