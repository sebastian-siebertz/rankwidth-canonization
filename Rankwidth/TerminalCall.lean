module

public import Rankwidth.TerminalPlan

/-! The only input about the metric construction from outside this
development is the stated far prediction. The weights, stopping
criterion and nonemptiness of the sample are discharged here. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {k p n : ℕ} {X : Finset D} {M : Matrix V V Bit} {a : V → D}

theorem terminal_call (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (passive : Xᶜ.card ≤ 1) (live : ∀ x ∈ X, Active (cutRank M) (expand a {x}))
    (moves : ∀ x ∉ X, Movable (cutRank M) (expand a {x}))
    (one : ∀ x, cutRank M (expand a {x}) ≤ k)
    (T : Terminal (cutRank M ∘ expand a) k p) (height : p ≤ k+1)
    (pos : 0 < k) (ne : X.Nonempty) (cap : X.card ≤ n) (far : FarLemma M a k) :
    T.Suitable X ∨ ∃ j, ∃ eq : p = j+1, Plan (eq ▸ T : Terminal (cutRank M ∘ expand a) k (j+1)) X := by
  classical
  by_cases ok : T.Suitable X
  · exact .inl ok
  obtain ⟨j,rfl,t,same,miss⟩ := T.outside passive ok
  refine .inr ⟨j,rfl,?_⟩
  change Plan T X
  let f := cutRank M ∘ expand a
  have h : Connectivity f := (cutRank_connectivity M sym).contract a
  have bound : j ≤ k := by omega
  have zero : f ∅ = 0 := by
    have eq : expand a ∅ = ∅ := by ext; simp [mem_expand]
    change cutRank M (expand a ∅) = 0
    rw [eq,cutRank]
    simpa using (rectangle M ∅ ∅ᶜ).rank_le_card_height
  have empty : t.small ∅ := t.tiny (by simp) (zero.le.trans (Nat.zero_le _))
  have start : f X ≤ k := by
    rw [← h.symm X]
    rcases Nat.eq_zero_or_pos Xᶜ.card with z | m
    · rw [card_eq_zero.mp z,zero]; exact Nat.zero_le _
    · obtain ⟨x,e⟩ := card_eq_one.mp (show Xᶜ.card = 1 by omega)
      rw [e]; exact one x
  let w := distribution t k n X
  let B := 4^(j+1)
  let E := (Metric.limit k)^5
  let w' := rescale B E k w
  have guarantee := distribution_correct t h empty ne cap bound miss
  have mass : 0 < total X w := guarantee.1.total_pos ne
  obtain ⟨z,o⟩ := winners_live empty X w' (total X w)
  have allow : allowed t z := (mem_filter.mp o).2.1
  obtain ⟨R,third⟩ := optimal_exists empty X (covered z) w' (total X w)
  have yes := enter T same bound pos (B := B) (E := E)
    (pow_pos (by decide : 0 < 4) _) mass guarantee.2.2 o third
  have sub : (X \ z.1) \ z.2 = X \ covered z := by ext; simp [covered]; tauto
  have low : f (X \ covered z) ≤ 3*k := order_after h start allow bound
  apply Plan.small same h (show f X ≤ 3*k by omega) bound allow.1
  have mid : f (X \ z.1) ≤ 3*k := by
    have := h.posi X z.1
    have : f z.1 ≤ j := t.low _ allow.1
    omega
  apply Plan.small same h mid bound allow.2
  rw [sub]
  obtain ⟨positive,alt⟩ := yes
  split at alt
  · apply Plan.small same h low bound third.1
    apply Plan.ready alt
    have := h.posi (X \ covered z) R
    have : f R ≤ j := t.low _ third.1
    change f _ ≤ _
    omega
  · apply plan_light sym tree surj passive (fun x hx => live x (by simpa using hx))
      (fun x hx => moves x (mem_compl.mp hx)) _ (fun x _ => one x) T t same alt low pos positive far
    exact disjoint_left.mpr fun _ m n => mem_compl.mp n (mem_sdiff.mp m).1

end Rankwidth
end
