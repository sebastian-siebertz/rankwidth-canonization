module

public import Rankwidth.PartOrder

/-! The small-ball branch of the metric split. Any indexing of
components gives the same order and suitability guarantees. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D I : Type} [Fintype D] [DecidableEq D] [DecidableEq I]
  {c : D → I} {w : D → ℕ} {X : Finset D} {Y : Finset I} {r : ℕ}

theorem complement_mass (large : 48 ≤ r)
    (small : ∀ t, r^3 * total (X ∩ expand c {t}) w ≤ total X w)
    (big : total X w ≤ 10*r * total (X ∩ expand c Y) w) (u : Option I) :
    2*total X w ≤ r^5 * total (X \ (X ∩ expand (paint c Y) {u})) w := by
  have cap : 20*r ≤ r^5 := by
    have rr : 20 ≤ r^4 := (show 20 ≤ r by omega).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ rr
  have ample : 4 ≤ r^5 := by omega
  cases u with
  | none =>
    have sub : X ∩ expand c Y ⊆ X \ (X ∩ expand (paint c Y) {none}) := by
      intro x hx
      obtain ⟨m,e⟩ := mem_inter.mp hx
      simp [mem_expand,paint,m,mem_expand.mp e]
    apply (Nat.mul_le_mul_left 2 big).trans
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul cap (sum_le_sum_of_subset sub)
  | some t =>
    let A := expand (paint c Y) {some t}
    have sub : A ⊆ expand c {t} := by
      intro x hx
      have e := mem_singleton.mp (mem_expand.mp hx)
      unfold paint at e
      split at e
      · exact mem_expand.mpr (mem_singleton.mpr (Option.some.inj e))
      · contradiction
    have le : 2 * total (X ∩ A) w ≤ total X w :=
      (Nat.mul_le_mul ((show 2 ≤ r by omega).trans
        (Nat.le_self_pow (by decide : 3 ≠ 0) _))
        (sum_le_sum_of_subset (inter_subset_inter (Subset.refl _) sub))).trans (small t)
    have eq := sum_inter_add_sum_sdiff X A w
    change 2*total X w ≤ r^5 * total (X \ (X ∩ A)) w
    rw [show X \ (X ∩ A) = X \ A by ext; simp]
    apply le_trans _ (Nat.mul_le_mul_right _ ample)
    unfold total at *
    omega

variable [Fintype V] [DecidableEq V] [Fintype I] {M : Matrix V V Bit}
  {a : V → D} {L : List (Finset D)} {d k j : ℕ}

structure Split {f : Finset D → ℕ} (T : Terminal f k j) (X : Finset D)
    (color : D → I) (b : ℕ) : Prop where
  unions : ∀ U, f (expand color U) ≤ b
  children : ∀ u, X ∩ expand color {u} ⊂ X ∧
    T.Suitable (X ∩ expand color {u}) ∧ f (X ∩ expand color {u}) ≤ b + 3*k

theorem residual (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (T : Terminal (cutRank M ∘ expand a) k (j+1))
    (t : Tangle (cutRank M ∘ expand a) j) (same : T.small = t.small)
    (light : Light t X w (r^5)) (order : cutRank M (expand a X) ≤ 3*k)
    (mass : 0 < total X w) (large : 1032 ≤ r) (kr : k ≤ r)
    (ne : 0 < L.length) (low : ∀ S ∈ L, cutRank M (expand a S) ≤ k)
    (tiny : ∀ z, r^5 * total (X ∩ ball L z (L.length/32)) w ≤ 2*total X w)
    (p : Prediction M a L d) (size : d*(d+1) = r) (cls : Classes a (M+p.correction) c) :
    ∃ B : Finset V, B.card ≤ 2*k ∧
      Split T X (paint c (selected p.correction a c B)) (2*k) := by
  have small (i : I) : r^3 * total (X ∩ expand c {i}) w ≤ total X w := by
    apply component_small p sym ne low size large kr tiny
    intro x hx y hy
    exact cls.path _ _ ((mem_singleton.mp (mem_expand.mp hx)).trans
      (mem_singleton.mp (mem_expand.mp hy)).symm)
  obtain ⟨B,bd,big⟩ := selected_mass sym p.symmetric tree surj F passive live cls
    small mass (by omega) kr (p.rank_bound.trans size.le)
  refine ⟨B,bd,part_order sym cls bd,?_⟩
  intro u
  have away := complement_mass (by omega) small big u
  refine ⟨⟨inter_subset_left,?_⟩,suitable_mass T same light away,?_⟩
  · intro sub
    rw [sdiff_eq_empty_iff_subset.mpr sub] at away
    simp [total] at away
    exact mass.ne' (sum_eq_zero away)
  · have step := ((cutRank_connectivity M sym).contract a).submod X
      (expand (paint c (selected p.correction a c B)) {u})
    have bound := part_order sym cls bd {u}
    simp only [Function.comp_apply]
    omega

end Rankwidth.Metric
end
