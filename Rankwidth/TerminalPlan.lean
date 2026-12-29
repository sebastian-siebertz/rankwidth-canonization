module

public import Rankwidth.MetricSplit
public import Rankwidth.Subdivision

/-! Composition of the entrance and metric arguments. A terminal
plan ends at suitable sets or at individual atoms, whose tables
are already available. Empty parts require no recursive call. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {f : Finset D → ℕ} {k j n : ℕ} {X Y : Finset D} {w : D → ℕ}

inductive Plan (T : Terminal f k (j+1)) : Finset D → Prop
  | ready {S} (suitable : T.Suitable S) (order : f S ≤ 35*k) : Plan T S
  | atom (x) : Plan T {x}
  | split {S A} (order : f S ≤ 3*k) (left : Plan T (S ∩ A)) (right : Plan T (S \ A)) : Plan T S
  | many {S} {I : Type} [DecidableEq I] (order : f S ≤ 3*k) (color : D → I)
      (cut : Metric.Split T S color (2*k)) : Plan T S

theorem Plan.small {T : Terminal f k (j+1)} {t : Tangle f j} (same : T.small = t.small)
    (h : Connectivity f) (order : f X ≤ 3*k) (bd : j ≤ k) {R : Finset D}
    (sm : t.small R) (rest : Plan T (X \ R)) : Plan T X := by
  apply Plan.split order _ rest
  apply Plan.ready (.inl ⟨R,by rwa [same],inter_subset_right⟩)
  have := t.low _ sm
  have := h.submod X R
  omega

theorem Plan.heavy {T : Terminal f k (j+1)} {t : Tangle f j} (same : T.small = t.small)
    (h : Connectivity f) (order : f X ≤ 3*k)
    (light : Light t X w ((Metric.limit k)^5)) {x : D} (m : x ∈ X)
    (one : f {x} ≤ k) (big : total X w < 6*k*w x) : Plan T X := by
  have no (R) (sm : t.small R) : x ∉ R := by
    intro inR
    have le : w x ≤ total (X ∩ R) w :=
      single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨m,inR⟩)
    obtain ⟨large,kr⟩ := Metric.sizes k
    have cap : 6*k ≤ Metric.limit k ^ 5 := by
      have c : 6 ≤ Metric.limit k ^ 4 :=
        (show 6 ≤ Metric.limit k by omega).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
      rw [pow_succ]
      exact Nat.mul_le_mul c kr
    exact (light R sm).not_ge (big.le.trans (Nat.mul_le_mul cap le))
  apply Plan.split (A := {x}) order
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr m)]
    exact .atom x
  · apply Plan.ready
    · right
      intro A B smA smB sub
      rw [same] at smA smB
      have hit : x ∈ (X \ {x})ᶜ := by simp
      exact (mem_union.mp (sub hit)).elim (no A smA) (no B smB)
    · have := h.posi X {x}
      omega

variable {M : Matrix V V Bit} {a : V → D} {F : Finset D}

def FarLemma (M : Matrix V V Bit) (a : V → D) (k : ℕ) :=
  ∀ L : List (Finset D), 0 < L.length → (∀ S ∈ L, cutRank M (expand a S) ≤ k) →
    Nonempty (Metric.Prediction M a L (Metric.types k))

theorem plan_light (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (moves : ∀ x ∈ F, Movable (cutRank M) (expand a {x})) (inside : Disjoint X F)
    (one : ∀ x ∈ X, cutRank M (expand a {x}) ≤ k)
    (T : Terminal (cutRank M ∘ expand a) k (j+1))
    (t : Tangle (cutRank M ∘ expand a) j) (same : T.small = t.small)
    (light : Light t X w ((Metric.limit k)^5)) (order : cutRank M (expand a X) ≤ 3*k)
    (pos : 0 < k) (mass : 0 < total X w) (far : FarLemma M a k) : Plan T X := by
  by_cases tiny : ∀ x ∈ X, 6*k*w x ≤ total X w
  · rcases Metric.metric_split sym tree surj F passive live moves inside T t same light
      order pos mass tiny far with ball | correction
    · obtain ⟨x,i,_,_,l,r,lo,ro,_,_⟩ := ball
      exact .split order (.ready l lo) (.ready r ro)
    · obtain ⟨p,B,_,split⟩ := correction
      exact .many order _ split
  · push Not at tiny
    obtain ⟨x,m,big⟩ := tiny
    exact Plan.heavy same ((cutRank_connectivity M sym).contract a) order light m (one _ m) big

end Rankwidth
end
