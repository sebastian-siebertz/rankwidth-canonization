module

public import Rankwidth.DistanceQuery
public import Rankwidth.Trials

/-! Use only the sample size and the separation counts as input to the outside prediction procedure. Its denominator is common to all pairs. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace Metric
open Finset Weight CutDP.Joint Classical
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M : Matrix V V Bit} {a : V → D} {X : Finset D} {w : D → ℕ} {k b : ℕ}
  {P : D → Finset Unit → Prop}


structure DistanceRule (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) where
  predict : Matrix V V Bit → ℕ → (V → V → ℕ) → Matrix V V Bit
  sound : ∀ M, (∀ x y, M x y = M y x) → ∀ L : List (Finset V), 0 < L.length →
    (∀ S ∈ L, cutRank M S ≤ k) → ∃ t : Prediction M id L (types k),
      predict M L.length (distance L) = t.correction
  natural : ∀ M N (e : V ≃ V), (∀ x y, N (e x) (e y) = M x y) →
    ∀ n d r, (∀ x y, r (e x) (e y) = d x y) →
      ∀ x y, predict N n r (e x) (e y) = predict M n d x y

namespace DistanceRule
variable (F : DistanceRule V k)

def rule : FarRule V k where
  matrix M L := F.predict M L.length (distance L)
  sound := F.sound
  natural M N e h L R p := by
    have eq : R.length = L.length := by simpa using p.length_eq
    rw [eq]
    exact F.natural M N e h _ _ _ (distance_map (p := e) p)

def fromCounts (M : Matrix V V Bit) (a : V → D) (n : ℕ) (u : D → D → ℕ) :=
  if 0 < n then F.predict M n (fun x y => u (a x) (a y)) else 0

theorem read (M : Matrix V V Bit) (a : V → D) (L : List (Finset D)) :
    F.rule.onAtoms M a L = F.fromCounts M a L.length (distance L) := by
  have eq : distance (L.map (expand a)) = fun x y => distance L (a x) (a y) := by
    funext x y
    simp [distance_counts,List.filter_map,Function.comp_def,mem_expand]
  simp only [FarRule.onAtoms,rule,List.length_map,eq,fromCounts]

theorem evaluate {C : Type} (G : Graph V C)
    (tree : Tree (cutRank G.edge ∘ expand a) b univ) (X : Finset D) (w : D → ℕ) :
    ∃ (T : Counter V) (R : D → D → Counter V),
      Run G.edge a (tracked (mass X w) (indicator fun _ _ => True)) k b univ T ∧
      (∀ x y, Run G.edge a (tracked (mass X w) (indicator (apart x y))) k b univ (R x y)) ∧
      let n := queryValue T G.edge k (total X w)
      let u := fun x y => queryValue (R x y) G.edge k (total X w) +
        queryValue (R y x) G.edge k (total X w)
      (∀ x y, ball (sample G.edge a X w k) x (distance (sample G.edge a X w k) x y) =
        univ.filter (fun z => u x z ≤ u x y)) ∧
      ∀ Z, Trial.coloring F.rule G a X w Z =
        shade G.edge (F.fromCounts G.edge a n u) a Z := by
  obtain ⟨T,R,run,ok,len,eq⟩ := distances G.sym tree X w k
  refine ⟨T,R,run,ok,?_⟩
  dsimp only
  constructor
  · intro x y
    simp only [ball,eq]
  intro Z
  rw [Trial.coloring,F.read,len,funext (fun x => funext (eq x))]

end DistanceRule

end Metric

end Rankwidth
end
