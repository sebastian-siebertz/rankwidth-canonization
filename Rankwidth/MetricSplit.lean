module

public import Rankwidth.FairCuts
public import Rankwidth.Residual

/-! The two distance cases in one theorem. The list of balanced
cuts specifies the metric, independently of any counting algorithm.
The far prediction is the interface to the external lemma. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset Weight
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {M Q : Matrix V V Bit} {a : V → D} {X : Finset D} {w : D → ℕ} {k j : ℕ}

open Classical in
def components (a : V → D) (Q : Matrix V V Bit) (x : D) : Finset D :=
  univ.filter (Relation.ReflTransGen (Link a Q) x)

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem classes (sym : ∀ i j, Q i j = Q j i) : Classes a Q (components a Q) := by
  classical
  constructor
  · intro i j nz
    have e : Link a Q (a i) (a j) := ⟨i,j,rfl,rfl,nz⟩
    have r : Link a Q (a j) (a i) := ⟨j,i,rfl,rfl,by rwa [sym]⟩
    ext x
    simp only [components,mem_filter,mem_univ,true_and]
    exact ⟨fun p => (Relation.ReflTransGen.single r).trans p,
      fun p => (Relation.ReflTransGen.single e).trans p⟩
  · intro x y eq
    have m : y ∈ components a Q x := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_univ _,.refl⟩
    exact (mem_filter.mp m).2

def types (k : ℕ) := 2^(256*(2*k+2))
def limit (k : ℕ) := types k * (types k + 1)

theorem sizes (k : ℕ) : 1032 ≤ limit k ∧ k ≤ limit k := by
  have large : 1032 ≤ types k := (by decide : 1032 ≤ 2^11).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have small : k ≤ types k := (Nat.lt_two_pow_self (n := k)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have le : types k ≤ limit k := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨large.trans le,small.trans le⟩

open Classical in
def sample (M : Matrix V V Bit) (a : V → D) (X : Finset D) (w : D → ℕ) (k : ℕ) :=
  (univ.filter fun S => cutRank M (expand a S) ≤ k ∧ Fair X w S).toList

theorem metric_split_for (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (moves : ∀ x ∈ F, Movable (cutRank M) (expand a {x})) (inside : Disjoint X F)
    (T : Terminal (cutRank M ∘ expand a) k (j+1))
    (t : Tangle (cutRank M ∘ expand a) j) (same : T.small = t.small)
    (light : Light t X w ((limit k)^5)) (order : cutRank M (expand a X) ≤ 3*k)
    (pos : 0 < k) (mass : 0 < total X w) (tiny : ∀ x ∈ X, 6*k*w x ≤ total X w)
    (Good : List (Finset D) → Matrix V V Bit → Prop)
    (predict : ∀ L : List (Finset D), 0 < L.length →
      (∀ S ∈ L, cutRank M (expand a S) ≤ k) → ∃ p : Prediction M a L (types k), Good L p.correction) :
    let L := sample M a X w k
    (∃ x i, L.length/32 ≤ i ∧ 16*i ≤ L.length ∧
      let S := ball L x i
      T.Suitable (X ∩ S) ∧ T.Suitable (X \ S) ∧ cutRank M (expand a (X ∩ S)) ≤ 35*k ∧
        cutRank M (expand a (X \ S)) ≤ 35*k ∧ (X ∩ S).Nonempty ∧ (X \ S).Nonempty) ∨
    (∃ p : Prediction M a L (types k), Good L p.correction ∧ ∃ B : Finset V, B.card ≤ 2*k ∧
      let c := components a (M+p.correction)
      Split T X (paint c (selected p.correction a c B)) (2*k)) := by
  classical
  let L := sample M a X w k
  have mem (S) : S ∈ L ↔ cutRank M (expand a S) ≤ k ∧ Fair X w S := by
    simp [L,sample]
  have h := cutRank_connectivity M sym
  have move (x) : Movable (cutRank M) (expand a {x}) := by
    by_cases m : x ∈ F
    · exact moves x m
    · exact (live x m).movable h
  obtain ⟨S,low,fair⟩ := fair_exists tree h surj move
    (fun x hx => live x (disjoint_left.mp inside hx)) pos mass tiny
  have ne : 0 < L.length := List.length_pos_of_mem ((mem S).mpr ⟨low,fair⟩)
  have bd (U) (m : U ∈ L) := ((mem U).mp m).1
  obtain ⟨large,kr⟩ := sizes k
  by_cases heavy : ∃ z, 2*total X w < (limit k)^5*total (X ∩ ball L z (L.length/32)) w
  · obtain ⟨z,big⟩ := heavy
    have le : 32 ≤ (limit k)^5 := (show 32 ≤ limit k by omega).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) _)
    exact .inl ⟨z,large_ball T same (h.contract a) light le mass order ne bd
      (fun U m => ((mem U).mp m).2) z big⟩
  · push Not at heavy
    obtain ⟨p,hp⟩ := predict L ne bd
    have qs (i j) : (M+p.correction) i j = (M+p.correction) j i := by
      rw [Matrix.add_apply,Matrix.add_apply,sym i j,p.symmetric i j]
    exact .inr ⟨p,hp,residual sym tree surj F passive live T t same light order mass
      large kr ne bd heavy p rfl (classes qs)⟩

theorem metric_split (sym : ∀ i j, M i j = M j i)
    (tree : Tree (cutRank M) k univ) (surj : Function.Surjective a)
    (F : Finset D) (passive : F.card ≤ 1) (live : ∀ x ∉ F, Active (cutRank M) (expand a {x}))
    (moves : ∀ x ∈ F, Movable (cutRank M) (expand a {x})) (inside : Disjoint X F)
    (T : Terminal (cutRank M ∘ expand a) k (j+1))
    (t : Tangle (cutRank M ∘ expand a) j) (same : T.small = t.small)
    (light : Light t X w ((limit k)^5)) (order : cutRank M (expand a X) ≤ 3*k)
    (pos : 0 < k) (mass : 0 < total X w) (tiny : ∀ x ∈ X, 6*k*w x ≤ total X w)
    (predict : ∀ L : List (Finset D), 0 < L.length →
      (∀ S ∈ L, cutRank M (expand a S) ≤ k) → Nonempty (Prediction M a L (types k))) :
    let L := sample M a X w k
    (∃ x i, L.length/32 ≤ i ∧ 16*i ≤ L.length ∧
      let S := ball L x i
      T.Suitable (X ∩ S) ∧ T.Suitable (X \ S) ∧ cutRank M (expand a (X ∩ S)) ≤ 35*k ∧
        cutRank M (expand a (X \ S)) ≤ 35*k ∧ (X ∩ S).Nonempty ∧ (X \ S).Nonempty) ∨
    (∃ p : Prediction M a L (types k), ∃ B : Finset V, B.card ≤ 2*k ∧
      let c := components a (M+p.correction)
      Split T X (paint c (selected p.correction a c B)) (2*k)) := by
  simpa only [true_and] using metric_split_for sym tree surj F passive live moves inside T t same
    light order pos mass tiny (fun _ _ => True) (fun L ne bd => ⟨(predict L ne bd).some,trivial⟩)

end Rankwidth.Metric
end
