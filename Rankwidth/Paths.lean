module

public import Rankwidth.Correction

/-! Follow a path only up to the first exit from the small ball.
The endpoint witnesses separation for every cut at once. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset
variable {V D : Type} [Fintype D] [DecidableEq D]
  {a : V → D} {Q M : Matrix V V Bit} {L : List (Finset D)} {d : ℕ}

def Link (a : V → D) (Q : Matrix V V Bit) (x y : D) : Prop :=
  ∃ i j, a i = x ∧ a j = y ∧ Q i j ≠ 0

def Cross (a : V → D) (Q : Matrix V V Bit) (L : List (Finset D)) (z v : D) :=
  ∀ S : Finset D, ¬ (z ∈ S ↔ v ∈ S) →
    ∃ i j, a i ∈ S ∧ a j ∉ S ∧ dist L z (a i) ≤ 2*L.length ∧
      dist L z (a j) ≤ 2*L.length ∧ Q i j ≠ 0

variable (p : Prediction M a L d) (sym : ∀ i j, M i j = M j i)
  {z y : D} (clean : ∀ c ∈ p.centers, 8*L.length < dist L c z)

include sym clean in
theorem near_step {i j : V} (near : dist L z (a i) ≤ 2*L.length)
    (nz : (M+p.correction) i j ≠ 0) : dist L (a i) (a j) < L.length := by
  apply p.residual_local sym i j _ nz
  intro c m
  have := clean c m
  have := triangle L c (a i) z
  rw [dist_symm L (a i)] at this
  omega

include sym clean in
theorem follow (path : Relation.ReflTransGen (Link a (M+p.correction)) z y) :
    (dist L z y < L.length ∧ Cross a (M+p.correction) L z y) ∨
    ∃ v, L.length ≤ dist L z v ∧ Cross a (M+p.correction) L z v := by
  suffices h : ∃ v, (v = y ∨ L.length ≤ dist L z v) ∧ Cross a (M+p.correction) L z v by
    obtain ⟨v,hv,c⟩ := h
    rcases lt_or_ge (dist L z v) L.length with lt | ge
    · exact .inl ((hv.resolve_right lt.not_ge) ▸ And.intro lt c)
    · exact .inr ⟨v,ge,c⟩
  induction path with
  | refl => exact ⟨z,.inl rfl,fun _ e => False.elim (e Iff.rfl)⟩
  | @tail x y _ link ih =>
    obtain ⟨v,hv,c⟩ := ih
    by_cases far : L.length ≤ dist L z v
    · exact ⟨v,.inr far,c⟩
    obtain rfl := hv.resolve_right far
    obtain ⟨i,j,rfl,rfl,nz⟩ := link
    have step := near_step p sym clean (i := i) (j := j) (by omega) nz
    have := triangle L z (a i) (a j)
    refine ⟨a j,.inl rfl,?_⟩
    intro S sep
    by_cases prev : z ∈ S ↔ a i ∈ S
    · have diff : ¬ (a i ∈ S ↔ a j ∈ S) := fun h => sep (prev.trans h)
      by_cases m : a i ∈ S
      · exact ⟨i,j,m,fun n => diff (iff_of_true m n),by omega,by omega,nz⟩
      · refine ⟨j,i,by tauto,m,by omega,by omega,?_⟩
        rwa [Matrix.add_apply,sym j i,p.symmetric j i]
    · exact c S prev

variable [Fintype V] [DecidableEq V]
include sym in
theorem separated_bound (S Z : Finset D) (v : D → D)
    (outside : ∀ z ∈ Z, ∀ c ∈ p.centers, 8*L.length < dist L c z)
    (apart : ∀ z ∈ Z, ∀ t ∈ Z, z ≠ t → 8*L.length < dist L z t)
    (paths : ∀ z ∈ Z, Cross a (M+p.correction) L z (v z)) :
    (Z.filter fun z => ¬ (z ∈ S ↔ v z ∈ S)).card ≤
      cutRank M (expand a S) + d*(d+1) := by
  let I := Z.filter fun z => ¬ (z ∈ S ↔ v z ∈ S)
  have pick (i : ↥I) := paths i (mem_filter.mp i.property).1 S (mem_filter.mp i.property).2
  choose x y h using pick
  have sub (i : ↥I) : i.val ∈ Z := (mem_filter.mp i.property).1
  apply le_trans _ ((cut_sum M p.correction (expand a S)).trans (Nat.add_le_add_left p.rank_bound _))
  apply independent_crossings I x y (fun i => mem_expand.mpr (h i).1)
    (fun i m => (h i).2.1 (mem_expand.mp m)) (fun i => (h i).2.2.2.2)
  intro i j ne
  by_contra nz
  have far := apart _ (sub i) _ (sub j) (fun e => ne (Subtype.ext e))
  have small := (h i).2.2.1
  have small' := (h j).2.2.2.1
  rw [dist_symm] at small'
  have edge := near_step p sym (outside _ (sub i)) small nz
  have := triangle L i.val (a (x i)) (a (y j))
  have := triangle L i.val (a (y j)) j.val
  omega

end Rankwidth.Metric
end
