module

public import Rankwidth.Minimize

/-! Prescribe the membership of the marked elements first. The smaller side wins ties because its cardinality is below the multiplier of the cut order. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace SFM
variable {F : Finset V → ℤ} {x : V → ℕ} {g : V → ℤ} {U : Finset V} {B d : ℕ}

variable {J : Finset V} {n : ℕ}

def pin (J A X : Finset V) := A ∪ (X \ J)

omit [Fintype V] in
theorem pin_ok (sub : A ⊆ J) (X : Finset V) : pin J A X ∩ J = A := by
  ext i
  have := @sub i
  simp only [pin,mem_union,mem_inter,mem_sdiff]
  tauto

omit [Fintype V] in
theorem pin_fixed (ok : X ∩ J = A) : pin J A X = X := by
  subst A
  ext i
  simp only [pin,mem_union,mem_inter,mem_sdiff]
  tauto

def score (f : Finset V → ℕ) (X : Finset V) : ℕ :=
  (Fintype.card V+1)*f X + X.card

def objective (f : Finset V → ℕ) (J A X : Finset V) : ℤ :=
  score f (pin J A X)

def cap (V : Type) [Fintype V] (n : ℕ) := (Fintype.card V+1)*(n+1)

theorem objective_submodular (h : Connectivity f) (J A : Finset V) :
    Submodular (objective f J A) := by
  intro X Y
  have inter : pin J A (X ∩ Y) = pin J A X ∩ pin J A Y := by ext; simp [pin]; tauto
  have union : pin J A (X ∪ Y) = pin J A X ∪ pin J A Y := by ext; simp [pin]; tauto
  unfold objective score
  rw [inter,union,← Nat.cast_add,← Nat.cast_add,Nat.cast_le]
  have ord := Nat.mul_le_mul_left (Fintype.card V+1) (h.submod (pin J A X) (pin J A Y))
  rw [mul_add,mul_add] at ord
  have := card_union_add_card_inter (pin J A X) (pin J A Y)
  omega

theorem objective_bounded (bd : ∀ X, f X ≤ n) (J A : Finset V) :
    Bounded (objective f J A) (cap V n) := by
  intro X
  have := Nat.mul_le_mul_left (Fintype.card V+1) (bd (pin J A X))
  have := card_le_univ (pin J A X)
  unfold objective score cap
  rw [mul_add _ n 1,mul_one]
  omega

omit [DecidableEq V] in
theorem score_order (le : score f X ≤ score f Y) : f X ≤ f Y := by
  by_contra! less
  have h := Nat.mul_le_mul_left (Fintype.card V+1) (Nat.succ_le_of_lt less)
  rw [Nat.mul_succ] at h
  have := card_le_univ Y
  unfold score at le
  omega

theorem least_of_score (h : Connectivity f) (ok : X ∩ J = A)
    (best : ∀ Y, Y ∩ J = A → score f X ≤ score f Y) :
    LeastSide f J A X := by
  have u : Minimum f J A X := ⟨ok,fun Y m => score_order (best Y m)⟩
  refine ⟨u,?_⟩
  intro Y m
  have t := u.meet h m
  have le := best _ t.prescribed
  have eq := le_antisymm (t.optimal _ ok) (u.optimal _ t.prescribed)
  unfold score at le
  rw [eq] at le
  exact (eq_of_subset_of_card_le inter_subset_left (Nat.le_of_add_le_add_left le)).ge.trans
    inter_subset_right

def Search (f : Finset V → ℕ) (J A : Finset V) (n : ℕ) (X : Finset V) :=
  ∃ L Z, Rounds (objective f J A) (scale V (cap V n)) (budget V (cap V n)) 0 L ∧
    Z ∈ L ∧ (∀ Y ∈ L, objective f J A Z ≤ objective f J A Y) ∧ X = pin J A Z

theorem search_exists (f : Finset V → ℕ) (J A : Finset V) (n : ℕ) :
    ∃ X, Search f J A n X := by
  obtain ⟨L,run⟩ := rounds_exist (objective f J A) (scale V (cap V n)) (budget V (cap V n)) 0
  obtain ⟨Z,m,le⟩ := L.exists_min_image (objective f J A) ⟨_,run.size.1⟩
  exact ⟨_,L,Z,run,m,le,rfl⟩

theorem Search.least (run : Search f J A n X) (h : Connectivity f)
    (bd : ∀ S, f S ≤ n) (sub : A ⊆ J) : LeastSide f J A X := by
  obtain ⟨L,Z,r,m,best,rfl⟩ := run
  apply least_of_score h (pin_ok sub _)
  intro Y ok
  have le := r.correct (objective_submodular h _ _) (objective_bounded bd _ _)
    (by unfold cap; positivity) best Y
  rwa [objective,objective,pin_fixed ok,Nat.cast_le] at le

end SFM

end Rankwidth
end
