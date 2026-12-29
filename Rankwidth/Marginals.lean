module

public import Rankwidth.SeparatorSlots

/-! Taking the largest remaining coordinate gives a chain of prefix sets. The successive increases give a lower bound on every subset and an exact value on each level set. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace SFM
variable {F : Finset V → ℤ} {x : V → ℕ} {g : V → ℤ} {U : Finset V} {B d : ℕ}

def Submodular (F : Finset V → ℤ) :=
  ∀ A B, F (A ∩ B) + F (A ∪ B) ≤ F A + F B

def Bounded (F : Finset V → ℤ) (B : ℕ) := ∀ S, -(B : ℤ) ≤ F S ∧ F S ≤ B

inductive Chain (F : Finset V → ℤ) (x : V → ℕ) (g : V → ℤ) : Finset V → Finset V → Prop
  | nil (X : Finset V) : Chain F x g X ∅
  | step {X U : Finset V} (a : V) (fresh : a ∉ U) (out : a ∉ X)
      (top : ∀ i ∈ U, x i ≤ x a) (inc : g a = F (insert a X) - F X)
      (tail : Chain F x g (insert a X) U) : Chain F x g X (insert a U)

omit [Fintype V] in
theorem chain_exists (F : Finset V → ℤ) (x : V → ℕ) (dis : Disjoint X U) (z : V → ℤ) :
    ∃ g, Chain F x g X U ∧ ∀ v ∉ U, g v = z v := by
  induction U using Finset.strongInductionOn generalizing X z with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|ne
    · subst U; exact ⟨z,.nil _,fun _ _ => rfl⟩
    obtain ⟨a,m,top⟩ := exists_max_image U x ne
    have d : Disjoint (insert a X) (U.erase a) := by
      exact disjoint_insert_left.mpr ⟨notMem_erase _ _,dis.mono_right (erase_subset ..)⟩
    obtain ⟨g,c,e⟩ := ih _ (erase_ssubset m) d (Function.update z a (F (insert a X) - F X))
    refine ⟨g,?_,?_⟩
    · rw [← insert_erase m]
      exact .step a (notMem_erase _ _) (disjoint_right.mp dis m)
        (fun i l => top _ (mem_of_mem_erase l)) (by rw [e _ (notMem_erase _ _), Function.update_self]) c
    intro v n
    exact (e _ (fun h => n (mem_of_mem_erase h))).trans
      (Function.update_of_ne (show v ≠ a by rintro rfl; exact n m) ..)

omit [Fintype V] in
theorem Chain.lower (ch : Chain F x g X U) (sub : Submodular F) (s : A ⊆ U) :
    ∑ i ∈ A, g i ≤ F (X ∪ A) - F X := by
  induction ch generalizing A with
  | nil X => simp [subset_empty.mp s]
  | @step X U a fresh out top inc tail ih =>
    by_cases m : a ∈ A
    · have h := ih (A := A.erase a) (by
        intro i l
        exact (mem_insert.mp (s (mem_of_mem_erase l))).resolve_left (mem_erase.mp l).1)
      rw [insert_union,← union_insert,insert_erase m] at h
      rw [← add_sum_erase A g m,inc]
      omega
    have l := ih (A := A) (by
      intro i v
      exact (mem_insert.mp (s v)).resolve_left (by rintro rfl; contradiction))
    have h := sub (insert a X) (X ∪ A)
    rw [show insert a X ∩ (X ∪ A) = X by ext; simp; grind,
      show insert a X ∪ (X ∪ A) = insert a X ∪ A by ext; simp] at h
    omega

omit [Fintype V] in
theorem Chain.level (ch : Chain F x g X U) (j : ℕ) :
    ∑ i ∈ U with j < x i, g i = F (X ∪ U.filter (fun i => j < x i)) - F X := by
  induction ch with
  | nil X => simp
  | @step X U a fresh out top inc tail ih =>
    rw [filter_insert]
    split
    next =>
      rw [sum_insert (by simp [fresh]),inc,ih,insert_union,union_insert]
      omega
    next n =>
      have e : U.filter (fun i => j < x i) = ∅ :=
        filter_eq_empty_iff.mpr fun i m l => n (l.trans_le (top _ m))
      simp [e]

omit [Fintype V] in
theorem Chain.size (ch : Chain F x g X U) (bd : Bounded F B) (v : V) (m : v ∈ U) :
    -(2*(B : ℤ)) ≤ g v ∧ g v ≤ 2*B := by
  induction ch with
  | nil => simp at m
  | @step X U a fresh out top inc tail ih =>
    rcases mem_insert.mp m with rfl|n
    · have := bd (insert v X)
      have := bd X
      omega
    exact ih n

end SFM

end Rankwidth
end
