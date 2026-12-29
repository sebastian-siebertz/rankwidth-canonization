module

public import Rankwidth.ProjectedStep

/-! The search never needs to know a minimizer. We use each possible comparison set only in the analysis and prove that the best observed value is at least as good. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace SFM
variable {F : Finset V → ℤ} {x : V → ℕ} {g : V → ℤ} {U : Finset V} {B d : ℕ}

inductive Rounds (F : Finset V → ℤ) (d : ℕ) :
    ℕ → (V → ℕ) → Finset (Finset V) → Prop
  | stop (x : V → ℕ) : Rounds F d 0 x {∅}
  | step {n : ℕ} {x : V → ℕ} {g : V → ℤ} {L : Finset (Finset V)}
      (ch : Chain F x g ∅ univ) (tail : Rounds F d n (move d x g) L) :
      Rounds F d (n+1) x ((range d).image (level x) ∪ L)

variable {n : ℕ} {L : Finset (Finset V)}

theorem rounds_exist (F : Finset V → ℤ) (d n : ℕ) (x : V → ℕ) :
    ∃ L, Rounds F d n x L := by
  induction n generalizing x with
  | zero => exact ⟨_,.stop _⟩
  | succ n ih =>
    obtain ⟨g,ch,_⟩ := chain_exists F x (disjoint_empty_left (s := univ)) 0
    obtain ⟨L,tail⟩ := ih (move d x g)
    exact ⟨_,.step ch tail⟩

theorem Rounds.size (run : Rounds F d n x L) : ∅ ∈ L ∧ L.card ≤ n*d+1 := by
  induction run with
  | stop => simp
  | step ch tail ih =>
    refine ⟨mem_union_right _ ih.1,(card_union_le ..).trans ?_⟩
    rw [add_mul,one_mul]
    exact (Nat.add_le_add (card_image_le.trans (card_range _).le) ih.2).trans (by omega)

theorem Rounds.progress (run : Rounds F d n x L) (sub : Submodular F) (bound : Bounded F B)
    (eq : d = scale V B) (bd : ∀ i, x i ≤ d) (miss : ∀ Y ∈ L, F A < F Y) :
    (n : ℤ)*d ≤ energy d A x := by
  induction run with
  | stop =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | @step n x g L ch tail ih =>
    have u := ih (fun _ => min_le_left ..) (fun Y m => miss Y (mem_union_right _ m))
    have v := ch.drop sub bound eq bd (A := A) (fun i l =>
      miss _ (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr l))))
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

def budget (V : Type) [Fintype V] (B : ℕ) := Fintype.card V * scale V B + 1

theorem Rounds.correct (run : Rounds F (scale V B) (budget V B) 0 L)
    (sub : Submodular F) (bound : Bounded F B) (pos : 0 < B)
    (best : ∀ Y ∈ L, F X ≤ F Y) (A : Finset V) : F X ≤ F A := by
  by_cases zero : Fintype.card V = 0
  · have eq : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_univ A).trans zero.le))
    rw [eq]
    exact best _ run.size.1
  by_contra! less
  have le := run.progress sub bound rfl (fun _ => Nat.zero_le _) (A := A)
    (fun Y m => less.trans_le (best Y m))
  have start := energy_start (scale V B) A
  have dpos : 0 < (scale V B : ℤ) := by
    have := Nat.pos_of_ne_zero zero
    unfold scale
    positivity
  unfold budget at le
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at le
  nlinarith

theorem minimize (sub : Submodular F) (bound : Bounded F B) (pos : 0 < B) :
    ∃ L X, Rounds F (scale V B) (budget V B) 0 L ∧
      L.card ≤ budget V B * scale V B + 1 ∧ X ∈ L ∧ (∀ Y ∈ L, F X ≤ F Y) ∧ ∀ Y, F X ≤ F Y := by
  obtain ⟨L,run⟩ := rounds_exist F (scale V B) (budget V B) 0
  obtain ⟨X,m,best⟩ := L.exists_min_image F ⟨_,run.size.1⟩
  exact ⟨L,X,run,run.size.2,m,best,run.correct sub bound pos best⟩

end SFM

end Rankwidth
end
