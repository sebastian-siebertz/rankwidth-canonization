module

public import Rankwidth.RepairRun

/-! Follow a sweep on any subset of its original root. Each test
is applied to the trace, while its repair uses the original side. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}
namespace Bank
variable (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
  {A : Bank G a} {B : Bank H b} {U S : Finset D}
variable {f : Finset D → ℕ} {g : Finset E → ℕ} {m : Families D} {n : Families E}
  {l : ∀ S, Listings D (m S)} {r : ∀ S, Listings E (n S)} {k : ℕ}


def run (f : Finset D → ℕ) (k : ℕ) (l : ∀ S, Listings D (m S)) (A : Bank G a) :
    List (Finset D) → Finset D → Bank G a
  | [],_ => A
  | T :: L,S => divide enc T (follow (side S T)
      (fun P => repairs enc f k l (run f k l A L) (f P) P))

theorem repair_same {x y : D} {t : ℕ} (h : y ∈ repair f k m x t S) :
    repair f k m y t S = repair f k m x t S := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [repair] at h
    rw [repair,repair]
    split at h
    · next large =>
      rw [ite_eq_left large,ite_eq_left large,cell_same (repair_part _ _ _ _ _ _ h)]
      exact ih h
    · next small => rw [ite_eq_right small,ite_eq_right small]

theorem side_same {x y : D} {T : Finset D} (h : y ∈ side S T x) :
    side S T y = side S T x := by
  ext z
  simp only [side_spec,((side_spec ..).mp h).2]

theorem sweep_part (f : Finset D → ℕ) (k : ℕ) (m : Families D)
    (x : D) (L : List (Finset D)) (S : Finset D) : sweep f k m x L S ⊆ S := by
  induction L generalizing S with
  | nil => exact Subset.refl _
  | cons T L ih =>
    rw [sweep]
    exact (ih _).trans ((repair_part ..).trans (fun _ z => ((side_spec ..).mp z).1))

include iso atoms

theorem run_map (rel : Follows p f g l r) (L : List (Finset D)) (sub : U ⊆ S)
    (ok : ∀ x ∈ U, At e p A B (U ∩ sweep f k m x L S)) :
    At e p (run enc f k l A L S) (run enc g k r B (reindex p L) (S.map p.toEmbedding)) U := by
  induction L generalizing S U with
  | nil =>
    rcases U.eq_empty_or_nonempty with h | ⟨x,h⟩
    · subst U; exact empty iso atoms _ _
    · simpa only [sweep,run,reindex,List.map_nil,inter_eq_left.mpr sub] using ok x h
  | cons T L ih =>
    simp only [run,reindex,List.map_cons]
    apply side_step_map enc iso atoms _ _ _ sub
    intro x hx
    rw [rel.rank]
    apply repairs_map enc iso atoms rel _ _ _ inter_subset_right
    intro y hy
    dsimp only
    rw [inter_assoc,inter_eq_right.mpr (repair_part ..)]
    apply ih inter_subset_right
    intro z hz
    obtain ⟨hit,mem⟩ := mem_inter.mp hz
    have ne := side_same (repair_part _ _ _ _ _ _ mem)
    have h := ok z hit
    simp only [sweep,ne,repair_same mem] at h
    rw [inter_assoc,inter_eq_right.mpr (sweep_part ..)]
    exact h

end Bank
end Rankwidth
end
