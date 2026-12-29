module

public import Rankwidth.Shared
public import Rankwidth.ReducedMinimum

/-! List the distinct pieces that a terminal trial can use. Replace all other table lookups by the input bank. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
open Bank
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {w : D → ℕ} {v : Data D V}

def tails (G : Graph V C) (a : V → D) (w : D → ℕ) (Y : Finset D) :
    Last D V → Finset (Finset D)
  | .inl S => {Y ∩ S, Y \ S}
  | .inr Z =>
    let c := coloring F G a Y w Z
    (Y.image c).image fun i => Y ∩ expand c {i}

def jobs (G : Graph V C) (a : V → D) (w : D → ℕ) (X : Finset D) (v : Data D V) :=
  insert (X ∩ v.1.1) (insert ((X \ v.1.1) ∩ v.1.2)
    (tails F G a w (X \ covered v.1) v.2))

theorem job_count (G : Graph V C) (a : V → D) (w : D → ℕ) (X : Finset D) (v : Data D V) :
    (jobs F G a w X v).card ≤ X.card + 4 := by
  rcases v with ⟨z,S|Z⟩
  · simp only [jobs,tails]
    exact (card_insert_le ..).trans ((Nat.succ_le_succ (card_insert_le ..)).trans
      ((Nat.succ_le_succ (Nat.succ_le_succ (card_insert_le ..))).trans (by simp)))
  simp only [jobs,tails]
  have sub : (X \ covered z).card ≤ X.card := card_le_card sdiff_subset
  apply (card_insert_le ..).trans
  apply (Nat.succ_le_succ (card_insert_le ..)).trans
  exact (Nat.succ_le_succ (Nat.succ_le_succ
    (card_image_le.trans (card_image_le.trans sub)))).trans (by omega)

theorem job_ready {S : Finset D} (ok : Valid F T t X w v) (m : S ∈ jobs F G a w X v) :
    S ⊆ X ∧ Ready T S := by
  rcases v with ⟨z,l⟩
  obtain ⟨_,r1,r2,passed⟩ := ok
  simp only [jobs,mem_insert] at m
  rcases m with rfl|rfl|m
  · exact ⟨inter_subset_left,r1⟩
  · exact ⟨inter_subset_left.trans sdiff_subset,r2⟩
  cases l with
  | inl U =>
    obtain ⟨_,left,right⟩ := passed
    simp only [tails,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨inter_subset_left.trans sdiff_subset,left⟩
    exact ⟨sdiff_subset.trans sdiff_subset,right⟩
  | inr Z =>
    obtain ⟨_,_,parts⟩ := passed
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact ⟨inter_subset_left.trans sdiff_subset,parts i u⟩

variable (enc : C ↪ ℕ) (A B : Bank G a)

open Classical in
def finalWith (w : D → ℕ) : Last D V → Bank G a
  | .inl S => divide enc S B
  | .inr Z => fun Y =>
      let c := coloring F G a Y w Z
      if h : CanJoin G a Y c (2*k) then groups enc B Y c h else A Y

def withTables (w : D → ℕ) (v : Data D V) : Bank G a :=
  peel enc v.1.1 B (peel enc v.1.2 B (finalWith F enc A B w v.2))

theorem final_congr (C' : Bank G a) (l : Last D V)
    (ok : ∀ S ∈ tails F G a w Y l, B S = C' S) :
    finalWith F enc A B w l Y = finalWith F enc A C' w l Y := by
  cases l with
  | inl S =>
    simp only [finalWith,divide,ok _ (show Y ∩ S ∈ tails F G a w Y (.inl S) by simp [tails]),
      ok _ (show Y \ S ∈ tails F G a w Y (.inl S) by simp [tails])]
  | inr Z =>
    simp only [finalWith]
    split
    · unfold groups
      congr 1
      funext i
      rw [ok _ (mem_image_of_mem _ (active_image i.property))]
    rfl

omit [Fintype D] in
theorem peel_both (A' B' : Bank G a) (S : Finset D)
    (l : A (X ∩ S) = B (X ∩ S)) (r : A' (X \ S) = B' (X \ S)) :
    peel enc S A A' X = peel enc S B B' X := by simp only [peel,l,r]

theorem use_jobs (ok : ∀ S ∈ jobs F G a w X v, B S = piece enc k A S) :
    withTables F enc A B w v X = run F enc w A v X := by
  rcases v with ⟨z,l⟩
  simp only [withTables,run]
  apply peel_both enc B (piece enc k A) _ _ z.1 (ok _ (mem_insert_self ..))
  apply peel_both enc B (piece enc k A) _ _ z.2
    (ok _ (mem_insert_of_mem (mem_insert_self ..)))
  rw [show (X \ z.1) \ z.2 = X \ covered z by ext; simp [covered]; tauto]
  have eq : last F enc w A l = finalWith F enc A (piece enc k A) w l := by cases l <;> rfl
  rw [eq]
  exact final_congr F enc A B _ l fun _ m => ok _ (mem_insert_of_mem (mem_insert_of_mem m))

end Trial

end Rankwidth
end
