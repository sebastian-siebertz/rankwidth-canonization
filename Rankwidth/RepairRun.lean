module

public import Rankwidth.TraceStep

/-! The table computation for a trace of a marker repair. K specifies
what to do after reaching a leaf in the original repair tree. -/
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

structure Follows (p : D ≃ E) (f : Finset D → ℕ) (g : Finset E → ℕ)
    (l : ∀ S, Listings D (m S)) (r : ∀ S, Listings E (n S)) : Prop where
  rank : ∀ S, g (S.map p.toEmbedding) = f S
  families : ∀ S, n (S.map p.toEmbedding) = mapTests p (m S)
  orders : ∀ S, (r (S.map p.toEmbedding)).orders = (l S).orders.image (reindex p)

def repairs (f : Finset D → ℕ) (k : ℕ) (l : ∀ S, Listings D (m S))
    (K : Finset D → Bank G a) : ℕ → Finset D → Bank G a
  | 0,S => K S
  | t+1,S => if k < f S then
      allTests enc (l S) (follow (cell S (m S)) (repairs f k l K t))
    else K S

theorem repair_part (f : Finset D → ℕ) (k : ℕ) (m : Families D)
    (x : D) (t : ℕ) (S : Finset D) : repair f k m x t S ⊆ S := by
  induction t generalizing S with
  | zero => exact Subset.refl _
  | succ t ih =>
    rw [repair]
    split
    · exact (ih _).trans (cell_sub ..)
    · exact Subset.refl _

include iso atoms

theorem repairs_map (rel : Follows p f g l r) (K : Finset D → Bank G a)
    (N : Finset E → Bank H b) (t : ℕ) (sub : U ⊆ S)
    (ok : ∀ x ∈ U, let P := repair f k m x t S
      At e p (K P) (N (P.map p.toEmbedding)) (U ∩ P)) :
    At e p (repairs enc f k l K t S) (repairs enc g k r N t (S.map p.toEmbedding)) U := by
  have stop (U S : Finset D) (sub : U ⊆ S)
      (w : ∀ _ ∈ U, At e p (K S) (N (S.map p.toEmbedding)) (U ∩ S)) :
      At e p (K S) (N (S.map p.toEmbedding)) U := by
    rcases U.eq_empty_or_nonempty with h | ⟨x,h⟩
    · subst U; exact empty iso atoms _ _
    · simpa only [inter_eq_left.mpr sub] using w x h
  induction t generalizing S U with
  | zero => exact stop _ _ sub ok
  | succ t ih =>
    rw [repairs,repairs,rel.rank]
    by_cases large : k < f S
    · rw [ite_eq_left large,ite_eq_left large]
      apply step_map enc iso atoms _ _ (rel.families S) (rel.orders S) _ _ sub
      intro x hx
      apply ih inter_subset_right
      intro y hy
      obtain ⟨hit,mem⟩ := mem_inter.mp hy
      have q := ok y hit
      simp only [repair,ite_eq_left large,cell_same mem] at q
      dsimp only
      rw [inter_assoc,inter_eq_right.mpr (repair_part ..)]
      exact q
    · rw [ite_eq_right large,ite_eq_right large]
      apply stop _ _ sub
      intro x hx
      simpa only [repair,ite_eq_right large] using ok x hx

end Bank
end Rankwidth
end
