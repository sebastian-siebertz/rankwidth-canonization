module

public import Rankwidth.SuitableJoin

/-! Evaluate the common recursive partition. The two sides of the
transport statement may use different terminal data. A certificate
of suitability on the first input suffices. -/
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

variable [Fintype D] [Fintype E] {k j : ℕ}

def testsOf (G : Graph V C) (a : V → D) (S : Finset D) :=
  if (flatTests G.edge a S).Nonempty then flatTests G.edge a S
  else largestSides (cutRank G.edge ∘ expand a) S

def ordersOf (G : Graph V C) (a : V → D) (S : Finset D) : Listings D (testsOf G a S) where
  orders := testOrders G a S
  live := by
    unfold testOrders
    split
    · obtain ⟨i⟩ := index_live G (expand a S)
      exact ⟨_,(mem_flatOrders _).mpr ⟨i,rfl⟩⟩
    · exact (Listings.all _).live
  full := by
    intro L m
    unfold testOrders at m
    unfold testsOf
    split at m
    · next ne =>
      obtain ⟨i,rfl⟩ := (mem_flatOrders _).mp m
      rw [ite_eq_left ne,order_tests i rfl]
    · next ne =>
      rw [ite_eq_right ne]
      exact (mem_allOrders.mp m).2

open Classical in
def stage (k : ℕ) (A : Bank G a) : Bank G a :=
  fun S =>
    if 3*k < cutRank G.edge (expand a S) then
      allTests enc (MarkerOrder.family G a S) A S
    else if useCover G a S then cover enc k A S
    else swept enc k (ordersOf G a S) A S

def solve (k : ℕ) (A : Bank G a) : ℕ → Bank G a
  | 0 => A
  | t+1 => fun S => if S.card < 6*k then small enc k A S
      else stage enc k (solve k A t) S

include iso atoms

theorem stage_map (can : cutRank G.edge (expand a S) ≤ 3*k → useCover G a S →
      CanJoin G a S (coverGroup G a S) (3*k))
    (ok : ∀ x ∈ S, At e p A B (nextCell G a k S x)) :
    At e p (stage enc k A) (stage enc k B) S := by
  classical
  have choice := choice_map iso atoms S
  unfold At stage
  have high : (3*k < cutRank H.edge (expand b (S.map p.toEmbedding))) ↔
      3*k < cutRank G.edge (expand a S) := by rw [atom_rank e p iso.edge atoms]
  simp only [high,choice.1]
  unfold nextCell at ok
  by_cases large : 3*k < cutRank G.edge (expand a S)
  · simp only [ite_eq_left large] at ok ⊢
    exact markers_map enc iso atoms ok
  · simp only [ite_eq_right large] at ok ⊢
    by_cases use : useCover G a S
    · simp only [ite_eq_left use] at ok ⊢
      exact cover_map enc iso atoms (can (le_of_not_gt large) use) ok
    · simp only [ite_eq_right use] at ok ⊢
      exact swept_map enc iso atoms (ordersOf G a S) (ordersOf H b (S.map p.toEmbedding)) choice.2 ok

theorem solve_map (T : Terminal (cutRank G.edge ∘ expand a) k j)
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x})) (pos : 1 ≤ k)
    (live : ∀ x ∈ S, Active (cutRank G.edge) (expand a {x}))
    (ok : T.Suitable S) (low : cutRank G.edge (expand a S) ≤ 35*k)
    (given : ∀ x ∈ S, At e p A B {x}) {t : ℕ} (depth : S.card < t) :
    At e p (solve enc k A t) (solve enc k B t) S := by
  induction t generalizing S with
  | zero => omega
  | succ t ih =>
    simp only [At,solve,card_map]
    by_cases few : S.card < 6*k
    · rw [ite_eq_left few,ite_eq_left few]
      exact small_map enc iso atoms given
    · rw [ite_eq_right few,ite_eq_right few]
      apply stage_map enc iso atoms
      · intro le use
        obtain ⟨_,cov⟩ := (suitable_step T tree surj moves live pos
          (le_of_not_gt few) ok le).resolve_right (fun g => g.1 use)
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
        obtain ⟨v,rfl⟩ := surj x
        exact ⟨⟨v,mem_expand.mpr hx⟩,cov.input G.sym le⟩
      · intro x m
        obtain ⟨_,proper,suit,bound,_⟩ := (nextCell_valid T tree surj moves live pos
          (le_of_not_gt few) ok low).valid x m
        have less := card_lt_card proper
        exact ih (fun y n => live y (proper.1 n)) suit bound (fun y n => given y (proper.1 n))
          (by omega)

end Bank
end Rankwidth
end
