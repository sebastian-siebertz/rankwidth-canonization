module

public import Rankwidth.BranchTest

/-! Run the width tests up to the first success. At every hierarchy node build catalogues for all orders and reserve a separator query for each ordered pair of witness slots. Count one filtering pass per order. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open Titanic

def Start (G : Graph V C) (k r : ℕ) :=
  Tree (cutRank G.edge) k univ ∧ 0 < k ∧
  ∃ c : Fin k → ℕ, (∀ i, ∃ q, WidthTest.Try G.edge (i.val+1) univ q (c i) ∧
    (q ↔ i.val+1 = k)) ∧ r = ∑ i, (1+c i)

theorem start_run (G : Graph V C) (s : Fits (width G) (Fintype.card V) b) :
    ∃ r, Start G (width G) r ∧ r ≤ b^5 := by
  choose q c run yes le using fun i : Fin (width G) =>
    WidthTest.decide_width G (Nat.succ_pos i.val)
  refine ⟨_,⟨(width_spec G).2,s.pos,c,fun i => ⟨_,run i,(yes i).trans ?_⟩,rfl⟩,?_⟩
  · have := i.isLt
    omega
  apply Fits.sum (by simpa using (Nat.le_succ _).trans s.width)
  intro i _
  have x := s.size
  have cap : max 1 (2 * Fintype.card V - 5) ≤ b^2 :=
    le_trans (by omega : max 1 (2 * Fintype.card V - 5) ≤ 2*b)
      (by rw [sq]; exact Nat.mul_le_mul_right _ (by have := s.four; omega))
  apply s.plus (s.line s.large (by decide))
  exact (le i).trans (Fits.times (s.line (by omega) (i := 1)) cap)

def Survey (G : Graph V C) (a : V → D) (X : Finset D) (k r : ℕ) :=
  let f := cutRank G.edge ∘ expand a
  ∃ c : Fin (k+1) → ℕ, (∀ i, ∃ L q z, Titanic.Plan (4*k) k i.val f L q z ∧
    Full f i.val L ∧ Reads f i.val L ∧ (∀ W ∈ L, W.card ≤ 4^(i.val+1) ∧ ∀ U ∈ W, U.card ≤ i.val+1) ∧
    ((∀ j < i.val, ∀ U, ¬ Distinguishes f j U) → ∀ S,
      (FromLists f i.val L Xᶜ S ∧ ∀ Y, Y ⊂ S → ¬ FromLists f i.val L Xᶜ Y) ↔
        Chosen f i.val S ∧ S ⊆ X) ∧
    c i = (1+z) + (L.card * 4^(i.val+1))^2) ∧ r = ∑ i, c i

theorem survey_run (s : Fits k (Fintype.card V) b) (tree : Tree (cutRank G.edge) k univ)
    (I : Instance (cutRank G.edge) k a X) :
    ∃ r, Survey G a X k r ∧ r ≤ b^6 := by
  have h := (cutRank_connectivity G.edge G.sym).contract a
  have zero : (cutRank G.edge ∘ expand a) ∅ = 0 := by
    change cutRank G.edge (expand a ∅) = 0
    rw [show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    simpa using (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height
  choose L q z run le size full lists exacts using fun i : Fin (k+1) =>
    Instance.tangle_query tree s.pos I i.val
  let c (i : Fin (k+1)) := (1+z i) + ((L i).card * 4^(i.val+1))^2
  refine ⟨_,⟨c,fun i => ⟨_,_,_,run i,full i,read_catalog h zero (full i),lists i,exacts i,rfl⟩,rfl⟩,?_⟩
  apply Fits.sum (by simpa using s.width)
  intro i _
  have x := s.size
  have y := Fintype.card_le_of_surjective a I.onto
  have w := s.four
  have u : 1+z i ≤ b^2 := by
    have := (le i).trans (show max 1 (2*Fintype.card D-5) ≤ 2*b by omega)
    nlinarith
  have v : (L i).card ≤ b := (size i).trans (by omega)
  apply s.plus (s.up u (show 2 ≤ 4 by decide))
  rw [sq]
  have t := Fits.times (s.line v (i := 1)) (s.line (s.witnesses (Nat.le_of_lt_succ i.isLt)) (i := 1))
  exact Fits.times t t

end High

end Rankwidth
end
