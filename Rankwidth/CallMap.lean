module

public import Rankwidth.Evaluation

/-! To compare two evaluations we only need the matching singleton entries at their inputs. This condition is preserved on passing to a contracted call. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

open PiecesOf Bank
namespace Evaluation
variable {rule : FarRule V k} {enc : C ↪ ℕ} {A : Bank G a} {B : Bank H b}
  {out : PieceTable G (expand a X)}

def Respects (rule : FarRule V k) (enc : C ↪ ℕ) (H : Graph V C) (e : V ≃ V)
    (A : Bank G a) (X : Finset D) (out : PieceTable G (expand a X)) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {b : V → E} (p : D ≃ E)
    {B : Bank H b} {Z : Finset E} {t : PieceTable H (expand b Z)},
    (∀ i, b (e i) = p (a i)) → X.map p.toEmbedding = Z →
    (∀ i ∈ X, At e p A B {i}) → Evaluation rule enc H B Z t → Aligned e out t

theorem descend {L : Finset (Finset D)} {R : Finset (Finset E)}
    (atoms : ∀ i, b (e i) = p (a i)) (c : Correspond p L R)
    {P : PiecesOf X L} {Q : PiecesOf (X.map p.toEmbedding) R}
    {t : PieceTable H (expand b (X.map p.toEmbedding))}
    (ok : Respects rule enc H e (P.lift A) (region X L) (P.push a out))
    (given : ∀ S ∈ L, At e p A B S)
    (r : Evaluation rule enc H (Q.lift B) (region (X.map p.toEmbedding) R) (Q.push b t)) :
    Aligned e out t :=
  Aligned.uncast _ _ (ok (induced X c) (induced_atoms c P Q atoms)
    (region_map X c) (lift_map c P Q given) r)

theorem last {i : ℕ} (iso : Iso G H e) (tree : Tree (cutRank G.edge) k univ)
    (pos : 0 < k) (atoms : ∀ x, b (e x) = p (a x))
    (I : Instance (cutRank G.edge) k a X)
    (given : ∀ x ∈ X, At e p A B {x})
    (T : Terminal (cutRank G.edge ∘ expand a) k j) (ht : j ≤ k+1)
    (R : Terminal (cutRank H.edge ∘ expand b) k i) (hr : i ≤ k+1) :
    Aligned e (Terminal.evaluate rule enc X A T)
      (Terminal.evaluate rule enc (X.map p.toEmbedding) B R) := by
  have rank : ∀ S, (cutRank H.edge ∘ expand b) (S.map p.toEmbedding) =
      (cutRank G.edge ∘ expand a) S := atom_rank e p iso.edge atoms
  have eq := le_antisymm
    (Terminal.height_le p rank ((cutRank_connectivity H.edge H.sym).contract b) T R hr)
    (Terminal.height_le p.symm (reverse_rank p rank)
      ((cutRank_connectivity G.edge G.sym).contract a) R T ht)
  subst i
  by_cases ne : X.Nonempty
  · exact Terminal.evaluate_map rule enc iso atoms tree I pos ne given ht
      (Terminal.orientation p rank T R)
  rw [not_nonempty_iff_eq_empty.mp ne]
  apply Bank.zero
  · rw [expand_transport e p atoms,iso.rank]
  · simp [expand]
  · simp [expand]

end Evaluation

end Rankwidth
end
