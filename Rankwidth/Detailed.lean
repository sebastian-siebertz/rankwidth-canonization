module

public import Rankwidth.LocalBound

/-! Include the internal table calculations in the certificate of every piece evaluated at a terminal call. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

def Detailed (enc : C ↪ ℕ) (k : ℕ) (A : Bank G a) (X : Finset D)
    (out : PieceTable G (expand a X)) (s : ℕ) :=
  Shared enc k A X out s ∧ Circuit enc (cutRank G.edge ∘ expand a) (550*k) A (points X) X out
    (s * localSteps k (Fintype.card V))

theorem detailed_piece (enc : C ↪ ℕ) (tree : Tree (cutRank G.edge) k univ)
    (surj : Function.Surjective a) (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (atoms : ∀ i, cutRank G.edge (expand a {i}) ≤ k) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {T : Terminal (cutRank G.edge ∘ expand a) k j} (ok : Ready T X) (A : Bank G a) :
    ∃ n, Detailed enc k A X (piece enc k A X) n ∧ n ≤ 2*X.card+1 := by
  obtain ⟨n,h,u⟩ := shared_piece enc tree surj moves pos live ok A
  exact ⟨n,⟨h,h.circuit tree surj moves atoms pos live ok (Subset.refl _)⟩,u⟩

end Bank

end Rankwidth
end
