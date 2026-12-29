module

public import Rankwidth.TrialRun

/-! Taking the minimum across the entire family of valid trials
commutes with every isomorphism carrying the terminal orientation. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Trial
variable (F : FarRule V k) {T : Terminal (cutRank G.edge ∘ expand a) k (j+1)}
  {R : Terminal (cutRank H.edge ∘ expand b) k (j+1)} {w : D → ℕ} {u : E → ℕ}
  {t : Tangle (cutRank G.edge ∘ expand a) j} {s : Tangle (cutRank H.edge ∘ expand b) j}

open Bank
variable (enc : C ↪ ℕ) {A : Bank G a} {B : Bank H b}

abbrev Choices (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D) :=
  {v : Data D V // Valid F T t X (distribution t k X.card X) v}

def minimum (T : Terminal (cutRank G.edge ∘ expand a) k (j+1))
    (t : Tangle (cutRank G.edge ∘ expand a) j) (X : Finset D)
    (A : Bank G a) (live : Nonempty (Choices F T t X)) : PieceTable G (expand a X) :=
  PieceTable.best enc (Choices F T t X)
    (fun z => run F enc (distribution t k X.card X) A z.val X)

theorem minimum_map (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (tree : Tree (cutRank G.edge) k univ) (I : Instance (cutRank G.edge) k a X)
    (pos : 0 < k) (given : ∀ x ∈ X, At e p A B {x})
    (small : ∀ U, R.small (U.map p.toEmbedding) ↔ T.small U)
    (sm : ∀ U, s.small (U.map p.toEmbedding) ↔ t.small U)
    (l : Nonempty (Choices F T t X)) (r : Nonempty (Choices F R s (X.map p.toEmbedding))) :
    Aligned e (minimum F enc T t X A l) (minimum F enc R s (X.map p.toEmbedding) B r) := by
  let w := distribution t k X.card X
  let u := distribution s k (X.map p.toEmbedding).card (X.map p.toEmbedding)
  have wt (x) : u (p x) = w x := by
    unfold u w
    rw [card_map]
    exact distribution_map p (atom_rank e p iso.edge atoms) sm k _ X x
  let eq : Choices F T t X ≃ Choices F R s (X.map p.toEmbedding) :=
    (move p e).subtypeEquiv (fun v => (valid_iff F iso atoms small sm wt v).symm)
  have pair (v : Choices F T t X) :
      Aligned e (run F enc w A v.val X)
        (run F enc u B (eq v).val (X.map p.toEmbedding)) :=
    run_map F enc iso atoms tree I pos given wt v.property
  apply PieceTable.best_map
  · exact fun v => ⟨eq v,pair v⟩
  · intro y
    obtain ⟨v,rfl⟩ := eq.surjective y
    exact ⟨v,pair v⟩

end Trial
end Rankwidth
end
