module

public import Rankwidth.ResidualMap

/-! Transfer suitability and the test for the last small side. In
particular, maximum cardinality ties are all transported. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

variable {f : Finset D → ℕ} {g : Finset E → ℕ}
  {T : Terminal f k j} {R : Terminal g k j}

theorem Terminal.suitable_move (small : ∀ S, R.small (S.map p.toEmbedding) ↔ T.small S)
    (h : T.Suitable X) : R.Suitable (X.map p.toEmbedding) := by
  rcases h with ⟨S,m,sub⟩ | h
  · exact .inl ⟨_,(small S).mpr m,map_subset_map.mpr sub⟩
  right
  intro A B y z cover
  rw [← map_back p A] at y cover
  rw [← map_back p B] at z cover
  rw [map_complement,← map_union] at cover
  exact h _ _ ((small _).mp y) ((small _).mp z) (map_subset_map.mp cover)

def Ready (T : Terminal f k j) (S : Finset D) :=
  S.card ≤ 1 ∨ T.Suitable S ∧ f S ≤ 35*k

theorem Ready.move (rank : ∀ S, g (S.map p.toEmbedding) = f S)
    (small : ∀ S, R.small (S.map p.toEmbedding) ↔ T.small S)
    (h : Ready T X) : Ready R (X.map p.toEmbedding) := by
  rw [Ready,card_map,rank]
  exact h.imp_right fun l => ⟨Terminal.suitable_move small l.1,l.2⟩

theorem Weight.Optimal.move {w : D → ℕ} {u : E → ℕ} {m : ℕ} {t : Tangle f j} {s : Tangle g j}
    (rank : ∀ S, g (S.map p.toEmbedding) = f S)
    (small : ∀ S, s.small (S.map p.toEmbedding) ↔ t.small S)
    (wt : ∀ x, u (p x) = w x) {Z : Finset D} (ok : Optimal t X w m Y Z) :
    Optimal s (X.map p.toEmbedding) u m (Y.map p.toEmbedding) (Z.map p.toEmbedding) := by
  have eq (S) : loss (X.map p.toEmbedding) u m g (Y.map p.toEmbedding) (S.map p.toEmbedding) =
      loss X w m f Y S := by rw [loss,loss,← map_union,missing_map p wt,rank]
  refine ⟨(small _).mpr ok.1,?_⟩
  intro A h
  rw [← map_back p A] at h ⊢
  simp only [eq,card_map]
  simpa only [card_map] using ok.2 _ ((small _).mp h)

namespace Bank
variable {T : Terminal (cutRank G.edge ∘ expand a) k j} {A : Bank G a} {B : Bank H b}

def piece (enc : C ↪ ℕ) (k : ℕ) (A : Bank G a) : Bank G a :=
  fun S => solve enc k A (S.card+1) S

theorem piece_map (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x})) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (ok : Ready T X) (given : ∀ x ∈ X, At e p A B {x}) :
    At e p (piece enc k A) (piece enc k B) X := by
  unfold At piece
  rw [card_map]
  rcases ok with few | ⟨suit,low⟩
  · simp only [solve,card_map,ite_eq_left (show X.card < 6*k by omega)]
    exact small_map enc iso atoms given
  · exact solve_map enc iso atoms T tree surj moves pos live suit low given (Nat.lt_succ_self _)

end Bank
end Rankwidth
end
