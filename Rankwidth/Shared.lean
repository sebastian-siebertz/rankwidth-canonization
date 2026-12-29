module

public import Rankwidth.Identical

/-! At a fork, evaluate each distinct child once and feed the same table to every test order. The cache uses the input bank as a default outside the children. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable (enc : C ↪ ℕ) {A B : Bank G a} {T : Terminal (cutRank G.edge ∘ expand a) k j}

def cache (A B : Bank G a) (F : Finset (Finset D)) : Bank G a :=
  fun U => if U ∈ F then B U else A U

inductive Shared (enc : C ↪ ℕ) (k : ℕ) (A : Bank G a) :
    (S : Finset D) → PieceTable G (expand a S) → ℕ → Prop
  | leaf {S : Finset D} (few : S.card < 6*k) : Shared enc k A S (small enc k A S) 1
  | fork {S : Finset D} (big : 6*k ≤ S.card) (B : Bank G a) (n : Finset D → ℕ)
      (rec : ∀ U ∈ children G a k S, Shared enc k A U (B U) (n U)) :
      Shared enc k A S (stage enc k (cache A B (children G a k S)) S)
        (1 + ∑ U ∈ children G a k S, n U)

theorem cached_step (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x})) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (ok : T.Suitable X) (big : 6*k ≤ X.card) (A B : Bank G a) :
    stage enc k (cache A B (children G a k X)) X = stage enc k B X := by
  refine equal.mp (stage_map enc (Iso.refl G) (a := a) (b := a) (p := Equiv.refl D)
    (fun _ => rfl) (S := X) (k := k) (A := cache A B (children G a k X)) (B := B) ?_ ?_)
  · intro le use
    obtain ⟨_,cov⟩ := (suitable_step T tree surj moves live pos big ok le).resolve_right
      (fun z => z.1 use)
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨v,rfl⟩ := surj x
    exact ⟨⟨v,mem_expand.mpr m⟩,cov.input G.sym le⟩
  intro x m
  apply equal.mpr
  simp only [cache,ite_eq_left (show nextCell G a k X x ∈ children G a k X from mem_image_of_mem _ m)]

theorem shared_solve (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x})) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {n : ℕ} (plan : SuitableTree T X n) (A : Bank G a) {d : ℕ} (depth : X.card < d) :
    Shared enc k A X (solve enc k A d X) n := by
  induction plan generalizing d with
  | leaf ok low few =>
    cases d with
    | zero => omega
    | succ d => simp only [solve,ite_eq_left few]; exact .leaf few
  | @fork S big ok low cells n rec ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [solve,ite_eq_right (not_lt.mpr big)]
      rw [← cached_step enc tree surj moves pos live ok big A]
      apply Shared.fork big
      intro U m
      obtain ⟨x,h,rfl⟩ := mem_image.mp m
      have sub := (cells.valid x h).2.1
      exact ih _ (mem_image_of_mem _ h) (fun y l => live y (sub.1 l))
        ((card_lt_card sub).trans_le (Nat.le_of_lt_succ depth))

theorem shared_piece (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x})) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (ok : Ready T X) (A : Bank G a) :
    ∃ n, Shared enc k A X (piece enc k A X) n ∧ n ≤ 2*X.card+1 := by
  by_cases few : X.card < 6*k
  · simp only [piece,solve,ite_eq_left few]
    exact ⟨_,.leaf few,by omega⟩
  obtain ⟨suit,low⟩ := ok.resolve_left (by omega)
  obtain ⟨n,t,c⟩ := suitable_recursion T tree surj moves live pos
    (card_pos.mp (by omega)) suit low
  exact ⟨n,shared_solve enc tree surj moves pos live t A (Nat.lt_succ_self _),by omega⟩

end Bank

end Rankwidth
end
