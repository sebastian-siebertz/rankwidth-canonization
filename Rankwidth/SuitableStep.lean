module

public import Rankwidth.Orders
public import Rankwidth.Branches

/-! The alternatives for a large suitable piece. If the second
test family has at most six members, we can always use the sweep,
including when every pair covers the piece. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V C : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {G : Graph V C} {a : V → D} {X : Finset D} {p k : ℕ}

def testOrders (G : Graph V C) (a : V → D) (X : Finset D) :=
  if (flatTests G.edge a X).Nonempty then flatOrders G a X (cutRank G.edge (expand a X))
  else allOrders (largestSides (cutRank G.edge ∘ expand a) X)

def useCover (G : Graph V C) (a : V → D) (X : Finset D) :=
  flatTests G.edge a X = ∅ ∧ 6 < (largestSides (cutRank G.edge ∘ expand a) X).card

structure ValidCells {f : Finset D → ℕ} (T : Terminal f k p) (X : Finset D)
    (part : D → Finset D) (bound : ℕ) : Prop where
  valid : ∀ x ∈ X, x ∈ part x ∧ part x ⊂ X ∧ T.Suitable (part x) ∧
    f (part x) ≤ bound ∧ ∀ y ∈ part x, part y = part x

theorem suitable_step (T : Terminal (cutRank G.edge ∘ expand a) k p)
    (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (pos : 1 ≤ k) (size : 6*k ≤ X.card) (ok : T.Suitable X)
    (low : cutRank G.edge (expand a X) ≤ 3*k) :
    let r := cutRank G.edge ∘ expand a
    let O := testOrders G a X
    (useCover G a X ∧ CoverSplit r X (largestSides r X)) ∨
    (¬ useCover G a X ∧ O.card ≤ 2^((r X)^2) + 720 ∧
      ValidCells T X (subdivision G a X k O) (3*k)) := by
  classical
  intro r O
  have rounded := Weight.uniform_cut tree (cutRank_connectivity G.edge G.sym) surj
    moves live pos size
  have div := division G.edge a G.sym T pos size ok rounded
  let L := largestSides r X
  have sweep {A : Finset (Finset D)} {u v : ℕ} (tests : Tests r X A u v)
      (many : O.Nonempty) (all : ∀ K ∈ O, K.toFinset = A) :
      ValidCells T X (subdivision G a X k O) (3*k) := by
    have repairs := marker_repairs G.sym pos tree live
    constructor
    intro x hx
    obtain ⟨m,s,_,bd,eq⟩ := partition_valid tests repairs low many (order := id) all x hx
    exact ⟨m,s,T.hereditary ok s.1,bd,eq⟩
  rcases div with flat | ⟨none,alt⟩
  · have ne := flat.many
    have ord : O = flatOrders G a X (r X) := by unfold O testOrders; rw [ite_eq_left ne]; rfl
    refine .inr ⟨fun h => ne.ne_empty h.1,?_,sweep flat ?_ ?_⟩
    · rw [ord]
      exact (flatOrders_bound rfl).trans (Nat.le_add_right _ _)
    · rw [ord]
      obtain ⟨i⟩ := index_live G (expand a X)
      exact ⟨_,(mem_flatOrders _).mpr ⟨i,rfl⟩⟩
    · intro K m
      rw [ord] at m
      obtain ⟨i,rfl⟩ := (mem_flatOrders K).mp m
      exact order_tests i rfl
  · by_cases big : 6 < L.card
    · exact .inl ⟨⟨none,big⟩,alt.resolve_right (fun test => big.not_ge test.bounded)⟩
    have few := le_of_not_gt big
    have tests : Tests r X L 6 (r X) := by
      rcases alt with c | t
      · exact ⟨c.many,few,fun A m => ⟨(c.proper A m).1,(c.proper A m).2,
          ((mem_largest A).mp m).2.1⟩⟩
      · exact t
    have ord : O = allOrders L := by simp [O,testOrders,none,L,r]
    refine .inr ⟨fun h => big h.2,?_,sweep tests ?_ ?_⟩
    · rw [ord]
      exact (allOrders_bound few).trans (Nat.le_add_left _ _)
    · rw [ord]
      exact ⟨L.toList,mem_allOrders.mpr ⟨nodup_toList _,by simp⟩⟩
    · rw [ord]
      exact fun _ m => (mem_allOrders.mp m).2

end Rankwidth
end
