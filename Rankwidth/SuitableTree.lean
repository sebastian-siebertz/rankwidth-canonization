module

public import Rankwidth.RefineCases

/-! The shared recursion on a suitable set. The recursive partition
is a function of the input and the active atoms. It is independent
of both the proof of suitability and the chosen width certificate. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D E V W C : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  {G : Graph V C} {H : Graph W C} {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}
  {X : Finset D} {k j : ℕ}

open Classical in
def nextCell (G : Graph V C) (a : V → D) (k : ℕ) (X : Finset D) :=
  if 3*k < cutRank G.edge (expand a X) then cell X (markerFamily G.edge a X)
  else if useCover G a X then cell X (largestSides (cutRank G.edge ∘ expand a) X)
  else subdivision G a X k (testOrders G a X)

def children (G : Graph V C) (a : V → D) (k : ℕ) (X : Finset D) :=
  X.image (nextCell G a k X)

theorem nextCell_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    (X : Finset D) (k : ℕ) (x : D) :
    nextCell H b k (X.map p.toEmbedding) (p x) = (nextCell G a k X x).map p.toEmbedding := by
  classical
  have rank : ∀ S, (cutRank H.edge ∘ expand b) (S.map p.toEmbedding) =
      (cutRank G.edge ∘ expand a) S := atom_rank e p iso.edge atms
  rw [nextCell,nextCell,atom_rank e p iso.edge atms,(choice_map iso atms X).1]
  split
  · rw [marker_transport e p iso.edge atms,cell_map]
  · split
    · rw [largest_transport p rank,cell_map]
    · exact cells_map iso atms X k x

theorem children_map (iso : Iso G H e) (atms : ∀ i, b (e i) = p (a i))
    (X : Finset D) (k : ℕ) :
    children H b k (X.map p.toEmbedding) = mapTests p (children G a k X) := by
  ext A
  simp only [children,mapTests,mem_image,mem_map]
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩
    exact ⟨_,⟨x,m,rfl⟩,(nextCell_map iso atms X k x).symm⟩
  · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩
    exact ⟨p x,⟨x,m,rfl⟩,nextCell_map iso atms X k x⟩

variable (T : Terminal (cutRank G.edge ∘ expand a) k j)

theorem nextCell_valid (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (pos : 1 ≤ k) (size : 6*k ≤ X.card) (ok : T.Suitable X)
    (low : cutRank G.edge (expand a X) ≤ 35*k) :
    ValidCells T X (nextCell G a k X) (35*k) := by
  classical
  unfold nextCell
  split
  · next big => exact repair_cells ok (marker_repairs G.sym pos tree live) big low
  · next small =>
    rcases suitable_step T tree surj moves live pos size ok (le_of_not_gt small) with s | u
    · rw [ite_eq_left s.1]
      exact cover_cells ((cutRank_connectivity G.edge G.sym).contract a) ok s.2 (le_of_not_gt small)
    · rw [ite_eq_right u.1]
      constructor
      intro x m
      obtain ⟨a,b,c,d,e⟩ := u.2.2.valid x m
      exact ⟨a,b,c,d.trans (by omega),e⟩

inductive SuitableTree : Finset D → ℕ → Prop
  | leaf {S} (ok : T.Suitable S) (low : cutRank G.edge (expand a S) ≤ 35*k)
      (small : S.card < 6*k) : SuitableTree S 1
  | fork {S} (big : 6*k ≤ S.card) (ok : T.Suitable S) (low : cutRank G.edge (expand a S) ≤ 35*k)
      (cells : ValidCells T S (nextCell G a k S) (35*k)) (n : Finset D → ℕ)
      (rec : ∀ U ∈ children G a k S, SuitableTree U (n U)) :
      SuitableTree S (1 + ∑ U ∈ children G a k S, n U)

theorem suitable_recursion (tree : Tree (cutRank G.edge) k univ) (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    (pos : 1 ≤ k) (ne : X.Nonempty) (ok : T.Suitable X)
    (low : cutRank G.edge (expand a X) ≤ 35*k) :
    ∃ n, SuitableTree T X n ∧ n+1 ≤ 2*X.card := by
  classical
  suffices ∃ n, SuitableTree T X n ∧ Calls X.card n by
    obtain ⟨n,s,t⟩ := this
    exact ⟨n,s,t.linear⟩
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases lt_or_ge X.card (6*k) with small | big
    · exact ⟨1,.leaf ok low small,.leaf (card_pos.mpr ne)⟩
    have cells := nextCell_valid T tree surj moves live pos big ok low
    obtain ⟨cover,dis,many,props⟩ := cells.partition ne
    have one (A) (m : A ∈ children G a k X) : ∃ n, SuitableTree T A n ∧ Calls A.card n := by
      obtain ⟨non,less,good,bd⟩ := props A m
      exact ih A less (fun x hx => live x (less.1 hx)) non good bd
    choose! n sub using one
    exact ⟨_,.fork big ok low cells n (fun A m => (sub A m).1),
      Calls.partition n cover dis many (fun A m => (sub A m).2)⟩

end Rankwidth
end
