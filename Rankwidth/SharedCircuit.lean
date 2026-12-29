module

public import Rankwidth.StageCost

/-! Replace each node of the shared computation by its table operations. The cost is additive across the common partition, including in the many-child case. -/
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

theorem steps_mono (k : ℕ) {s n : ℕ} (le : s ≤ n) : localSteps k s ≤ localSteps k n := by
  unfold localSteps sweepSteps
  gcongr

theorem Shared.circuit {out : PieceTable G (expand a X)} {s : ℕ}
    (run : Shared enc k A X out s) (tree : Tree (cutRank G.edge) k univ)
    (surj : Function.Surjective a) (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (atoms : ∀ i, cutRank G.edge (expand a {i}) ≤ k) (pos : 1 ≤ k)
    (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
    {T : Terminal (cutRank G.edge ∘ expand a) k j} (ok : Ready T X) (given : points X ⊆ F) :
    Circuit enc (cutRank G.edge ∘ expand a) (550*k) A F X out
      (s*localSteps k (Fintype.card V)) := by
  classical
  have cap := Fintype.card_le_of_surjective a surj
  induction run with
  | @leaf S few =>
    have low : cutRank G.edge (expand a S) ≤ 35*k := by
      rcases ok with t|h
      · rcases S.eq_empty_or_nonempty with h|⟨x,m⟩
        · rw [h,show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
          apply (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height.trans
          simp
        have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simpa using t)
        rw [← eq]
        exact (atoms x).trans (by omega)
      exact h.2
    rw [one_mul]
    exact (small_cost tree pos live low atoms few given enc A).relax
      (steps_mono _ ((card_le_univ _).trans cap))
  | @fork S big B n rec ih =>
    obtain ⟨suit,low⟩ := ok.resolve_left (by omega)
    have cells := nextCell_valid T tree surj moves live pos big suit low
    let L := children G a k S
    let C := cache A B L
    let d := localSteps k (Fintype.card V)
    have parts (U) (m : U ∈ L) :
        Circuit enc (cutRank G.edge ∘ expand a) (550*k) A F U (C U) (n U*d) := by
      have sub : U ⊂ S ∧ T.Suitable U ∧ cutRank G.edge (expand a U) ≤ 35*k := by
        obtain ⟨x,h,rfl⟩ := mem_image.mp m
        obtain ⟨_,u,v,w,_⟩ := cells.valid x h
        exact ⟨u,v,w⟩
      have e : C U = B U := ite_eq_left m
      rw [e]
      exact ih U m (fun x u => live x (sub.1.1 u)) (.inr sub.2)
        ((image_mono (fun x => ({x} : Finset D)) sub.1.1).trans given)
    have body := (stage_cost tree pos live low surj moves suit big enc C).relax
      (steps_mono _ ((card_le_univ S).trans cap))
    have c := Circuit.store C L (fun U => n U*d) parts body
    rw [← sum_mul,← Nat.succ_mul] at c
    rw [add_comm 1]
    exact c

end Bank

end Rankwidth
end
