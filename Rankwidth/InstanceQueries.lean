module

public import Rankwidth.TripleQuery

/-! The catalogue is available on exactly the atom instances used in the main hierarchy. Testing opposing witnesses followed by removing strict supersets gives precisely the sides contracted by the evaluation. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Titanic

theorem nested_order (M : Matrix V V Bit) (a : V → D) (B : Finset D) :
    contracted (cutRank M ∘ expand a) B = cutRank M ∘ expand (Tangle.collapse B ∘ a) := by
  funext S
  have eq : expand a (expand (Tangle.collapse B) S) =
      expand (Tangle.collapse B ∘ a) S := by ext; simp [mem_expand]
  exact congrArg (cutRank M) eq

def FromLists (f : Finset D → ℕ) (j : ℕ) (L : Lists D) (B S : Finset D) :=
  f S = j ∧ ∃ W ∈ L, ∃ Z ∈ L, ∃ U ∈ W, ∃ Q ∈ Z, MinSeparator f U Q B S

variable {f : Finset D → ℕ} {L : Lists D}

theorem Full.candidates (ok : Full f j L) (S B : Finset D) :
    FromLists f j L B S ↔ Candidate (code (f := f) (j := j)) B S := by
  constructor
  · rintro ⟨eq,W,w,Z,z,u⟩
    obtain ⟨t,rfl⟩ := (ok _).mp w
    obtain ⟨s,rfl⟩ := (ok _).mp z
    exact ⟨eq,t,s,u⟩
  rintro ⟨eq,t,s,u⟩
  exact ⟨eq,_,(ok _).mpr ⟨t,rfl⟩,_,(ok _).mpr ⟨s,rfl⟩,u⟩

theorem Full.chosen (h : Connectivity f) (zero : f ∅ = 0) (ok : Full f j L)
    (first : ∀ i < j, ∀ U, ¬ Distinguishes f i U) (S X : Finset D) :
    (FromLists f j L Xᶜ S ∧ ∀ Y, Y ⊂ S → ¬ FromLists f j L Xᶜ Y) ↔
      Chosen f j S ∧ S ⊆ X := by
  have order (U) (d : Distinguishes f j U) : j ≤ f U := by
    by_contra! less
    obtain ⟨⟨t,m⟩,u,n⟩ := d
    exact first _ less U ⟨⟨t.truncate h _ less.le,le_rfl,m⟩,u.truncate h _ less.le,fun h => n h.2⟩
  have dis : Disjoint S Xᶜ ↔ S ⊆ X :=
    ⟨fun d _ m => Classical.byContradiction fun n => disjoint_left.mp d m (mem_compl.mpr n),
      fun inc => disjoint_left.mpr fun _ m n => mem_compl.mp n (inc m)⟩
  simp only [ok.candidates,← dis]
  exact minimal_candidates _ h (fun t => (Slots.shorten h zero t).1) order

end Titanic

open Titanic

theorem Instance.tangle_query (tree : Tree (cutRank G.edge) k univ) (pos : 0 < k)
    (I : Instance (cutRank G.edge) k a X) (j : ℕ) :
    let f := cutRank G.edge ∘ expand a
    ∃ L answer n, Titanic.Plan (4*k) k j f L answer n ∧
      n ≤ max 1 (2 * Fintype.card D - 5) ∧ L.card ≤ max 1 (Fintype.card D - 2) ∧
      Full f j L ∧ (∀ W ∈ L, W.card ≤ 4^(j+1) ∧ ∀ U ∈ W, U.card ≤ j+1) ∧
      ((∀ i < j, ∀ U, ¬ Distinguishes f i U) → ∀ S,
        (FromLists f j L Xᶜ S ∧ ∀ Y, Y ⊂ S → ¬ FromLists f j L Xᶜ Y) ↔ Chosen f j S ∧ S ⊆ X) := by
  let f := cutRank G.edge ∘ expand a
  have h : Connectivity f := (cutRank_connectivity G.edge G.sym).contract a
  have zero : f ∅ = 0 := by
    change cutRank G.edge (expand a ∅) = 0
    rw [show expand a ∅ = ∅ by ext; simp [mem_expand],cutRank]
    simpa using (rectangle G.edge ∅ ∅ᶜ).rank_le_card_height
  obtain ⟨L,u,n,p⟩ := plan_exists h zero (atom_branch tree pos I) k j
  obtain ⟨ok,_,cap⟩ := p.correct h zero
  refine ⟨L,u,n,p,cap,ok.size h zero,ok,?_,fun first S => ok.chosen h zero first S X⟩
  intro W m
  obtain ⟨t,rfl⟩ := (ok W).mp m
  exact (Slots.shorten h zero t).2

end Rankwidth
end
