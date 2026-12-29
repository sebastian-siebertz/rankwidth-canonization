module

public import Rankwidth.TangleContract

/-! Split the family at a cheapest disagreement. Each side gives an injective restriction to a smaller ground set, so the two induction bounds add up. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Tangle

def Cheapest (f : Finset V → ℕ) (j : ℕ) (B : Finset V) :=
  Distinguishes f j B ∧ ∀ S, Distinguishes f j S → f B ≤ f S

theorem Cheapest.flip (h : Connectivity f) (best : Cheapest f j B) : Cheapest f j Bᶜ := by
  obtain ⟨⟨t,l⟩,u,r⟩ := best.1
  have low := t.low _ l
  exact ⟨⟨⟨u,(u.orient _ low).mpr r⟩,t,fun m => (t.orient _ low).mp m l⟩,
    fun S d => (h.symm B).le.trans (best.2 S d)⟩

theorem Cheapest.size (best : Cheapest f j B) : 2 ≤ B.card := by
  obtain ⟨⟨t,l⟩,u,r⟩ := best.1
  by_contra! less
  exact r (u.tiny (by omega) (t.low _ l))

theorem Cheapest.firm (best : Cheapest f j B) : Firm f B := by
  obtain ⟨⟨t,l⟩,u,r⟩ := best.1
  have low := t.low _ l
  have part (S : Finset V) (lt : f (S ∩ B) < f B) : u.small (S ∩ B) := by
    by_contra m
    exact lt.not_ge (best.2 _ ⟨⟨t,t.down l (lt.le.trans low) inter_subset_right⟩,u,m⟩)
  intro S
  by_contra! no
  apply r (u.cover (part _ no.1) (part _ no.2) low _)
  intro x m
  by_cases hit : x ∈ S
  · exact mem_union_left _ (mem_inter.mpr ⟨hit,m⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr hit,m⟩)

theorem number (h : Connectivity f) (W : Finset (Tangle f j)) :
    W.card ≤ max 1 (Fintype.card V - 2) := by
  classical
  suffices strong : ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ},
      Fintype.card V = n → Connectivity f → ∀ W : Finset (Tangle f j),
      W.card ≤ max 1 (n-2) from strong _ rfl h W
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ f size conn W
    let C := univ.filter (Distinguishes f j)
    by_cases ne : C.Nonempty
    · obtain ⟨B,m,least⟩ := exists_min_image C f ne
      have best : Cheapest f j B :=
        ⟨(mem_filter.mp m).2,fun S d => least S (mem_filter.mpr ⟨mem_univ _,d⟩)⟩
      have step (A : Finset V) (ch : Cheapest f j A) :
          (W.filter (fun t => t.small A)).card ≤ Aᶜ.card - 1 := by
        let L := W.filter (fun t => t.small A)
        let g (t : ↥L) := t.val.restrict (B := A) (mem_filter.mp t.property).2
        have inj : Function.Injective g := fun t u eq =>
          Subtype.ext (restrict_injective conn ch.firm _ _ eq)
        have count : (L.attach.image g).card = L.card := by
          rw [card_image_of_injective _ inj,card_attach]
        have lo := ch.size
        have hi := (ch.flip conn).size
        have eq : Fintype.card (Option ↥(Aᶜ)) = Aᶜ.card + 1 := by rw [Fintype.card_option,Fintype.card_coe]
        have sum := card_add_card_compl A
        have below := ih _ (show Aᶜ.card + 1 < n by omega) eq (conn.contract (collapse A))
          (L.attach.image g)
        rw [count] at below
        change L.card ≤ _
        omega
      have l := step B best
      have r := step Bᶜ (best.flip conn)
      have low : f B ≤ j := by obtain ⟨t,m⟩ := best.1.1; exact t.low _ m
      have eq : W.filter (fun t => t.small Bᶜ) = W.filter (fun t => ¬ t.small B) :=
        filter_congr fun t _ => t.orient B low
      rw [eq,compl_compl] at r
      have sum := card_filter_add_card_filter_not (s := W) (fun t => t.small B)
      have := card_add_card_compl B
      have := best.size
      have := (best.flip conn).size
      omega
    · apply le_trans _ (le_max_left _ _)
      apply card_le_one.mpr
      intro t _ u _
      apply ext_small
      intro S
      exact ⟨fun l => Classical.byContradiction fun r =>
        ne ⟨S,mem_filter.mpr ⟨mem_univ _,⟨t,l⟩,u,r⟩⟩,
        fun r => Classical.byContradiction fun l => ne ⟨S,mem_filter.mpr ⟨mem_univ _,⟨u,r⟩,t,l⟩⟩⟩


theorem catalogue (h : Connectivity f) (zero : f ∅ = 0) (j : ℕ) :
    ∃ (L : Finset (Tangle f j)) (W : Tangle f j → Finset (Finset V)),
      (∀ t, t ∈ L) ∧ L.card ≤ max 1 (Fintype.card V - 2) ∧
        ∀ t, Witnesses t (W t) ∧ (W t).card ≤ 4^(j+1) ∧ ∀ U ∈ W t, U.card ≤ j+1 := by
  classical
  have inj : Function.Injective (Tangle.small (f := f) (j := j)) := by
    intro t u e
    exact ext_small (fun S => by rw [e])
  have : Finite (Tangle f j) := Finite.of_injective _ inj
  let _ := Fintype.ofFinite (Tangle f j)
  choose W spec using fun t : Tangle f j => t.witness_list h zero
  exact ⟨univ,W,mem_univ,number h _,spec⟩

end Tangle

end Rankwidth
end
