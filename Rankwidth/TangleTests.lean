module

public import Rankwidth.SlotDecisions

/-! For two opposite witnesses any minimum separator distinguishes the tangles. Consequently one separator for each pair suffices to tell all tangles apart. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open Rankwidth.Metric

theorem maximum_separator (h : Connectivity f) (J P : Finset V) (sub : P ⊆ J) :
    ∃ S, Minimum f J P S ∧ ∀ T, Minimum f J P T → T ⊆ S := by
  classical
  obtain ⟨U,u,_⟩ := leastSide_exists h sub
  let L := univ.filter (Minimum f J P)
  obtain ⟨S,m,maxi⟩ := exists_max_image L card
    ⟨U,mem_filter.mpr ⟨mem_univ _,u.toMinimum⟩⟩
  have good := (mem_filter.mp m).2
  refine ⟨S,good,?_⟩
  intro T ok
  have le := maxi _ (mem_filter.mpr ⟨mem_univ _,good.join h ok⟩)
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left le).ge

def separator (h : Connectivity f) (i : Key V j) :=
  (maximum_separator h (i.val.1 ∪ i.val.2) i.val.1 subset_union_left).choose

theorem separator_min (h : Connectivity f) (i : Key V j) :
    Minimum f (i.val.1 ∪ i.val.2) i.val.1 (separator h i) :=
  (maximum_separator h (i.val.1 ∪ i.val.2) i.val.1 subset_union_left).choose_spec.1

theorem separator_max (h : Connectivity f) (i : Key V j)
    (m : Minimum f (i.val.1 ∪ i.val.2) i.val.1 X) : X ⊆ separator h i :=
  (maximum_separator h (i.val.1 ∪ i.val.2) i.val.1 subset_union_left).choose_spec.2 X m

def tests (h : Connectivity f) (j : ℕ) :=
  (univ.image (separator h (j := j+1))).filter fun S => f S ≤ j

theorem tests_bound (h : Connectivity f) (j : ℕ) :
    (tests h j).card ≤ cap V (j+1) := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_univ]
  apply (key_count _ _).trans
  exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)

theorem separates (h : Connectivity f) (zero : f ∅ = 0) {t u : Tangle f j}
    (l : t.small X) (r : ¬ u.small X) : ∃ S ∈ tests h j, t.small S ∧ ¬ u.small S := by
  have low := t.low _ l
  obtain ⟨W,a,_,ca⟩ := t.witness_list h zero
  obtain ⟨Z,b,_,cb⟩ := u.witness_list h zero
  obtain ⟨Q,q,inc⟩ := (a Xᶜ ((h.symm X).le.trans low)).mp (fun m => (t.orient X low).mp m l)
  obtain ⟨P,p,sub⟩ := (b X low).mp r
  let i : Key V (j+1) := ⟨(P,Q),mem_product.mpr ⟨subset_mem (subset_univ _) (cb _ p),
    subset_mem (subset_univ _) (ca _ q)⟩⟩
  let S := separator h i
  have cut : Minimum f (P ∪ Q) P S := separator_min h i
  have ok : X ∩ (P ∪ Q) = P := by
    ext x
    have := @sub x
    have other := @inc x
    simp only [mem_inter,mem_union,mem_compl] at other ⊢
    tauto
  have le := (cut.optimal X ok).trans low
  have left : P ⊆ S := cut.prescribed ▸ (show S ∩ (P ∪ Q) ⊆ S from inter_subset_left)
  have right : Q ⊆ Sᶜ := by
    intro x m
    apply mem_compl.mpr
    intro hit
    have yes : x ∈ S ∩ (P ∪ Q) := mem_inter.mpr ⟨hit,mem_union_right _ m⟩
    rw [cut.prescribed] at yes
    exact mem_compl.mp (inc m) (sub yes)
  have n := (a Sᶜ ((h.symm S).le.trans le)).mpr ⟨Q,q,right⟩
  exact ⟨S,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,le⟩,
    Classical.byContradiction (fun g => n ((t.orient S le).mpr g)),(b S le).mpr ⟨P,p,left⟩⟩

theorem determined (h : Connectivity f) (zero : f ∅ = 0) {t u : Tangle f j}
    (agree : ∀ S ∈ tests h j, t.small S ↔ u.small S) : t = u := by
  apply Tangle.ext_small
  intro X
  constructor
  · intro l
    by_contra n
    obtain ⟨S,m,g,bad⟩ := separates h zero l n
    exact bad ((agree S m).mp g)
  intro r
  by_contra n
  obtain ⟨S,m,g,bad⟩ := separates h zero r n
  exact bad ((agree S m).mpr g)

end Slots

end Rankwidth
end
