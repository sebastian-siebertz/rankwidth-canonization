module

public import Rankwidth.TangleTests

/-! A short table of small sides answers all the questions needed to extract witnesses. A witness on the complementary side forces the separator found by the table to be small. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open Rankwidth.Metric

structure Oracle (f : Finset V → ℕ) (t : Tangle f j) (K : Finset (Finset V)) : Prop where
  yes : ∀ S ∈ K, t.small S
  reach : ∀ A : Finset V, A.card ≤ j+1 → ∀ S, t.small S → A ⊆ S →
    ∃ U ∈ K, A ⊆ U ∧ f U ≤ f S ∧ (f U = f S → S ⊆ U)

open Classical in
def smallTests (h : Connectivity f) (t : Tangle f j) := (tests h j).filter t.small

theorem oracle (h : Connectivity f) (zero : f ∅ = 0) (t : Tangle f j) :
    Oracle f t (smallTests h t) := by
  classical
  refine ⟨fun _ m => (mem_filter.mp m).2,?_⟩
  intro A size S small sub
  have low := t.low _ small
  obtain ⟨W,a,_,ca⟩ := t.witness_list h zero
  obtain ⟨Q,q,inc⟩ := (a Sᶜ ((h.symm S).le.trans low)).mp (fun m => (t.orient S low).mp m small)
  let i : Key V (j+1) := ⟨(A,Q),mem_product.mpr ⟨subset_mem (subset_univ _) size,
    subset_mem (subset_univ _) (ca _ q)⟩⟩
  let U := separator h i
  have cut : Minimum f (A ∪ Q) A U := separator_min h i
  have ok : S ∩ (A ∪ Q) = A := by
    ext x
    have := @sub x
    have other := @inc x
    simp only [mem_inter,mem_union,mem_compl] at other ⊢
    tauto
  have le := cut.optimal S ok
  have cap := le.trans low
  have left : A ⊆ U := cut.prescribed ▸ (show U ∩ (A ∪ Q) ⊆ U from inter_subset_left)
  have right : Q ⊆ Uᶜ := by
    intro x m
    apply mem_compl.mpr
    intro hit
    have yes : x ∈ U ∩ (A ∪ Q) := mem_inter.mpr ⟨hit,mem_union_right _ m⟩
    rw [cut.prescribed] at yes
    exact mem_compl.mp (inc m) (sub yes)
  have n := (a Uᶜ ((h.symm U).le.trans cap)).mpr ⟨Q,q,right⟩
  have sm : t.small U := Classical.byContradiction fun g => n ((t.orient U cap).mpr g)
  refine ⟨U,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,cap⟩,sm⟩,
    left,le,?_⟩
  intro eq
  exact separator_max h i ⟨ok,fun Y m => eq.ge.trans (cut.optimal Y m)⟩

variable {K : Finset (Finset V)} {t : Tangle f j}

def Free (K : Finset (Finset V)) (A : Finset V) := ∀ S ∈ K, ¬ A ⊆ S

def Outside (f : Finset V → ℕ) (K : Finset (Finset V)) (A : Finset V) (x : V) :=
  ∀ S ∈ K, A ⊆ S → f S = A.card → x ∉ S

theorem Oracle.cert (g : Oracle f t K) (size : A.card ≤ j+1) (free : Free K A) :
    ∀ S, t.small S → ¬ A ⊆ S := by
  intro S s inc
  obtain ⟨U,m,u,_⟩ := g.reach _ size _ s inc
  exact free U m u

theorem Oracle.next (g : Oracle f t K) (size : A.card ≤ j+1)
    (p : ClosedSides.Progress f t.small A) {x : V} (out : Outside f K A x) :
    ClosedSides.Progress f t.small (insert x A) := by
  intro S sm inc
  obtain ⟨hit,sub⟩ := insert_subset_iff.mp inc
  obtain ⟨U,m,u,l,eq⟩ := g.reach _ size _ sm sub
  have ge := p U (g.yes U m) u
  have diff : A.card < f S := by
    by_contra! less
    exact out U m u (by omega) (eq (by omega) hit)
  exact (card_insert_le x A).trans diff

end Slots

end Rankwidth
end
