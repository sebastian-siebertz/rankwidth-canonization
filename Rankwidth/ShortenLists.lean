module

public import Rankwidth.LiftWitness

/-! The witness recursion only asks whether a small side contains a set and which points can be added without increasing the order. Both tests reduce to one greatest minimum separator per disjoint witness. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open ClosedSides
variable {W : Finset (Finset V)} {t : Tangle f j}

open Classical
def allSmall (t : Tangle f j) := univ.filter t.small

theorem full_oracle (t : Tangle f j) : Oracle f t (allSmall t) := by
  refine ⟨fun _ m => (mem_filter.mp m).2,?_⟩
  intro A _ S sm inc
  exact ⟨S,mem_filter.mpr ⟨mem_univ _,sm⟩,inc,le_rfl,fun _ => Subset.refl _⟩

def sep (h : Connectivity f) (A B : Finset V) :=
  (maximum_separator h (A ∪ B) A subset_union_left).choose

def lookup (h : Connectivity f) (j : ℕ) (W : Finset (Finset V)) (A : Finset V) :=
  ((W.filter (Disjoint A)).image (sep h A)).filter fun U => f U ≤ j

theorem lookup_size (h : Connectivity f) (j : ℕ) (W : Finset (Finset V)) (A : Finset V) :
    (lookup h j W A).card ≤ W.card :=
  (card_filter_le _ _).trans (card_image_le.trans (card_filter_le _ _))

theorem lookup_sound (h : Connectivity f) (ok : Witnesses t W) (m : X ∈ lookup h j W A) :
    X ∈ allSmall t := by
  obtain ⟨m,low⟩ := mem_filter.mp m
  obtain ⟨B,r,rfl⟩ := mem_image.mp m
  obtain ⟨u,d⟩ := mem_filter.mp r
  have cut : Minimum f (A ∪ B) A (sep h A B) :=
    (maximum_separator h (A ∪ B) A subset_union_left).choose_spec.1
  have sub : B ⊆ (sep h A B)ᶜ := by
    intro x hit
    apply mem_compl.mpr
    intro y
    have z := mem_inter.mpr ⟨y,mem_union_right A hit⟩
    rw [cut.prescribed] at z
    exact disjoint_left.mp d z hit
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have n := (ok _ ((h.symm _).le.trans low)).mpr ⟨B,u,sub⟩
  exact Classical.byContradiction fun g => n ((t.orient _ low).mpr g)

theorem lookup_complete (h : Connectivity f) (ok : Witnesses t W) (m : X ∈ allSmall t)
    (sub : A ⊆ X) :
    ∃ U ∈ lookup h j W A, A ⊆ U ∧ f U ≤ f X ∧ (f U = f X → X ⊆ U) := by
  have sm := (mem_filter.mp m).2
  have low := t.low _ sm
  obtain ⟨B,r,inc⟩ := (ok _ ((h.symm X).le.trans low)).mp (fun n => (t.orient _ low).mp n sm)
  have d : Disjoint A B := disjoint_left.mpr fun _ l q => mem_compl.mp (inc q) (sub l)
  have e : X ∩ (A ∪ B) = A := by
    ext x
    have := @sub x
    have other := @inc x
    simp only [mem_inter,mem_union,mem_compl] at other ⊢
    tauto
  have cut := (maximum_separator h (A ∪ B) A subset_union_left).choose_spec
  have le := cut.1.optimal _ e
  refine ⟨sep h A B,mem_filter.mpr ⟨mem_image.mpr ⟨B,mem_filter.mpr ⟨r,d⟩,rfl⟩,
    le.trans low⟩,?_,le,fun eq => cut.2 X ⟨e,fun Y m => eq.ge.trans (cut.1.optimal Y m)⟩⟩
  exact cut.1.prescribed.ge.trans inter_subset_left

theorem free_iff (h : Connectivity f) (ok : Witnesses t W) (A : Finset V) :
    Free (allSmall t) A ↔ Free (lookup h j W A) A := by
  refine ⟨fun l U m => l U (lookup_sound h ok m),?_⟩
  intro r X m inc
  obtain ⟨U,u,p,_⟩ := lookup_complete h ok m inc
  exact r U u p

theorem outside_iff (h : Connectivity f) (ok : Witnesses t W) (good : Progress f t.small A)
    (x : V) : Outside f (allSmall t) A x ↔ Outside f (lookup h j W A) A x := by
  refine ⟨fun l U m => l U (lookup_sound h ok m),?_⟩
  intro r X m inc eq hit
  obtain ⟨U,u,p,l,sub⟩ := lookup_complete h ok m inc
  have := good U (mem_filter.mp (lookup_sound h ok u)).2 p
  exact r U u p (by omega) (sub (by omega) hit)

theorem shorten (h : Connectivity f) (zero : f ∅ = 0) (t : Tangle f j) :
    let U := read f (allSmall t) (2*j+1) ∅ ∅
    Witnesses t U ∧ U.card ≤ 4^(j+1) ∧ ∀ S ∈ U, S.card ≤ j+1 :=
  (full_oracle t).witnesses h zero

end Slots

end Rankwidth
end
