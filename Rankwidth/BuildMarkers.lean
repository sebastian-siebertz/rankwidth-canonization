module

public import Rankwidth.RealizeCode

/-! One minimization per code recovers the family and the ordered list, including any repeated tests. Membership in the full powerset definition need never be queried. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace MarkerOrder
variable {q : ℕ} {i : Index G (expand a X) q} {w : Code q}
  {J A : Finset V} {N : Matrix V V Bit}

open Classical

def generated (i : Index G (expand a X) q) (Y : Code q → Finset D) :=
  (univ.filter (Real i)).image Y

def readList (i : Index G (expand a X) q) (Y : Code q → Finset D) :=
  univ.toList.filterMap fun w => if Y w ∈ generated i Y then some (Y w) else none

omit [Fintype D] in
theorem generate (rank : cutRank G.edge (expand a X) = q) {B : Code q → Finset D}
    (best : ∀ w, LeastTest (cost i w) X (B w)) :
    generated i B = markerFamily G.edge a X := by
  ext Y
  constructor
  · intro m
    obtain ⟨w,p,rfl⟩ := mem_image.mp m
    obtain ⟨J,A,N,t,eq⟩ := realize_code rank (i := i) (mem_filter.mp p).2
    have h := best w
    refine member_marker.mpr ⟨J,A,N,t,h.sub,?_,?_⟩
    · intro Z z
      rw [eq _ h.sub,eq _ z]
      exact h.opt _ z
    intro Z z le
    rw [eq _ h.sub,eq _ z] at le
    exact h.least _ z le
  intro m
  obtain ⟨J,A,N,t,h⟩ := member_marker.mp m
  obtain ⟨w,re,eq⟩ := real_code rank i t
  have b := best w
  have l := h.opt _ b.sub
  rw [eq _ h.sub,eq _ b.sub] at l
  have r := b.opt _ h.sub
  refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,re⟩,Subset.antisymm (b.least _ h.sub l) ?_⟩
  apply h.least _ b.sub
  rwa [eq _ b.sub,eq _ h.sub]

theorem build (rank : cutRank G.edge (expand a X) = q) (i : Index G (expand a X) q) :
    ∃ B : Code q → Finset D,
      (∀ w, SFM.LocalSearch (cost i w) X (Fintype.card V+q) (B w)) ∧
      generated i B = markerFamily G.edge a X ∧
      readList i B = sequence i ∧ Fintype.card (Code q) = 2^(2*q^2+q) := by
  choose B run best using fun w => search i w
  have e := generate rank best
  refine ⟨B,run,e,?_,code_size q⟩
  unfold readList sequence
  congr 1
  funext w
  rw [e]
  split
  next inSet => exact (lookup_some.mpr ⟨inSet,best w⟩).symm
  next absent =>
    cases h : lookup i w with
    | none => rfl
    | some Y =>
      obtain ⟨m,l⟩ := lookup_some.mp h
      have u := best w
      have eq := Subset.antisymm (l.least _ u.sub (u.opt _ l.sub)) (u.least _ l.sub (l.opt _ u.sub))
      exact False.elim (absent (eq ▸ m))

end MarkerOrder

end Rankwidth
end
