module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Tauto

/-! Symmetric submodular orders and prescribed marker cuts (Sections 4 and 5). -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Connectivity (f : Finset V → ℕ) : Prop where
  symm : ∀ X, f Xᶜ = f X
  submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

variable {f : Finset V → ℕ}

theorem Connectivity.posi (h : Connectivity f) (X Y : Finset V) :
    f (X \ Y) + f (Y \ X) ≤ f X + f Y := by
  have e : Y \ X = (X ∪ Yᶜ)ᶜ := by ext; simp; tauto
  rw [e, h.symm, sdiff_eq_inter_compl]
  simpa only [h.symm] using h.submod X Yᶜ

/-- All feasible cuts have the same intersection with the marker set. -/
structure Minimum (f : Finset V → ℕ) (J A C : Finset V) : Prop where
  prescribed : C ∩ J = A
  optimal : ∀ D, D ∩ J = A → f C ≤ f D

structure LeastSide (f : Finset V → ℕ) (J A C : Finset V) : Prop
    extends Minimum f J A C where
  least : ∀ D, Minimum f J A D → C ⊆ D

variable {J A C D : Finset V}

theorem Minimum.meet (h : Connectivity f) (c : Minimum f J A C)
    (d : Minimum f J A D) : Minimum f J A (C ∩ D) := by
  have eqU : (C ∪ D) ∩ J = A := by
    rw [union_inter_distrib_right, c.prescribed, d.prescribed, union_self]
  constructor
  · rw [inter_assoc, d.prescribed, ← c.prescribed, ← inter_assoc, inter_self]
  · intro E he
    have := h.submod C D
    have := c.optimal _ eqU
    have := d.optimal E he
    omega

/-- The extra minimization of cardinality forces the unique least side. -/
theorem leastSide_exists (h : Connectivity f) (sub : A ⊆ J) :
    ∃! C, LeastSide f J A C := by
  classical
  let F := univ.filter (fun D : Finset V => D ∩ J = A)
  have mem : ∀ D, D ∈ F ↔ D ∩ J = A := by simp [F]
  obtain ⟨B,hB,hmin⟩ := F.exists_min_image f
    ⟨A, (mem A).mpr (inter_eq_left.mpr sub)⟩
  let G := univ.filter (Minimum f J A)
  have mg : ∀ D, D ∈ G ↔ Minimum f J A D := by simp [G]
  obtain ⟨X,hX,hcard⟩ := G.exists_min_image Finset.card
    ⟨B, (mg B).mpr ⟨(mem B).mp hB, fun D hd => hmin D ((mem D).mpr hd)⟩⟩
  have mx := (mg X).mp hX
  have lx : LeastSide f J A X := by
    refine ⟨mx, fun D hd => ?_⟩
    have bound := hcard _ ((mg _).mpr (Minimum.meet h mx hd))
    have eq := eq_of_subset_of_card_le inter_subset_left bound
    exact (eq ▸ (inter_subset_right (s₁ := X) (s₂ := D)) : X ⊆ D)
  exact ⟨X, lx, fun D hd => Subset.antisymm (hd.least X mx) (lx.least D hd.toMinimum)⟩

/-- No tie breaking is needed for the nonincrease property. -/
theorem Minimum.clip (c : Minimum f J A C) (h : Connectivity f)
    {S : Finset V} (hs : S ⊆ Jᶜ) :
    f (S ∩ C) ≤ f S ∧ f (S \ C) ≤ f S := by
  have add : (S ∪ C) ∩ J = A := by
    rw [← c.prescribed]
    ext x
    have : x ∈ S → x ∉ J := fun m => mem_compl.mp (hs m)
    simp only [mem_inter, mem_union]; tauto
  have rem : (C \ S) ∩ J = A := by
    rw [← c.prescribed]
    ext x
    have : x ∈ S → x ∉ J := fun m => mem_compl.mp (hs m)
    simp only [mem_inter, mem_sdiff]; tauto
  have := c.optimal _ add
  have := c.optimal _ rem
  have := h.submod S C
  have := h.posi S C
  omega

/-- A low-order witness placing enough independent markers on both sides
forces a strict drop. The witness need not be the chosen minimizer. -/
theorem Minimum.drop (c : Minimum f J A C) (h : Connectivity f)
    {k : ℕ} (big : 3*k < f Jᶜ) (w : D ∩ J = A) (low : f D ≤ k)
    (left : f Jᶜ ≤ 3 * f A) (right : f Jᶜ ≤ 3 * f (J \ A)) :
    f (Jᶜ ∩ C) ≤ 2 * f Jᶜ / 3 + k ∧ f (Jᶜ \ C) ≤ 2 * f Jᶜ / 3 + k ∧
    2 * f Jᶜ / 3 + k < f Jᶜ := by
  have e : (Jᶜ ∪ C)ᶜ = J \ A := by rw [← c.prescribed]; ext; simp
  have e' : C \ Jᶜ = A := by simp [c.prescribed]
  have p := h.posi Jᶜ C
  rw [e'] at p
  have s := h.submod Jᶜ C
  rw [← h.symm (Jᶜ ∪ C), e] at s
  have := c.optimal D w
  omega

omit [Fintype V] in
/-- Least cuts commute with any order-preserving relabeling of the ground set. -/
theorem LeastSide.transport {W : Type} [DecidableEq W]
    {g : Finset W → ℕ} (e : V ≃ W)
    (inv : ∀ X, g (X.map e.toEmbedding) = f X) (c : LeastSide f J A C) :
    LeastSide g (J.map e.toEmbedding) (A.map e.toEmbedding) (C.map e.toEmbedding) := by
  have back (Y : Finset W) :
      (Y.map e.symm.toEmbedding).map e.toEmbedding = Y := by
    ext; simp [mem_map_equiv]
  have pull (Y : Finset W) (hy : Y ∩ J.map e.toEmbedding = A.map e.toEmbedding) :
      Y.map e.symm.toEmbedding ∩ J = A := by
    apply map_injective e.toEmbedding
    rw [map_inter, back, hy]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← map_inter, c.prescribed]
  · intro Y hy
    have q := c.optimal _ (pull Y hy)
    rwa [← inv, ← inv, back] at q
  · intro Y hy
    have my : Minimum f J A (Y.map e.symm.toEmbedding) := by
      refine ⟨pull Y hy.prescribed, fun X hx => ?_⟩
      rw [← inv, ← inv, back]
      exact hy.optimal _ (by rw [← map_inter, hx])
    simpa only [back] using (map_subset_map (f := e.toEmbedding)).mpr (c.least _ my)

end Rankwidth
