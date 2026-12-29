module

public import Rankwidth.Markers
public import Rankwidth.Suitable

/-! Section 6.2. A functional on the port space is stored by its value
at every vertex in the piece. These vectors form the column space of
the cut matrix. This representation uses no choice of basis. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Module
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  (M : Matrix V V Bit) (H : Finset V)

abbrev Patterns := (rectangle M H Hᶜ).mulVecLin.range

theorem patterns_dim : finrank Bit (Patterns M H) = cutRank M H :=
  Matrix.finrank_range_mulVecLin _

theorem patterns_card : Nat.card (Patterns M H) = 2 ^ cutRank M H := by
  let : Fintype (Patterns M H) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Bit),
    show Fintype.card Bit = 2 from ZMod.card 2]
  rw [patterns_dim]

def restrictPattern {S : Finset V} (sub : S ⊆ H) :
    Patterns M H →ₗ[Bit] (↥S → Bit) :=
  (LinearMap.funLeft Bit Bit (fun x : S => (⟨x,sub x.property⟩ : H))).comp
    (Patterns M H).subtype

theorem restrict_dim {S : Finset V} (sub : S ⊆ H) :
    finrank Bit (restrictPattern M H sub).range = (rectangle M S Hᶜ).rank := by
  rw [restrictPattern,LinearMap.range_comp,Submodule.range_subtype]
  unfold Patterns
  rw [← LinearMap.range_comp]
  exact Matrix.finrank_range_mulVecLin (rectangle M S Hᶜ)

/-- The basis ports give distinct words to all functionals. -/
theorem pattern_words {B : Finset V} (sub : B ⊆ H)
    (basis : (rectangle M B Hᶜ).rank = cutRank M H) :
    Function.Injective (restrictPattern M H sub) := by
  rw [← LinearMap.ker_eq_bot]
  apply Submodule.finrank_eq_zero.mp
  have t := (restrictPattern M H sub).finrank_range_add_finrank_ker
  rw [restrict_dim,basis] at t
  rw [patterns_dim] at t
  omega

theorem pattern_vanishes {S : Finset V} (sub : S ⊆ H)
    (low : cutRank M S < cutRank M H) :
    ∃ p : Patterns M H, p ≠ 0 ∧ restrictPattern M H sub p = 0 := by
  by_contra! no
  have inj : Function.Injective (restrictPattern M H sub) := by
    intro x y e
    by_contra ne
    exact no _ (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  have eq := LinearMap.finrank_range_of_inj inj
  rw [restrict_dim] at eq
  rw [patterns_dim] at eq
  have le : (rectangle M S Hᶜ).rank ≤ cutRank M S :=
    rectangle_mono M (Subset.refl _) (compl_subset_compl.mpr sub)
  omega

variable (a : V → D) (X : Finset D)

def flat (p : Patterns M (expand a X)) : Finset D := by
  classical
  exact X.filter fun i => ∀ x : ↥(expand a X), a x = i → p.val x = 0

theorem flat_proper {p : Patterns M (expand a X)} (nz : p ≠ 0) :
    flat M a X p ⊂ X := by
  refine ⟨filter_subset _ _,fun h => nz ?_⟩
  apply Subtype.ext
  funext x
  exact (mem_filter.mp (h (mem_expand.mp x.property))).2 x rfl

omit [DecidableEq V] in
theorem expand_mono {Y : Finset D} (sub : Y ⊆ X) : expand a Y ⊆ expand a X :=
  fun _ m => mem_expand.mpr (sub (mem_expand.mp m))

theorem flat_exists {Y : Finset D} (sub : Y ⊆ X)
    (low : cutRank M (expand a Y) < cutRank M (expand a X)) :
    ∃ p : Patterns M (expand a X), p ≠ 0 ∧ Y ⊆ flat M a X p := by
  obtain ⟨p,nz,z⟩ := pattern_vanishes M _ (expand_mono a X sub) low
  refine ⟨p,nz,?_⟩
  intro i hi
  refine mem_filter.mpr ⟨sub hi,?_⟩
  intro x e
  have m : (x : V) ∈ expand a Y := mem_expand.mpr (e.symm ▸ hi)
  exact congrFun z ⟨x,m⟩

end Rankwidth
end
