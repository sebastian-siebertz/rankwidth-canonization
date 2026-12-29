module

public import Rankwidth.Hyperplanes
public import Rankwidth.Balance

/-! The integer objective in Section 6.2. The optimization is specified
by inequalities, so there is no dependence on an implementation's order
of enumeration. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D : Type} [DecidableEq D] {f : Finset D → ℕ} {X H Y : Finset D}

def reward (f : Finset D → ℕ) (X Y : Finset D) : ℤ :=
  128 * (f X + 1 : ℤ) * Y.card - X.card * (f Y : ℤ)

structure Best (f : Finset D → ℕ) (X H Y : Finset D) : Prop where
  inside : Y ⊆ H
  top : ∀ Z ⊆ H, reward f X Z ≤ reward f X Y
  largest : ∀ Z ⊆ H, reward f X Y ≤ reward f X Z → Z ⊆ Y

variable [Fintype D]

theorem best_exists (h : Connectivity f) (X H : Finset D) : ∃! Y, Best f X H Y := by
  classical
  obtain ⟨B,hb,m⟩ := H.powerset.exists_max_image (reward f X) ⟨H,mem_powerset.mpr (Subset.refl _)⟩
  let F := H.powerset.filter fun Z => reward f X Z = reward f X B
  obtain ⟨A,a,largest⟩ := F.exists_max_image card ⟨B,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨af,eq⟩ := mem_filter.mp a
  have inside := mem_powerset.mp af
  have top (Y) (s : Y ⊆ H) := (m Y (mem_powerset.mpr s)).trans_eq eq.symm
  have best : Best f X H A := by
    refine ⟨inside,top,?_⟩
    intro Y sub tie
    have le := top _ (inter_subset_left.trans (show A ⊆ H from inside) : A ∩ Y ⊆ H)
    have cap := top _ (union_subset inside sub)
    have high : reward f X A ≤ reward f X (A ∪ Y) := by
      have count : ((A ∪ Y).card : ℤ) + (A ∩ Y).card = A.card + (Y.card : ℤ) := by
        exact_mod_cast card_union_add_card_inter A Y
      have low : (f (A ∩ Y) : ℤ) + f (A ∪ Y) ≤ f A + (f Y : ℤ) := by
        exact_mod_cast h.submod A Y
      have one := congrArg (fun z : ℤ => 128*((f X : ℤ)+1)*z) count
      have two := mul_le_mul_of_nonneg_left low (show (0:ℤ) ≤ X.card by positivity)
      unfold reward at le tie ⊢
      linarith
    have e := largest _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset inside sub),
      (le_antisymm cap high).trans eq⟩)
    exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left e).symm
  exact ⟨A,best,fun Z z => Subset.antisymm
    (best.largest _ z.inside (z.top _ inside)) (z.largest _ inside (top _ z.inside))⟩

omit [Fintype D] [DecidableEq D] in
theorem Best.order (best : Best f X H Y) (zero : f ∅ = 0)
    (pos : X.Nonempty) (sub : H ⊆ X) : f Y ≤ 128*(f X+1) := by
  have lo := best.top _ (empty_subset H)
  simp only [reward,zero,card_empty,Nat.cast_zero,mul_zero,sub_zero] at lo
  have cap : (Y.card : ℤ) ≤ X.card := by exact_mod_cast card_le_card (best.inside.trans sub)
  have bound := mul_le_mul_of_nonneg_left cap (show (0:ℤ) ≤ 128*((f X : ℤ)+1) by positivity)
  have t : (0:ℤ) < X.card := by exact_mod_cast card_pos.mpr pos
  have r : (f Y : ℤ) ≤ 128*(f X + 1 : ℤ) := by
    apply le_of_mul_le_mul_left _ t
    linarith
  exact_mod_cast r

omit [Fintype D] [DecidableEq D] in
theorem Best.empty (best : Best f X H ∅) (pos : X.Nonempty) (sub : Y ⊆ H)
    (mass : X.card ≤ 128*Y.card) : f X < f Y := by
  by_contra! less
  have lo := best.top Y sub
  simp only [reward,card_empty,Nat.cast_zero,mul_zero] at lo
  have cap : (X.card : ℤ) ≤ 128*Y.card := by exact_mod_cast mass
  have t : (0:ℤ) < X.card := by exact_mod_cast card_pos.mpr pos
  have one := mul_le_mul_of_nonneg_left cap (show (0:ℤ) ≤ (f X : ℤ)+1 by positivity)
  have two := Nat.mul_le_mul_left X.card less
  have three : (X.card : ℤ) * f Y ≤ X.card * (f X : ℤ) := by exact_mod_cast two
  have four : (0:ℤ) ≤ X.card * (f ∅ : ℤ) := by positivity
  linarith

variable {V : Type} [DecidableEq V] [Fintype V] (M : Matrix V V Bit) (a : V → D)

omit [Fintype D] in
theorem failed_search (pos : X.Nonempty)
    (none : ∀ p : Patterns M (expand a X), p ≠ 0 →
      Best (cutRank M ∘ expand a) X (flat M a X p) ∅)
    (Y : Finset D) (sub : Y ⊆ X) (mass : X.card ≤ 128*Y.card) :
    cutRank M (expand a X) ≤ cutRank M (expand a Y) := by
  by_contra! low
  obtain ⟨p,nz,s⟩ := flat_exists M a X sub low
  exact low.not_ge ((none p nz).empty pos s mass).le

end Rankwidth
end
