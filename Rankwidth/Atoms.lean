module

public import Rankwidth.Tree

/-! Section 5 with contracted active atoms. Pick one representative
per atom inside Y and leave every vertex outside Y fixed. Index sets
may contain irrelevant nonrepresentatives. Expanding them discards these. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ}
  {Y : Finset V} {a : V → V}

/-- The exact interface to the rounding argument of Lemma 4.3(i). -/
structure Rounding (f : Finset V → ℕ) (a : V → V) (Y : Finset V) : Prop where
  inside : ∀ x ∈ Y, a x ∈ Y
  fixed : ∀ x ∉ Y, a x = x
  round : ∀ D, ∃ U, f (expand a U) ≤ f D ∧ U ∩ Yᶜ = D ∩ Yᶜ

theorem Rounding.out (r : Rounding f a Y) {S : Finset V} (hs : S ⊆ Yᶜ) :
    expand a S = S := by
  ext x
  rw [mem_expand]
  by_cases h : x ∈ Y
  · have no : ∀ z ∈ Y, z ∉ S := fun _ hz m => mem_compl.mp (hs m) hz
    simp [no x h,no _ (r.inside x h)]
  · rw [r.fixed _ h]

theorem Rounding.full (r : Rounding f a Y) : expand a Y = Y := by
  ext x
  rw [mem_expand]
  by_cases h : x ∈ Y
  · simp [r.inside x h,h]
  · rw [r.fixed _ h]

theorem Rounding.sub (r : Rounding f a Y) {S : Finset V} (hs : S ⊆ Y) :
    expand a S ⊆ Y := by
  intro x hx
  by_contra h
  have t := hs (mem_expand.mp hx)
  rw [r.fixed _ h] at t
  exact h t

/-- An elementary merge. If the two traces cannot both have smaller
order, one of the two ways of moving the whole atom works. -/
theorem round_step (h : Connectivity f) (D B : Finset V)
    (split : f B ≤ f (D ∩ B) ∨ f B ≤ f (B \ D)) :
    f (D ∪ B) ≤ f D ∨ f (D \ B) ≤ f D := by
  have := h.submod D B
  have := h.posi D B
  omega

theorem round_step_strict (h : Connectivity f) (D B : Finset V)
    (split : f B < f (D ∩ B) ∨ f B < f (B \ D)) :
    f (D ∪ B) < f D ∨ f (D \ B) < f D := by
  have := h.submod D B
  have := h.posi D B
  omega

/-- Membership in D is constant throughout B. -/
def Whole (D B : Finset V) := ∀ x ∈ B, ∀ y ∈ B, x ∈ D ↔ y ∈ D

/-- History of active merges, recorded by the local strict inequality
in Lemma 4.3. We need the inequality only for cuts respecting the children. -/
inductive Active (f : Finset V → ℕ) : Finset V → Prop
  | point (v : V) : Active f {v}
  | merge (B : Finset V) (parts : Finset (Finset V))
      (sub : ∀ X ∈ parts, X ⊆ B)
      (child : ∀ X ∈ parts, Active f X)
      (strict : ∀ D, (∀ X ∈ parts, Whole D X) → ¬ Whole D B →
        f B < f (D ∩ B) ∨ f B < f (B \ D)) : Active f B

/-- A minimum cut with fixed exterior respects every active atom inside
the piece. This bypasses an explicit traversal of the contraction forest. -/
theorem Active.whole {D A B : Finset V} (t : Active f B)
    (h : Connectivity f) (c : Minimum f Yᶜ A D) (sub : B ⊆ Y) : Whole D B := by
  induction t with
  | point v => simp [Whole]
  | merge B parts below _ strict ih =>
    by_contra split
    have ch := strict D (fun X hx => ih X hx ((below X hx).trans sub)) split
    have eq1 : (D ∪ B) ∩ Yᶜ = A := by
      rw [← c.prescribed]
      ext x
      have : x ∈ B → x ∈ Y := fun z => sub z
      simp only [mem_inter,mem_union,mem_compl]
      tauto
    have eq2 : (D \ B) ∩ Yᶜ = A := by
      rw [← c.prescribed]
      ext x
      have : x ∈ B → x ∈ Y := fun z => sub z
      simp only [mem_inter,mem_sdiff,mem_compl]
      tauto
    have := c.optimal _ eq1
    have := c.optimal _ eq2
    have := round_step_strict h D B ch
    omega

theorem rounding_of_active (h : Connectivity f)
    (fix : ∀ x ∉ Y, a x = x)
    (hist : ∀ x ∈ Y, ∃ B ⊆ Y, Active f B ∧ x ∈ B ∧ a x ∈ B) :
    Rounding f a Y := by
  refine ⟨?_,fix,?_⟩
  · intro x hx
    obtain ⟨_,sub,_,_,ha⟩ := hist x hx
    exact sub ha
  · intro D
    obtain ⟨U,hu,_⟩ := leastSide_exists h (inter_subset_right (s₁ := D) (s₂ := Yᶜ))
    have same : expand a U = U := by
      ext x
      rw [mem_expand]
      by_cases hx : x ∈ Y
      · obtain ⟨B,sub,t,m,ma⟩ := hist x hx
        exact t.whole h hu.toMinimum sub _ ma _ m
      · rw [fix x hx]
    exact ⟨U, same.symm ▸ hu.optimal D rfl, hu.prescribed⟩

/-- A marker test on unions of whole atoms, assuming the rounding property
of the current partition. The actual choice of representatives does not have
to be canonical to prove existence of a successful test. -/
theorem atom_repair (M : Matrix V V Bit) (sym : ∀ i j, M i j = M j i)
    {k : ℕ} (pos : 1 ≤ k) (tree : Tree (cutRank M) k univ)
    (r : Rounding (cutRank M) a Y) (big : 3*k < cutRank M Y) :
    let F := cutRank M ∘ expand a
    ∃ J A C : Finset V, J ⊆ Yᶜ ∧ J.card = cutRank M Y ∧
      (rectangle M J Y).rank = J.card ∧
      LeastSide (inducedOrder M (Y ∪ J) ∘ expand a) Yᶜ A C ∧
      Safe F Y C ∧ F (Y ∩ C) ≤ 2 * F Y / 3 + k ∧
      F (Y \ C) ≤ 2 * F Y / 3 + k ∧ 2 * F Y / 3 + k < F Y := by
  intro F
  have swap : (rectangle M Yᶜ Y).rank = cutRank M Y := rectangle_swap M _ _ sym
  obtain ⟨J,out,card,basis⟩ := select_rows M Yᶜ Y (cutRank M Y) swap.ge
  obtain ⟨D,low,left,right⟩ := tree.balanced J (by omega)
  obtain ⟨U,hu,fit⟩ := r.round D
  let A := D ∩ Yᶜ
  let g := inducedOrder M (Y ∪ J) ∘ expand a
  have hg : Connectivity g := (induced_connectivity M _ sym).contract a
  have agree : ∀ S ⊆ Y, g S = F S := fun _ hs => marker_agreement M sym out basis (r.sub hs)
  have sub : A ⊆ Yᶜ := inter_subset_right
  obtain ⟨C,c,_⟩ := leastSide_exists hg sub
  have safe : Safe F Y C := marker_safe hg c.toMinimum (by simp) (by simpa using agree)
  have ind := basis.trans card.symm
  have lb : cutRank M Y ≤ 3 * g A := by
    have e : J ∩ A = J ∩ D := by
      ext x
      have : x ∈ J → x ∈ Yᶜ := fun h => out h
      simp only [A,mem_inter]; tauto
    have l : (J ∩ A).card ≤ g A := by
      dsimp only [g,Function.comp_apply]
      rw [r.out sub]; exact marker_lower M ind sub
    rw [e] at l
    omega
  have rb : cutRank M Y ≤ 3 * g (Yᶜ \ A) := by
    have e : J ∩ (Yᶜ \ A) = J \ D := by
      ext x
      have : x ∈ J → x ∈ Yᶜ := fun h => out h
      simp only [A,mem_inter,mem_sdiff]; tauto
    have l : (J ∩ (Yᶜ \ A)).card ≤ g (Yᶜ \ A) := by
      dsimp only [g,Function.comp_apply]
      rw [r.out sdiff_subset]; exact marker_lower M ind sdiff_subset
    rw [e] at l
    omega
  have eq : g (Yᶜ)ᶜ = cutRank M Y := by
    rw [compl_compl, agree _ (Subset.refl _)]
    exact congrArg (cutRank M) r.full
  have step := c.toMinimum.drop (k := k) hg (eq.symm ▸ big) fit
    ((induced_le M _ (expand a U)).trans (hu.trans low)) (eq.trans_le lb) (eq.trans_le rb)
  rw [compl_compl, agree _ inter_subset_left, agree _ sdiff_subset,
    agree _ (Subset.refl _)] at step
  exact ⟨J,A,C,out,card,ind,c,safe,step⟩

/-- A width certificate and the history of the active atoms suffice
to obtain a safe test that strictly lowers the order on both sides. -/
theorem marker_from_active (M : Matrix V V Bit) (sym : ∀ i j, M i j = M j i)
    {k : ℕ} (pos : 1 ≤ k) (tree : Tree (cutRank M) k univ)
    (fix : ∀ x ∉ Y, a x = x)
    (hist : ∀ x ∈ Y, ∃ B ⊆ Y, Active (cutRank M) B ∧ x ∈ B ∧ a x ∈ B)
    (big : 3*k < cutRank M Y) :
    let F := cutRank M ∘ expand a
    ∃ J A C : Finset V, J ⊆ Yᶜ ∧ J.card = cutRank M Y ∧
      (rectangle M J Y).rank = J.card ∧
      LeastSide (inducedOrder M (Y ∪ J) ∘ expand a) Yᶜ A C ∧
      Safe F Y C ∧ F (Y ∩ C) ≤ 2 * F Y / 3 + k ∧
      F (Y \ C) ≤ 2 * F Y / 3 + k ∧ 2 * F Y / 3 + k < F Y :=
  atom_repair M sym pos tree
    (rounding_of_active (cutRank_connectivity M sym) fix hist) big

end Rankwidth
end
