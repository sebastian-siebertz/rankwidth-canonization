module

public import Rankwidth.Pieces

/-! A cut pays one unit for each split active atom. For every other
split component that avoids the passive atom, a residual edge crosses
the cut. These edges give an identity submatrix. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Metric
open Finset
variable {V D I : Type} [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq I]
  {f : Finset V → ℕ} {a : V → D} {W : Finset V}

def splitBy (a : V → D) (W : Finset V) := W.image a ∩ Wᶜ.image a

theorem split_active (h : Connectivity f) (Z : Finset D)
    (live : ∀ x ∈ Z, Active f (expand a {x})) (sub : Z ⊆ splitBy a W) :
    Z.card ≤ f W := by
  induction Z using Finset.induction_on generalizing W with
  | empty => simp
  | @insert x Z nx ih =>
    let B := expand a {x}
    have split : ¬ Whole W B := by
      obtain ⟨l,r⟩ := mem_inter.mp (sub (mem_insert_self _ _))
      obtain ⟨i,m,e⟩ := mem_image.mp l
      obtain ⟨j,n,g⟩ := mem_image.mp r
      intro whole
      exact mem_compl.mp n ((whole i (by simp [B,mem_expand,e]) j
        (by simp [B,mem_expand,g])).mp m)
    have better : ∃ U, U ∩ Bᶜ = W ∩ Bᶜ ∧ f U < f W := by
      by_contra! no
      exact split ((live x (mem_insert_self _ _)).whole h
        (show Minimum f Bᶜ (W ∩ Bᶜ) W from ⟨rfl,no⟩) (Subset.refl _))
    obtain ⟨U,eq,lt⟩ := better
    have stays : Z ⊆ splitBy a U := by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      have same (i) (e : a i = y) : i ∈ U ↔ i ∈ W := by
        have m : i ∈ Bᶜ := by simp [B,mem_expand,e,ne]
        simpa [m] using (show i ∈ U ∩ Bᶜ ↔ i ∈ W ∩ Bᶜ by rw [eq])
      obtain ⟨l,r⟩ := mem_inter.mp (sub (mem_insert_of_mem hy))
      obtain ⟨i,m,e⟩ := mem_image.mp l
      obtain ⟨j,n,g⟩ := mem_image.mp r
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,(same i e).mpr m,e⟩,
        mem_image.mpr ⟨j,mem_compl.mpr (mt (same j g).mp (mem_compl.mp n)),g⟩⟩
    rw [card_insert_of_notMem nx]
    exact (ih (fun y m => live y (mem_insert_of_mem m)) stays).trans_lt lt

structure Classes (a : V → D) (Q : Matrix V V Bit) (c : D → I) : Prop where
  edge : ∀ i j, Q i j ≠ 0 → c (a i) = c (a j)
  path : ∀ x y, c x = c y → Relation.ReflTransGen (Link a Q) x y

variable {Q M : Matrix V V Bit} {c : D → I}

theorem crossing (cls : Classes a Q c) {t : I}
    (split : t ∈ splitBy (c ∘ a) W) (clean : t ∉ (splitBy a W).image c) :
    ∃ i j, i ∈ W ∧ j ∉ W ∧ c (a i) = t ∧ c (a j) = t ∧ Q i j ≠ 0 := by
  obtain ⟨l,r⟩ := mem_inter.mp split
  obtain ⟨x,m,e⟩ := mem_image.mp l
  obtain ⟨y,n,g⟩ := mem_image.mp r
  change c (a x) = t at e
  change c (a y) = t at g
  by_contra! no
  have stay (b : D) (p : Relation.ReflTransGen (Link a Q) (a x) b) :
      c b = t ∧ b ∈ W.image a := by
    induction p with
    | refl => exact ⟨e,mem_image_of_mem _ m⟩
    | tail _ link ih =>
      obtain ⟨i,j,rfl,rfl,nz⟩ := link
      have mi : i ∈ W := by
        by_contra bad
        exact clean (mem_image.mpr ⟨a i,mem_inter.mpr
          ⟨ih.2,mem_image_of_mem _ (mem_compl.mpr bad)⟩,ih.1⟩)
      have eq := (cls.edge i j nz).symm.trans ih.1
      have mj : j ∈ W := by by_contra bad; exact nz (no i j mi bad ih.1 eq)
      exact ⟨eq,mem_image_of_mem _ mj⟩
  have hit := (stay _ (cls.path _ _ (e.trans g.symm))).2
  exact clean (mem_image.mpr ⟨a y,mem_inter.mpr ⟨hit,mem_image_of_mem _ n⟩,g⟩)

theorem split_classes (cls : Classes a Q c) (W : Finset V)
    (h : Connectivity f) (F : Finset D) (passive : F.card ≤ 1)
    (live : ∀ x ∉ F, Active f (expand a {x})) :
    (splitBy (c ∘ a) W).card ≤ f W + 1 + cutRank Q W := by
  let A := splitBy a W
  let U := splitBy (c ∘ a) W
  let Z := U \ A.image c
  have few : A.card ≤ f W + 1 := by
    have bd := split_active h (A \ F) (fun x m => live x (mem_sdiff.mp m).2)
      (show A \ F ⊆ splitBy a W from sdiff_subset)
    have := card_sdiff_add_card_inter A F
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := F))
    omega
  have pick (i : ↥Z) := crossing cls (mem_sdiff.mp i.property).1 (mem_sdiff.mp i.property).2
  choose x y p using pick
  have cost : Z.card ≤ cutRank Q W := by
    apply independent_crossings Z x y (fun i => (p i).1) (fun i => (p i).2.1)
      (fun i => (p i).2.2.2.2)
    intro i j ne
    by_contra nz
    exact ne (Subtype.ext ((p i).2.2.1.symm.trans ((cls.edge _ _ nz).trans (p j).2.2.2.1)))
  have cap := (card_le_card (inter_subset_right (s₁ := U) (s₂ := A.image c))).trans
    (card_image_le.trans few)
  have := card_sdiff_add_card_inter U (A.image c)
  change U.card ≤ _
  unfold Z at cost
  omega

end Rankwidth.Metric
end
