module

public import Rankwidth.Cuts
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith

/-! Section 6.2. The alternatives after the hyperplane search. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}

private theorem overlap_bound (A : Finset V) (n : ℕ)
    (small : ∀ B ∈ F, 128 * (A ∩ B).card ≤ n) :
    128 * (A ∩ F.biUnion id).card ≤ F.card * n := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert B G hn ih =>
    have prev := ih (fun D hd => small D (mem_insert_of_mem hd))
    have step := small B (mem_insert_self ..)
    rw [biUnion_insert, id_eq, inter_union_distrib_left, card_insert_of_notMem hn, Nat.add_mul]
    have := card_union_le (A ∩ B) (A ∩ G.biUnion id)
    omega

/-- Twice the inclusion-exclusion estimate, scaled to avoid fractions. -/
private theorem union_bound (n : ℕ)
    (large : ∀ A ∈ F, n ≤ 6*A.card)
    (small : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 128 * (A ∩ B).card ≤ n) :
    131 * F.card * n ≤ 768 * (F.biUnion id).card + 3 * F.card * F.card * n := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A G hn ih =>
    have prev := ih (fun D hd => large D (mem_insert_of_mem hd))
      (fun B hb D hd => small B (mem_insert_of_mem hb) D (mem_insert_of_mem hd))
    have step := large A (mem_insert_self ..)
    have bound := overlap_bound (F := G) A n (fun B hb =>
      small A (mem_insert_self ..) B (mem_insert_of_mem hb) (by rintro rfl; contradiction))
    rw [biUnion_insert, id_eq, card_insert_of_notMem hn]
    have eq := card_union_add_card_inter A (G.biUnion id)
    nlinarith only [prev,step,bound,eq]

theorem six_sets (pos : X.Nonempty) (inside : ∀ A ∈ F, A ⊆ X)
    (large : ∀ A ∈ F, X.card ≤ 6*A.card)
    (small : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 128 * (A ∩ B).card ≤ X.card) :
    F.card ≤ 6 := by
  by_contra! h
  obtain ⟨G,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ F.card by omega)
  have upper := card_le_card (show G.biUnion id ⊆ X from
    biUnion_subset.mpr (fun A ha => inside A (sub ha)))
  have low := union_bound (F := G) X.card (fun A ha => large A (sub ha))
    (fun A ha B hb => small A (sub ha) B (sub hb))
  rw [sz] at low
  have := card_pos.mpr pos
  omega

variable [Fintype V] {f : Finset V → ℕ}

/-- The family consists of the largest proper subsets of order at most f X.
The span test is used only through the lower bound on large sets. -/
theorem largest_dichotomy (h : Connectivity f) (pos : X.Nonempty)
    (span : ∀ S ⊆ X, X.card ≤ 128*S.card → f X ≤ f S)
    (good : ∀ A ∈ F, A ⊂ X ∧ f A ≤ f X ∧ X.card ≤ 6*A.card)
    (maxi : ∀ A ∈ F, ∀ B, B ⊂ X → f B ≤ f X → B.card ≤ A.card) :
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∪ B = X) ∨ F.card ≤ 6 := by
  have few {A B} (a : A ∈ F) (b : B ∈ F) (ne : A ≠ B) (u : A ∪ B ≠ X) :
      128*(A ∩ B).card < X.card := by
    obtain ⟨sa,la,_⟩ := good A a
    obtain ⟨sb,lb,_⟩ := good B b
    have lu : f X < f (A ∪ B) := by
      by_contra! low
      have sub := Finset.ssubset_iff_subset_ne.mpr ⟨union_subset sa.1 sb.1,u⟩
      exact ne ((eq_of_subset_of_card_le subset_union_left (maxi A a _ sub low)).trans
        (eq_of_subset_of_card_le subset_union_right (maxi B b _ sub low)).symm)
    by_contra! big
    have := span _ (inter_subset_left.trans sa.1) big
    have := h.submod A B
    omega
  by_cases cover : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∪ B = X
  · exact Or.inl cover
  right
  push Not at cover
  obtain ⟨U,u,W,w,d,miss⟩ := cover
  have base := few u w d miss
  refine six_sets pos (fun A a => (good A a).1.1) (fun A a => (good A a).2.2) ?_
  intro A a B b ne
  by_cases eq : A ∪ B = X
  · have l := maxi U u A (good A a).1 (good A a).2.1
    have r := maxi W w B (good B b).1 (good B b).2.1
    have s := card_le_card (union_subset (good U u).1.1 (good W w).1.1)
    have := card_union_add_card_inter U W
    have e := card_union_add_card_inter A B
    rw [eq] at e
    omega
  · exact (few a b ne eq).le

/-- In the covering case every intersection can be cut at the parent order.
A union of complement parts on the opposite side has the same internal rank. -/
theorem cover_intersections (h : Connectivity f)
    (good : ∀ A ∈ F, A ⊆ X ∧ f A ≤ f X)
    (cover : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∪ B = X) :
    f (X \ F.biUnion (fun A => X \ A)) ≤ f X := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A G hn ih =>
    have old := ih (fun B hb => good B (mem_insert_of_mem hb))
      (fun B hb D hd => cover B (mem_insert_of_mem hb) D (mem_insert_of_mem hd))
    obtain ⟨sa,la⟩ := good A (mem_insert_self ..)
    let Y := X \ G.biUnion (fun B => X \ B)
    have u : A ∪ Y = X := by
      refine Subset.antisymm (union_subset sa sdiff_subset) ?_
      intro x hx
      by_cases ha : x ∈ A
      · exact mem_union_left _ ha
      apply mem_union_right
      refine mem_sdiff.mpr ⟨hx,fun m => ?_⟩
      obtain ⟨B,hb,m⟩ := mem_biUnion.mp m
      have c := cover A (mem_insert_self ..) B (mem_insert_of_mem hb)
        (by rintro rfl; contradiction)
      rw [← c] at hx
      exact (mem_sdiff.mp m).2 ((mem_union.mp hx).resolve_left ha)
    have e : X \ (insert A G).biUnion (fun B => X \ B) = A ∩ Y := by
      rw [biUnion_insert]
      ext x
      simp only [Y,mem_sdiff,mem_inter,mem_union]
      tauto
    rw [e]
    have s := h.submod A Y
    rw [u] at s
    change f Y ≤ f X at old
    omega

end Rankwidth
