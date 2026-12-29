module

public import Rankwidth.Separation
public import Mathlib.Algebra.BigOperators.Option

/-! Counting recursive calls. One unit of weight is one atom in
a suitable set and one less than the number of active atoms in
the recursion on tangles. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ}
  {X E : Finset V} {j : ℕ}

theorem Tangle.tiny (t : Tangle f j) (one : E.card ≤ 1) (low : f E ≤ j) :
    t.small E := by
  rcases Nat.eq_zero_or_pos E.card with z | p
  · have eq := card_eq_zero.mp z
    by_contra n
    have big := (t.orient E low).mpr n
    exact t.three _ _ _ big big big (by simp [eq])
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (by omega : E.card = 1)
    exact t.single x low

theorem Chosen.proper (c : Chosen f j E) (h : Connectivity f)
    (passive : Xᶜ.card ≤ 1) (sub : E ⊆ X) : 2 ≤ E.card ∧ E ⊂ X := by
  obtain ⟨a,yes⟩ := c.diff.1
  obtain ⟨b,no⟩ := c.diff.2
  refine ⟨by by_contra! less; exact no (b.tiny (by omega) c.low),sub,?_⟩
  intro rev
  have one := (card_le_card (compl_subset_compl.mpr rev)).trans passive
  have sm := a.tiny one (by rw [h.symm]; exact c.low)
  exact ((a.orient E c.low).mp sm) yes

/-- At the first disagreement, orient away from the passive atom,
then minimize the size of the distinguishing side. -/
theorem chosen_exists (passive : Xᶜ.card ≤ 1)
    (diff : Distinguishes f j E) : ∃ U ⊆ X, Chosen f j U := by
  classical
  let F := X.powerset.filter (Distinguishes f j)
  have both : Distinguishes f j Eᶜ := by
    obtain ⟨⟨a,yes⟩,b,no⟩ := diff
    have low := a.low _ yes
    exact ⟨⟨b,(b.orient _ low).mpr no⟩,a,fun z => (a.orient _ low).mp z yes⟩
  have live : F.Nonempty := by
    by_cases sub : E ⊆ X
    · exact ⟨E,mem_filter.mpr ⟨mem_powerset.mpr sub,diff⟩⟩
    obtain ⟨x,m,n⟩ := not_subset.mp sub
    have sub' : Eᶜ ⊆ X := by
      intro y hy
      by_contra out
      exact passive.not_gt (one_lt_card.mpr
        ⟨x,mem_compl.mpr n,y,mem_compl.mpr out,fun e => mem_compl.mp hy (e ▸ m)⟩)
    exact ⟨Eᶜ,mem_filter.mpr ⟨mem_powerset.mpr sub',both⟩⟩
  obtain ⟨U,u,least⟩ := F.exists_min_image card live
  obtain ⟨a,b⟩ := mem_filter.mp u
  have inc := mem_powerset.mp a
  exact ⟨U,inc,b,fun S less d => (card_lt_card less).not_ge
    (least S (mem_filter.mpr ⟨mem_powerset.mpr (less.1.trans inc),d⟩))⟩

inductive Calls : ℕ → ℕ → Prop
  | leaf {w : ℕ} (pos : 0 < w) : Calls w 1
  | fork {I : Type} (s : Finset I) (w n : I → ℕ)
      (branch : 2 ≤ s.card) (rec : ∀ i ∈ s, Calls (w i) (n i)) :
      Calls (∑ i ∈ s, w i) (1 + ∑ i ∈ s, n i)

theorem Calls.linear {w n : ℕ} (tree : Calls w n) : n + 1 ≤ 2*w := by
  induction tree with
  | leaf => omega
  | fork s w n many _ ih =>
    have := sum_le_sum ih
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← mul_sum] at this
    omega

omit [Fintype V] in
theorem Calls.partition {F : Finset (Finset V)} (n : Finset V → ℕ)
    (cover : F.biUnion id = X) (dis : (F : Set (Finset V)).PairwiseDisjoint id)
    (many : 2 ≤ F.card) (children : ∀ E ∈ F, Calls E.card (n E)) :
    Calls X.card (1 + ∑ E ∈ F, n E) := by
  rw [← cover,card_biUnion dis]
  exact .fork F card n many children

variable {F : Finset (Finset V)}

def central (X : Finset V) (F : Finset (Finset V)) := (X \ F.biUnion id).card + F.card

theorem central_bound (h : Connectivity f) (passive : Xᶜ.card ≤ 1) (live : F.Nonempty)
    (first : ∀ U, Distinguishes f j U → j ≤ f U)
    (chosen : ∀ E ∈ F, Chosen f j E ∧ E ⊆ X) :
    2 ≤ central X F ∧ central X F < X.card ∧
    central X F - 1 + ∑ E ∈ F, (E.card - 1) = X.card - 1 := by
  have good (E) (m : E ∈ F) := (chosen E m).1.proper h passive (chosen E m).2
  have inc : F.biUnion id ⊆ X := biUnion_subset.mpr fun E m => (chosen E m).2
  have dis : (F : Set (Finset V)).PairwiseDisjoint id :=
    fun E a U b ne => (chosen E a).1.disjoint (chosen U b).1 ne h first
  have eq : (F.biUnion id).card = ∑ E ∈ F, E.card := card_biUnion dis
  have lo : 2 ≤ central X F := by
    have := card_pos.mpr live
    by_cases one : F.card = 1
    · obtain ⟨E,rfl⟩ := card_eq_one.mp one
      have sub := (good E (mem_singleton_self E)).2
      have := card_lt_card sub
      rw [central,card_sdiff_of_subset inc,eq,sum_singleton,card_singleton]
      omega
    · unfold central; omega
  have big := sum_le_sum (s := F) (fun E m => (good E m).1)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at big
  have := card_pos.mpr live
  have := card_le_card inc
  have size := card_sdiff_of_subset inc
  have sub : ∑ E ∈ F, (E.card - 1) = (∑ E ∈ F, E.card) - F.card := by
    rw [sum_tsub_distrib F (fun E m => (show 1 ≤ E.card from
      le_trans (by decide : 1 ≤ 2) (good E m).1))]
    simp
  unfold central at *
  omega

theorem Calls.tangles (h : Connectivity f) (passive : Xᶜ.card ≤ 1) (live : F.Nonempty)
    (first : ∀ U, Distinguishes f j U → j ≤ f U)
    (chosen : ∀ E ∈ F, Chosen f j E ∧ E ⊆ X)
    (n : Finset V → ℕ) {m : ℕ}
    (inside : ∀ E ∈ F, Calls (E.card-1) (n E)) (middle : Calls (central X F - 1) m) :
    Calls (X.card - 1) (1 + (m + ∑ E ∈ F, n E)) := by
  let scale : Option (Finset V) → ℕ := fun o => o.elim (central X F - 1) (fun E => E.card-1)
  let cost : Option (Finset V) → ℕ := fun o => o.elim m n
  have many : 2 ≤ (insertNone F).card := by rw [card_insertNone]; have := card_pos.mpr live; omega
  have recs : ∀ i ∈ insertNone F, Calls (scale i) (cost i) := by
    rintro (_|E) mem
    · exact middle
    · exact inside E (by simpa using mem)
  have bd := Calls.fork _ _ _ many recs
  rw [sum_insertNone,sum_insertNone] at bd
  rw [← (central_bound h passive live first chosen).2.2]
  exact bd

end Rankwidth
end
