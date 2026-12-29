module

public import Rankwidth.Branches

/-! Short tangle witnesses. We need only the invariant that every member containing the questions of one color has order at least their number. Only sets attaining equality can obstruct the next question. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

structure ClosedSides (f : Finset V → ℕ) (D : Finset V) (j : ℕ) (P : Finset V → Prop) : Prop where
  empty : P ∅
  low : ∀ S, P S → f S ≤ j
  close : ∀ S T U, P S → P T → f U ≤ j → U ⊆ S ∪ T → P U
  miss : ∀ S T, P S → P T → ¬ D ⊆ S ∪ T

namespace ClosedSides
variable {P : Finset V → Prop} (h : Connectivity f) (c : ClosedSides f D j P)

def Progress (f : Finset V → ℕ) (P : Finset V → Prop) (A : Finset V) :=
  ∀ S, P S → A ⊆ S → A.card ≤ f S

include c h in
theorem obstacle (good : Progress f P A) (some : ∃ S, P S ∧ A ⊆ S) :
    ∃ B, P B ∧ A ⊆ B ∧ ∀ x ∉ B, Progress f P (insert x A) := by
  classical
  let L := univ.filter (fun S => P S ∧ A ⊆ S ∧ f S = A.card)
  have pick : ∃ B, P B ∧ A ⊆ B ∧ ∀ S ∈ L, S ⊆ B := by
    by_cases ne : L.Nonempty
    · obtain ⟨B,m,maxi⟩ := exists_max_image L card ne
      obtain ⟨p,u,eq⟩ := (mem_filter.mp m).2
      refine ⟨B,p,u,?_⟩
      intro S n
      obtain ⟨q,v,e⟩ := (mem_filter.mp n).2
      have lo := c.low B p
      have l : A.card ≤ f (B ∩ S) := by
        by_cases small : f (B ∩ S) ≤ j
        · exact good _ (c.close B S _ p q small (inter_subset_left.trans subset_union_left))
            (subset_inter u v)
        omega
      have sub := h.submod B S
      have r : P (B ∪ S) := c.close B S _ p q (by omega) (Subset.refl _)
      have inc := u.trans (subset_union_left (s₂ := S))
      have bd := good _ r inc
      have le := maxi (B ∪ S) (mem_filter.mpr ⟨mem_univ _,r,inc,by omega⟩)
      exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left le).ge
    · obtain ⟨B,t,hB⟩ := some
      exact ⟨B,t,hB,fun _ n => False.elim (ne ⟨_,n⟩)⟩
  obtain ⟨B,p,s,all⟩ := pick
  refine ⟨B,p,s,?_⟩
  intro x out S q inc
  obtain ⟨hit,sub⟩ := insert_subset_iff.mp inc
  have le := good S q sub
  have lt : A.card < f S := lt_of_le_of_ne le fun e =>
    out (all S (mem_filter.mpr ⟨mem_univ _,q,sub,e.symm⟩) hit)
  exact (card_insert_le x A).trans lt

def Certificate (P : Finset V → Prop) (D : Finset V) (j : ℕ) (U : Finset V) :=
  U ⊆ D ∧ U.card ≤ j+1 ∧ ∀ S, P S → ¬ U ⊆ S

include c h in
theorem ask (n : ℕ) (l : Progress f P A) (r : Progress f P B)
    (a : A ⊆ D) (b : B ⊆ D) (time : 2*j < n + A.card + B.card)
    (u : A.card ≤ j+1) (v : B.card ≤ j+1) :
    ∃ W : Finset (Finset V), W.card ≤ 2^n ∧ (∀ U ∈ W, Certificate P D j U) ∧
      ∀ S : Finset V, A ⊆ S → B ⊆ Sᶜ → ∃ U ∈ W, U ⊆ S ∨ U ⊆ Sᶜ := by
  induction n generalizing A B
  all_goals
    by_cases la : ¬ ∃ S, P S ∧ A ⊆ S
    · refine ⟨{A},(card_singleton _).le.trans (Nat.one_le_pow _ 2 (by decide)),?_,
        fun _ m _ => ⟨_,mem_singleton_self _,.inl m⟩⟩
      intro U m
      rw [mem_singleton.mp m]
      exact ⟨a,u,fun S p h => la ⟨S,p,h⟩⟩
    by_cases lb : ¬ ∃ S, P S ∧ B ⊆ S
    · refine ⟨{B},(card_singleton _).le.trans (Nat.one_le_pow _ 2 (by decide)),?_,
        fun _ _ m => ⟨_,mem_singleton_self _,.inr m⟩⟩
      intro U m
      rw [mem_singleton.mp m]
      exact ⟨b,v,fun S p h => lb ⟨S,p,h⟩⟩
    have aa := not_not.mp la
    have bb := not_not.mp lb
    have al := (l _ aa.choose_spec.1 aa.choose_spec.2).trans (c.low _ aa.choose_spec.1)
    have bl := (r _ bb.choose_spec.1 bb.choose_spec.2).trans (c.low _ bb.choose_spec.1)
    try omega
  rename_i n ih
  obtain ⟨L,lp,subL,nextL⟩ := obstacle h c l aa
  obtain ⟨R,rp,subR,nextR⟩ := obstacle h c r bb
  obtain ⟨x,hit,miss⟩ := not_subset.mp (c.miss _ _ lp rp)
  have lx : x ∉ L := fun m => miss (mem_union_left _ m)
  have rx : x ∉ R := fun m => miss (mem_union_right _ m)
  have ca := card_insert_of_notMem (mt (@subL x) lx)
  have cb := card_insert_of_notMem (mt (@subR x) rx)
  obtain ⟨U,uc,gu,coverU⟩ := ih (nextL x lx) r (insert_subset hit a) b (by omega) (by omega) v
  obtain ⟨W,wc,gw,coverW⟩ := ih l (nextR x rx) a (insert_subset hit b) (by omega) u (by omega)
  refine ⟨U ∪ W,(card_union_le _ _).trans (by rw [pow_succ]; omega),
    fun z m => (mem_union.mp m).elim (gu z) (gw z),?_⟩
  intro S ma mb
  by_cases z : x ∈ S
  · obtain ⟨Z,m,g⟩ := coverU S (insert_subset z ma) mb
    exact ⟨_,mem_union_left _ m,g⟩
  obtain ⟨Z,m,g⟩ := coverW S ma (insert_subset (mem_compl.mpr z) mb)
  exact ⟨_,mem_union_right _ m,g⟩

end ClosedSides

end Rankwidth
end
