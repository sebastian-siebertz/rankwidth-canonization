module

public import Rankwidth.TangleOracle

/-! Compute witnesses by inspecting only the recorded small test sides. The choice of the next fresh atom uses the stored tight sides. Correctness is independent of the order of this search. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open ClosedSides
variable {K : Finset (Finset V)} {t : Tangle f j}

def Fresh (f : Finset V → ℕ) (K : Finset (Finset V)) (A B : Finset V) (x : V) :=
  x ∉ A ∧ x ∉ B ∧ Outside f K A x ∧ Outside f K B x

open Classical in
def read (f : Finset V → ℕ) (K : Finset (Finset V)) : ℕ → Finset V → Finset V → Finset (Finset V)
  | 0, A, B => if Free K A then {A} else {B}
  | n+1, A, B =>
    if Free K A then {A}
    else if Free K B then {B}
    else if h : ∃ x, Fresh f K A B x then
      read f K n (insert h.choose A) B ∪ read f K n A (insert h.choose B)
    else ∅

theorem Oracle.probe (h : Connectivity f) (zero : f ∅ = 0) (g : Oracle f t K)
    (l : Progress f t.small A) (r : Progress f t.small B)
    (a : ¬ Free K A) (b : ¬ Free K B) : ∃ x, Fresh f K A B x := by
  have c : ClosedSides f univ j t.small := by
    refine ⟨t.tiny (by simp) (by omega),t.low,fun _ _ _ a b => t.cover a b,?_⟩
    exact fun S T s u sub => t.three _ _ _ s u u
      (Subset.antisymm (subset_univ _) (sub.trans subset_union_left))
  unfold Free at a b
  push Not at a b
  obtain ⟨S,m,inc⟩ := a
  obtain ⟨T,n,sub⟩ := b
  obtain ⟨L,sl,i,nextL⟩ := obstacle h c l ⟨_,g.yes S m,inc⟩
  obtain ⟨R,sr,u,nextR⟩ := obstacle h c r ⟨_,g.yes T n,sub⟩
  obtain ⟨x,_,out⟩ := not_subset.mp (c.miss _ _ sl sr)
  have no : x ∉ L := fun m => out (mem_union_left _ m)
  have nor : x ∉ R := fun m => out (mem_union_right _ m)
  have a : x ∉ A := fun m => no (i m)
  have b : x ∉ B := fun m => nor (u m)
  refine ⟨x,a,b,?_,?_⟩
  · intro U v w e hit
    have := nextL x no U (g.yes U v) (insert_subset hit w)
    rw [card_insert_of_notMem a] at this
    omega
  · intro U v w e hit
    have := nextR x nor U (g.yes U v) (insert_subset hit w)
    rw [card_insert_of_notMem b] at this
    omega

def Good (t : Tangle f j) (A B : Finset V) (n : ℕ) (W : Finset (Finset V)) :=
  W.card ≤ 2^n ∧ (∀ U ∈ W, Certificate t.small univ j U) ∧
    ∀ S : Finset V, A ⊆ S → B ⊆ Sᶜ → ∃ U ∈ W, U ⊆ S ∨ U ⊆ Sᶜ

theorem Oracle.good (h : Connectivity f) (zero : f ∅ = 0) (g : Oracle f t K)
    (n : ℕ) (l : Progress f t.small A) (r : Progress f t.small B)
    (time : 2*j < n + A.card + B.card) (u : A.card ≤ j+1) (v : B.card ≤ j+1) :
    Good t A B n (read f K n A B) := by
  classical
  induction n generalizing A B with
  | _ =>
    rw [read]
    split
    next free =>
      exact ⟨(card_singleton _).le.trans (Nat.one_le_pow _ 2 (by decide)),by
        intro U m
        rw [mem_singleton.mp m]
        exact ⟨subset_univ _,u,g.cert u free⟩,fun _ m _ => ⟨_,mem_singleton_self _,.inl m⟩⟩
    next a =>
      have bound {S} (p : Progress f t.small S) (bad : ¬ Free K S) : S.card ≤ j := by
        unfold Free at bad
        push Not at bad
        obtain ⟨U,m,inc⟩ := bad
        exact (p _ (g.yes _ m) inc).trans (t.low _ (g.yes _ m))
      have right (free : Free K B) (s : ℕ) : Good t A B s {B} :=
        ⟨(card_singleton _).le.trans (Nat.one_le_pow _ 2 (by decide)),by
          intro U m
          rw [mem_singleton.mp m]
          exact ⟨subset_univ _,v,g.cert v free⟩,fun _ _ m => ⟨_,mem_singleton_self _,.inr m⟩⟩
      have al := bound l a
      first
      | exact right (by by_contra b; have := bound r b; omega) _
      | split
        · exact right (by assumption) _
        next b =>
          have bl := bound r b
          rename_i n ih
          have ex := g.probe h zero l r a b
          rw [dite_eq_left ex]
          obtain ⟨ma,mb,oa,ob⟩ := ex.choose_spec
          have ca := card_insert_of_notMem ma
          have cb := card_insert_of_notMem mb
          obtain ⟨lc,lg,lh⟩ := ih (g.next u l oa) r (by omega) (by omega) v
          obtain ⟨rc,rg,rh⟩ := ih l (g.next v r ob) (by omega) u (by omega)
          refine ⟨(card_union_le _ _).trans (by rw [pow_succ]; omega),
            fun z m => (mem_union.mp m).elim (lg z) (rg z),?_⟩
          intro S i o
          by_cases z : ex.choose ∈ S
          · obtain ⟨U,m,y⟩ := lh S (insert_subset z i) o
            exact ⟨_,mem_union_left _ m,y⟩
          obtain ⟨U,m,y⟩ := rh S i (insert_subset (mem_compl.mpr z) o)
          exact ⟨_,mem_union_right _ m,y⟩

end Slots

end Rankwidth
end
