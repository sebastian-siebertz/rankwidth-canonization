module

public import Rankwidth.Catalog

/-! The same recursion lists the tangles at a specified order and tests a requested width. The supplied tree is used at its actual width, which may exceed the width being tested. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

variable {w k n : ℕ} {L : Lists V} {answer : Prop}

inductive Plan (w k j : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], (Finset V → ℕ) → Lists V → Prop → ℕ → Prop
  | leaf {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
      (h : Connectivity f) (small : Fintype.card V ≤ 3^(w+1))
      {T : Slots.Table V k} {r : ℕ}
      (test : Slots.Steps f (fun S => S.card ≤ 1) (fun _ => none) T r) :
      Plan w k j f (base h j) (Slots.Stored T univ) 1
  | fork {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
      (B : Finset V) (big : 2 ≤ B.card) (other : 2 ≤ Bᶜ.card)
      (g : Titanic f B) (a : Titanic f Bᶜ) (low : f B ≤ w)
      (C D : Finset (Finset V)) (c : Certs f B C) (d : Certs f Bᶜ D)
      (cs : C.card ≤ 4^w) (ds : D.card ≤ 4^w)
      {L : Lists (Ground B)} {R : Lists (Ground Bᶜ)} {u v : Prop} {l r : ℕ}
      (left : Plan w k j (contracted f B) L u l)
      (right : Plan w k j (contracted f Bᶜ) R v r) :
      Plan w k j f (up f j B C L ∪ up f j Bᶜ D R) (u ∧ v) (1+l+r)

theorem contract_zero (zero : f ∅ = 0) (B : Finset V) : contracted f B ∅ = 0 := by
  simp [contracted,expand,zero]

theorem ground_card (B : Finset V) : Fintype.card (Ground B) = Bᶜ.card + 1 := by
  change Fintype.card (Option ↥(Bᶜ)) = _
  rw [Fintype.card_option,Fintype.card_coe]

theorem plan_exists (h : Connectivity f) (zero : f ∅ = 0) (tree : Tree f w univ) (k j : ℕ) :
    ∃ L answer n, Plan w k j f L answer n := by
  suffices strong : ∀ s : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ},
      Fintype.card V = s → Connectivity f → f ∅ = 0 → Tree f w univ →
      ∃ L answer n, Plan w k j f L answer n from strong _ rfl h zero tree
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro V _ _ f size conn z t
    by_cases small : Fintype.card V ≤ 3^(w+1)
    · obtain ⟨_,_,test,_⟩ := Slots.width_test conn k
      exact ⟨_,_,_,.leaf conn small test⟩
    obtain ⟨B,g,a,low,x,y⟩ := split conn t (lt_of_not_ge small)
    obtain ⟨C,c,oc⟩ := certs conn z g
    obtain ⟨D,d,od⟩ := certs conn z a
    have := card_add_card_compl B
    have l := transfer conn z g a t
    have r := transfer conn z a (by rwa [compl_compl]) t
    obtain ⟨_,_,_,left⟩ := ih _ (show Bᶜ.card+1 < s by omega) (ground_card B)
      (conn.contract _) (contract_zero z _) l
    obtain ⟨_,_,_,right⟩ := ih _ (show Bᶜᶜ.card+1 < s by rw [compl_compl]; omega) (ground_card Bᶜ)
      (conn.contract _) (contract_zero z _) r
    rw [conn.symm] at d
    have bound := Nat.pow_le_pow_right (by decide : 0 < 4) low
    exact ⟨_,_,_,.fork B x y g a low C D oc od (c.trans bound) (d.trans bound) left right⟩

theorem Plan.correct (h : Connectivity f) (zero : f ∅ = 0) (p : Plan w k j f L answer n) :
    Full f j L ∧ (answer ↔ Tree f k univ) ∧ n ≤ max 1 (2 * Fintype.card V - 5) := by
  induction p with
  | @leaf V _ _ f conn small T r test =>
    have empty : Slots.Sound (j := k) f (fun S => S.card ≤ 1) (fun _ => none) :=
      fun _ _ e => nomatch e
    obtain ⟨stable,ok,_⟩ := test.result conn empty
    have eq := stable.complete conn ok (X := univ)
      (by simpa [zero] using (conn.symm ∅).le.trans (zero.le.trans (Nat.zero_le k)))
    refine ⟨base_full conn zero _,?_,le_max_left _ _⟩
    rw [← exact_width conn,eq]
    exact ⟨fun m => ⟨_,m,Subset.refl _⟩,fun ⟨S,m,inc⟩ =>
      (Subset.antisymm (subset_univ S) inc) ▸ m⟩
  | fork B big other g a low C D c d _ _ _ _ ih jh =>
    obtain ⟨l,u,x⟩ := ih (h.contract _) (contract_zero zero _)
    obtain ⟨r,v,y⟩ := jh (h.contract _) (contract_zero zero _)
    refine ⟨combine h zero g a c d l r,by rw [u,v,width_iff h zero g a],?_⟩
    rw [ground_card] at x
    rw [ground_card,compl_compl] at y
    have := card_add_card_compl B
    omega

end Titanic

end Rankwidth
end
