module

public import Rankwidth.TangleSearch
public import Rankwidth.JointDP

/-! Find two sides that resist a cover by three cheaper pieces. Directly test covers, so the three pieces need not be disjoint. Every replacement lowers the order and loses at most a factor three in the balance. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

def Titanic (f : Finset V → ℕ) (B : Finset V) :=
  ∀ L ⊆ B, ∀ R ⊆ B, ∀ S ⊆ B, B ⊆ L ∪ R ∪ S → f B ≤ f L ∨ f B ≤ f R ∨ f B ≤ f S

namespace Titanic

omit [Fintype V] in
theorem two (g : Titanic f B) (a : A ⊆ B) (b : X ⊆ B) (sub : B ⊆ A ∪ X) :
    f B ≤ f A ∨ f B ≤ f X := by
  have := g A a X b X b (sub.trans subset_union_left)
  tauto

theorem firm (g : Titanic f B) : Tangle.Firm f B := by
  intro S
  apply g.two inter_subset_right inter_subset_right
  intro x m
  by_cases n : x ∈ S
  · exact mem_union_left _ (mem_inter.mpr ⟨n,m⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr n,m⟩)

omit [Fintype V] in
theorem cheaper (bad : ¬ Titanic f B) : ∃ U ⊆ B, f U < f B ∧ B.card ≤ 3*U.card := by
  unfold Titanic at bad
  push Not at bad
  obtain ⟨L,l,R,r,S,s,inc,x,y,z⟩ := bad
  have := card_le_card inc
  have := card_union_le L R
  have := card_union_le (L ∪ R) S
  by_cases a : B.card ≤ 3*L.card
  · exact ⟨L,l,x,a⟩
  by_cases b : B.card ≤ 3*R.card
  · exact ⟨R,r,y,b⟩
  exact ⟨S,s,z,by omega⟩

theorem split (h : Connectivity f) {w : ℕ} (tree : Tree f w univ)
    (many : 3^(w+1) < Fintype.card V) :
    ∃ B, Titanic f B ∧ Titanic f Bᶜ ∧ f B ≤ w ∧ 2 ≤ B.card ∧ 2 ≤ Bᶜ.card := by
  have descend (s : ℕ) (A : Finset V) (le : f A ≤ s)
      (left : 3^s < A.card) (right : 3^s < Aᶜ.card) :
      ∃ B, Titanic f B ∧ Titanic f Bᶜ ∧ f B ≤ s ∧ 2 ≤ B.card ∧ 2 ≤ Bᶜ.card := by
    induction s generalizing A with
    | zero =>
      have good (Y) (eq : f Y = 0) : Titanic f Y := by
        intro L _ R _ S _ _
        exact .inl (eq.le.trans (Nat.zero_le _))
      exact ⟨A,good A (by omega),good Aᶜ (by rw [h.symm]; omega),le,left,right⟩
    | succ s ih =>
      have step (U : Finset V) (bad : ¬ Titanic f U)
          (low : f U ≤ s+1) (u : 3^(s+1) < U.card) (v : 3^(s+1) < Uᶜ.card) :
          ∃ B, Titanic f B ∧ Titanic f Bᶜ ∧ f B ≤ s+1 ∧ 2 ≤ B.card ∧ 2 ≤ Bᶜ.card := by
        obtain ⟨Z,sub,lt,big⟩ := cheaper bad
        have := card_le_card (compl_subset_compl.mpr sub)
        rw [pow_succ] at u v
        obtain ⟨B,l,r,m,a,b⟩ := ih Z (by omega) (by omega) (by omega)
        exact ⟨B,l,r,by omega,a,b⟩
      by_cases good : Titanic f A
      · by_cases other : Titanic f Aᶜ
        · have := Nat.one_le_pow (s+1) 3 (by decide)
          exact ⟨A,good,other,le,by omega,by omega⟩
        exact step _ other (by rwa [h.symm]) right (by rwa [compl_compl])
      exact step _ good le left right
  have := Nat.one_le_pow (w+1) 3 (by decide)
  obtain ⟨A,low,l,r⟩ := tree.balanced univ (by rw [card_univ]; omega)
  rw [card_univ,univ_inter] at l
  rw [card_univ,sdiff_eq_inter_compl,univ_inter] at r
  rw [pow_succ] at many
  exact descend w A low (by omega) (by omega)

theorem certs (h : Connectivity f) (zero : f ∅ = 0) (g : Titanic f B) :
    ∃ W : Finset (Finset V), W.card ≤ 4^(f B) ∧
      (∀ U ∈ W, U ⊆ B ∧ U.card ≤ f B ∧ ∀ S ⊆ B, U ⊆ S → f B ≤ f S) ∧
      ∀ S, ∃ U ∈ W, U ⊆ S ∨ U ⊆ Sᶜ := by
  by_cases z : f B = 0
  · refine ⟨{∅},by simp [z],?_,fun _ => ⟨∅,mem_singleton_self _,.inl (empty_subset _)⟩⟩
    simp [z]
  let P (U : Finset V) := U ⊆ B ∧ f U < f B
  have c : ClosedSides f B (f B-1) P := by
    constructor
    · exact ⟨empty_subset _,by omega⟩
    · exact fun _ a => Nat.le_sub_one_of_lt a.2
    · intro S T U a b l sub
      exact ⟨sub.trans (union_subset a.1 b.1),by omega⟩
    · intro S T a b inc
      exact (g.two a.1 b.1 inc).elim (not_le_of_gt a.2) (not_le_of_gt b.2)
  obtain ⟨W,size,ok,hit⟩ := c.list h
  have eq : f B - 1 + 1 = f B := by omega
  rw [eq] at size
  refine ⟨W,size,?_,hit⟩
  intro U m
  obtain ⟨a,b,no⟩ := ok U m
  exact ⟨a,b.trans eq.le,fun S sub inc => le_of_not_gt fun lt => no S ⟨sub,lt⟩ inc⟩

end Titanic

end Rankwidth
end
