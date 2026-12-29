module

public import Rankwidth.SideClosure

/-! A prescribed family extends to a tangle precisely when the closure of the prescribed sets and the low singletons misses the whole ground set. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

variable {P : Finset V → Prop}

theorem ClosedSides.decide_all (h : Connectivity f) (zero : f ∅ = 0)
    (c : ClosedSides f univ j P) :
    ∃ Q, ClosedSides f univ j Q ∧ (∀ U, P U → Q U) ∧ ∀ S, f S ≤ j → (Q Sᶜ ↔ ¬ Q S) := by
  classical
  let L := univ.filter (fun Q : Finset V → Prop => ClosedSides f univ j Q ∧ ∀ U, P U → Q U)
  have ne : L.Nonempty := ⟨P,mem_filter.mpr ⟨mem_univ _,c,fun _ => id⟩⟩
  obtain ⟨Q,m,best⟩ := exists_max_image L (fun R => (univ.filter R).card) ne
  obtain ⟨d,inc⟩ := (mem_filter.mp m).2
  refine ⟨Q,d,inc,?_⟩
  intro S low
  have either : Q S ∨ Q Sᶜ := by
    by_contra! no
    let U := univ.filter fun A => f A ≤ j ∧ ¬ Q A ∧ ¬ Q Aᶜ
    obtain ⟨X,x,minimal⟩ := exists_min_image U card
      ⟨S,mem_filter.mpr ⟨mem_univ _,low,no⟩⟩
    obtain ⟨lo,bad,other⟩ := (mem_filter.mp x).2
    have nonempty : X.Nonempty := ne_empty_iff_nonempty.mp fun eq => bad (eq.symm ▸ d.empty)
    have smaller (Y) (sub : Y ⊂ X) (cap : f Y ≤ j) : Q Y := by
      by_contra n
      have ny : ¬ Q Yᶜ := fun u => other (d.close _ _ _ u u (by rwa [h.symm X])
        ((compl_subset_compl.mpr sub.1).trans subset_union_left))
      exact (card_lt_card sub).not_ge (minimal Y (mem_filter.mpr ⟨mem_univ _,cap,n,ny⟩))
    let R := closure f j (fun A => Q A ∨ A = X)
    have larger (A) (q : Q A) : R A := close_base (.inl q) (d.low A q)
    have top : f univ ≤ j := by simpa [zero] using (h.symm ∅).le.trans (zero.le.trans (Nat.zero_le j))
    have closed : ClosedSides f univ j R :=
      close_closed (larger _ d.empty) top (d.extend h nonempty other smaller)
    have member : R ∈ L := mem_filter.mpr ⟨mem_univ _,closed,fun A p => larger A (inc A p)⟩
    have strict : univ.filter Q ⊂ univ.filter R := by
      refine ⟨fun ⦃_⦄ m => mem_filter.mpr ⟨mem_univ _,larger _ (mem_filter.mp m).2⟩,?_⟩
      intro back
      exact bad (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ X,close_base (.inr rfl) lo⟩))).2
    exact (card_lt_card strict).not_ge (best _ member)
  have ex (a : Q S) (b : Q Sᶜ) : False := d.miss _ _ a b (by rw [union_compl])
  exact ⟨fun b a => ex a b,fun n => either.resolve_left n⟩

def starting (f : Finset V → ℕ) (j : ℕ) (P : Finset V → Prop) (U : Finset V) :=
  P U ∨ U.card ≤ 1 ∧ f U ≤ j

theorem tangle_duality (h : Connectivity f) (zero : f ∅ = 0)
    (low : ∀ S, P S → f S ≤ j) :
    (∃ t : Tangle f j, ∀ S, P S → t.small S) ↔ ¬ closure f j (starting f j P) univ := by
  constructor
  · rintro ⟨t,keep⟩ ⟨_,tree⟩
    have small (S n) (run : Derivation f j (starting f j P) S n) : t.small S := by
      induction run with
      | @leaf A B base sub lo =>
        have u : t.small B := base.elim (keep B) (fun v => t.tiny v.1 v.2)
        exact t.down u lo sub
      | node _ _ inc lo l r => exact t.cover l r lo inc
    have all := small _ _ tree
    exact t.three _ _ _ all all all (by simp)
  intro omits
  have top : f univ ≤ j := by simpa [zero] using (h.symm ∅).le.trans (zero.le.trans (Nat.zero_le j))
  have base : closure f j (starting f j P) ∅ := by
    have lo : f ∅ ≤ j := zero.le.trans (Nat.zero_le j)
    exact close_base (.inr ⟨by simp,lo⟩) lo
  obtain ⟨Q,d,inc,dec⟩ := (close_closed base top omits).decide_all h zero
  have extend (S) (m : starting f j P S) (l : f S ≤ j) := inc S (close_base m l)
  refine ⟨⟨Q,d.low,dec,fun x l => extend {x} (.inr ⟨by simp,l⟩) l,?_⟩,
    fun S p => extend S (.inl p) (low S p)⟩
  intro A B C x y z cover
  have sub : Cᶜ ⊆ A ∪ B := by
    intro i m
    have u : i ∈ A ∪ B ∪ C := by rw [cover]; exact mem_univ _
    exact (mem_union.mp u).resolve_right (mem_compl.mp m)
  exact (dec C (d.low C z)).mp (d.close _ _ _ x y (by rw [h.symm]; exact d.low C z) sub) z

end Rankwidth
end
