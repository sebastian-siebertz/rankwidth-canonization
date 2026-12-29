module

public import Rankwidth.BinaryMap
public import Rankwidth.InvariantOffer

/-! The local options of the search are obtained by changing the port
names on entries of an actual table. Considering all compatible changes
creates at most one copy for each index. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W} {n q : ℕ}

namespace Table
variable (A : Table G X q n) (p : V → U)

def decoration (a : Entry (Fin n) C U) :=
  ∃ (i : Index G X q) (l : (Fin q → Bit) → U),
    (∀ x ∈ X, l (i.basisOf.word x) = p x) ∧ (A.entry i).rename l = a

theorem decoration_sound {a : Entry (Fin n) C U} (h : A.decoration p a) :
    Displays G X p a := by
  obtain ⟨i,l,ok,rfl⟩ := h
  exact (A.sound i).rename l ok

theorem decoration_finite : {a | A.decoration p a}.Finite :=
  (finite_entries (G := G) (X := X) (n := n) p).subset fun _ h => A.decoration_sound p h

def decorated := (A.decoration_finite p).toFinset

theorem mem_decorated {a} : a ∈ A.decorated p ↔ A.decoration p a := Set.Finite.mem_toFinset _

theorem decorated_size :
    (A.decorated p).card ≤ Nat.card (Index G X q) := by
  classical
  have pick (a : ↥(A.decorated p)) := (A.mem_decorated p).mp a.property
  choose i l ok eq using pick
  have inj : Function.Injective i := by
    intro a b same
    have left := ok a
    have right := ok b
    have m := eq a
    have r := eq b
    rw [← same] at right r
    obtain ⟨e,_,onto,_,_,names⟩ := A.sound (i a)
    apply Subtype.ext
    rw [← m,← r]
    have sameNames : l a ∘ (A.entry (i a)).name = l b ∘ (A.entry (i a)).name := by
      funext j
      have inside := (onto _).mpr ⟨j,rfl⟩
      simp only [Function.comp_apply,names,left _ inside,right _ inside]
    exact congrArg (Entry.mk (A.entry (i a)).graph) sameNames
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective i inj

theorem decorated_live (live : Nonempty (Index G X q)) (ne : X.Nonempty)
    (consistent : ∀ x ∈ X, ∀ y ∈ X, (∀ z ∉ X, G.edge x z = G.edge y z) → p x = p y) :
    (A.decorated p).Nonempty := by
  obtain ⟨i⟩ := live
  let l := fun u => p (rep X i.basisOf.word u ne)
  refine ⟨_,(A.mem_decorated p).mpr ⟨i,l,?_,rfl⟩⟩
  intro x hx
  obtain ⟨m,e⟩ := rep_spec ne i.basisOf.word hx
  exact consistent _ m x hx ((i.basisOf.names _ m x hx).mp e)

variable (B : Table H Y q n) (r : W → U) {e : V ≃ W}

theorem decorated_sub (iso : Iso G H e) (sets : ∀ x, x ∈ X ↔ e x ∈ Y)
    (matchT : Matches e A B) (words : ∀ x ∈ X, p x = r (e x)) :
    A.decorated p ⊆ B.decorated r := by
  intro a m
  obtain ⟨i,l,ok,rfl⟩ := (A.mem_decorated p).mp m
  obtain ⟨j,names⟩ := across_exists iso sets i
  refine (B.mem_decorated r).mpr ⟨j,l,?_,by rw [matchT _ _ names]⟩
  intro y m
  obtain ⟨x,rfl⟩ := e.surjective y
  have h := (sets x).mpr m
  rw [names x h,ok x h,words _ h]

theorem decorated_eq (iso : Iso G H e) (sets : ∀ x, x ∈ X ↔ e x ∈ Y)
    (matchT : Matches e A B) (words : ∀ x ∈ X, p x = r (e x)) :
    A.decorated p = B.decorated r := by
  apply Subset.antisymm (A.decorated_sub p B r iso sets matchT words)
  apply B.decorated_sub r A p iso.symm (by intro y; simp [sets]) (matchT.reverse sets)
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply]
  exact (words x ((sets x).mpr hy)).symm

end Table
end Rankwidth
end
