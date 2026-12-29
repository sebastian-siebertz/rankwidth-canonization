module

public import Rankwidth.Binary

/-! Transport of the actual set of binary candidates. We track the
words on the piece, with no condition on values outside the piece. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {e : V ≃ W} {X Y : Finset V} {U Z : Finset W}
  {q d b n m t : ℕ}

def Across (e : V ≃ W) (i : Index G X q) (j : Index H U q) :=
  ∀ x ∈ X, j.basisOf.word (e x) = i.basisOf.word x

def Matches (e : V ≃ W) (A : Table G X q n) (B : Table H U q n) :=
  ∀ i j, Across e i j → A.entry i = B.entry j

theorem Across.reverse {i : Index G X q} {j : Index H U q} (a : Across e i j)
    (sets : ∀ x, x ∈ X ↔ e x ∈ U) : Across e.symm j i := by
  intro y m
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply]
  exact (a x ((sets x).mpr m)).symm

theorem Matches.reverse {A : Table G X q n} {B : Table H U q n} (a : Matches e A B)
    (sets : ∀ x, x ∈ X ↔ e x ∈ U) : Matches e.symm B A := by
  intro i j h
  exact (a j i (h.reverse (by intro y; simp [sets]))).symm

theorem across_exists (iso : Iso G H e) (sets : ∀ x, x ∈ X ↔ e x ∈ U) (i : Index G X q) :
    ∃ j : Index H U q, Across e i j := by
  have eq : U = X.map e.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa using (sets x).symm
  subst U
  refine ⟨(i.basisOf.transport iso).index,?_⟩
  intro x hx
  rw [PortBasis.index_word]
  exact i.basisOf.word_map iso x hx

variable {A : Table G X q n} {B : Table G Y d m}
  {A' : Table H U q n} {B' : Table H Z d m}
  {k : Index G (X ∪ Y) b} {k' : Index H (U ∪ Z) b}

theorem binaryPool_sub (iso : Iso G H e) (l : ∀ x, x ∈ X ↔ e x ∈ U)
    (r : ∀ x, x ∈ Y ↔ e x ∈ Z) (left : Matches e A A') (right : Matches e B B')
    (order : Fin n ⊕ Fin m ≃ Fin t) (names : Across e k k') :
    binaryPool A B order k ⊆ binaryPool A' B' order k' := by
  rintro _ ⟨i,j,link,f,g,⟨cross,s,u⟩,rfl⟩
  obtain ⟨i',a⟩ := across_exists iso l i
  obtain ⟨j',b⟩ := across_exists iso r j
  refine ⟨i',j',link,f,g,⟨?_,?_,?_⟩,by rw [left i i' a,right j j' b]⟩
  · intro x hx y hy
    obtain ⟨v,rfl⟩ := e.surjective x
    obtain ⟨w,rfl⟩ := e.surjective y
    have mv := (l v).mpr hx
    have mw := (r w).mpr hy
    rw [a v mv,b w mw,iso.edge]
    exact cross v mv w mw
  · intro x hx
    obtain ⟨v,rfl⟩ := e.surjective x
    have mv := (l v).mpr hx
    rw [a v mv,names v (mem_union_left _ mv)]
    exact s v mv
  · intro x hx
    obtain ⟨v,rfl⟩ := e.surjective x
    have mv := (r v).mpr hx
    rw [b v mv,names v (mem_union_right _ mv)]
    exact u v mv

theorem binaryPool_eq (iso : Iso G H e) (l : ∀ x, x ∈ X ↔ e x ∈ U)
    (r : ∀ x, x ∈ Y ↔ e x ∈ Z) (left : Matches e A A') (right : Matches e B B')
    (order : Fin n ⊕ Fin m ≃ Fin t) (names : Across e k k') :
    binaryPool A B order k = binaryPool A' B' order k' := by
  exact Set.Subset.antisymm (binaryPool_sub iso l r left right order names)
    (binaryPool_sub iso.symm (by intro y; simp [l]) (by intro y; simp [r])
      (left.reverse l) (right.reverse r) order (names.reverse (by intro x; simp [l,r])))

end Rankwidth
end
