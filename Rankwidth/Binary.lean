module

public import Rankwidth.TableChoice

/-! The binary step for tables. Link and restriction functions need
only be specified at words which occur. This lets us transport them
unchanged even when representatives are chosen independently. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W C I U : Type} {G : Graph V C} {H : Graph W C}
  {X Y : Finset V} {n m t q d b : ℕ}

def Entry.number (a : Entry I C U) (r : I ≃ Fin t) : Entry (Fin t) C U :=
  ⟨renumber a.graph r,a.name ∘ r.symm⟩

theorem Displays.number {p : V → U} {a : Entry I C U} (h : Displays G X p a)
    (r : I ≃ Fin t) : Displays G X p (a.number r) := by
  obtain ⟨e,inj,onto,color,edge,name⟩ := h
  refine ⟨e ∘ r.symm,inj.comp r.symm.injective,?_,fun i => color _,fun i j => edge _ _,
    fun i => name _⟩
  intro x
  rw [onto]
  exact ⟨fun ⟨u,hx⟩ => ⟨r u,by simpa using hx⟩,fun ⟨i,hx⟩ => ⟨r.symm i,hx⟩⟩

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def Compatible (i : Index G X q) (j : Index G Y d) (k : Index G (X ∪ Y) b)
    (link : (Fin q → Bit) → (Fin d → Bit) → Bit) (l : (Fin q → Bit) → Fin b → Bit)
    (r : (Fin d → Bit) → Fin b → Bit) :=
  (∀ x ∈ X, ∀ y ∈ Y, link (i.basisOf.word x) (j.basisOf.word y) = G.edge x y) ∧
  (∀ x ∈ X, l (i.basisOf.word x) = k.basisOf.word x) ∧
  (∀ y ∈ Y, r (j.basisOf.word y) = k.basisOf.word y)

theorem compatible_exists (dis : Disjoint X Y) (ne : X.Nonempty) (ny : Y.Nonempty)
    (i : Index G X q) (j : Index G Y d) (k : Index G (X ∪ Y) b) :
    ∃ link l r, Compatible i j k link l r := by
  let a := fun u => rep X i.basisOf.word u ne
  let z := fun u => rep Y j.basisOf.word u ny
  refine ⟨fun u v => G.edge (a u) (z v),k.basisOf.word ∘ a,k.basisOf.word ∘ z,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨m,e⟩ := rep_spec ne i.basisOf.word hx
    obtain ⟨p,f⟩ := rep_spec ny j.basisOf.word hy
    exact ((i.basisOf.names _ m x hx).mp e _ (disjoint_right.mp dis p)).trans
      ((G.sym _ _).trans (((j.basisOf.names _ p y hy).mp f _ (disjoint_left.mp dis hx)).trans
        (G.sym _ _)))
  · intro x hx
    obtain ⟨m,e⟩ := rep_spec ne i.basisOf.word hx
    exact (k.basisOf.names _ (mem_union_left _ m) x (mem_union_left _ hx)).mpr
      (fun u n => (i.basisOf.names _ m x hx).mp e u (fun h => n (mem_union_left _ h)))
  · intro y hy
    obtain ⟨m,e⟩ := rep_spec ny j.basisOf.word hy
    exact (k.basisOf.names _ (mem_union_right _ m) y (mem_union_right _ hy)).mpr
      (fun u n => (j.basisOf.names _ m y hy).mp e u (fun h => n (mem_union_right _ h)))

def binaryPool (A : Table G X q n) (B : Table G Y d m) (order : Fin n ⊕ Fin m ≃ Fin t)
    (k : Index G (X ∪ Y) b) : Set (Entry (Fin t) C (Fin b → Bit)) :=
  {u | ∃ i j link l r, Compatible i j k link l r ∧
    u = (join (A.entry i) (B.entry j) link l r).number order}

def binary (A : Table G X q n) (B : Table G Y d m) (order : Fin n ⊕ Fin m ≃ Fin t)
    (dis : Disjoint X Y) (ne : X.Nonempty) (ny : Y.Nonempty)
    (ix : Nonempty (Index G X q)) (iy : Nonempty (Index G Y d)) :
    Candidates G (X ∪ Y) b t where
  pool := binaryPool A B order
  live k := by
    obtain ⟨i⟩ := ix
    obtain ⟨j⟩ := iy
    obtain ⟨link,l,r,ok⟩ := compatible_exists dis ne ny i j k
    exact ⟨_,i,j,link,l,r,ok,rfl⟩
  valid k u mem := by
    obtain ⟨i,j,link,l,r,⟨cross,left,right⟩,rfl⟩ := mem
    exact ((A.sound i).join_of_tables (B.sound j) dis link l r cross left right).number order

end Rankwidth
end
