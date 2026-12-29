module

public import Rankwidth.Indices
public import Rankwidth.Canon

/-! Taking minima at an intermediate table. The admissible candidates
are specified by a predicate. They are finite even with infinitely many
available colors, because every candidate displays the same input piece. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W C U : Type} {G : Graph V C} {H : Graph W C}
  {X : Finset V} {Y : Finset W} {n q : ℕ}

def Entry.code (enc : C ↪ ℕ) (a : Entry (Fin n) C (Fin q → Bit)) :=
  key enc a.graph ++ List.ofFn fun i => List.ofFn fun j => (a.name i j).val

theorem Entry.code_injective (enc : C ↪ ℕ) :
    Function.Injective (Entry.code (n := n) (q := q) enc) := by
  rintro ⟨g,p⟩ ⟨h,r⟩ eq
  have len : (key enc g).length = (key enc h).length := by simp [key]
  obtain ⟨a,b⟩ := List.append_inj eq len
  have ge : g = h := key_injective enc a
  have pe : p = r := by
    funext i j
    exact ZMod.val_injective 2
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective b) i)) j)
  exact congrArg₂ Entry.mk ge pe

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] in
theorem finite_entries (p : V → U) :
    {a : Entry (Fin n) C U | Displays G X p a}.Finite := by
  let build (e : Fin n → V) : Entry (Fin n) C U :=
    ⟨⟨G.edge.submatrix e e,G.color ∘ e,fun _ _ => G.sym _ _,fun _ => G.loop _⟩,p ∘ e⟩
  apply (Set.finite_range build).subset
  rintro ⟨⟨m,c,h,l⟩,u⟩ ⟨e,_,_,color,edge,name⟩
  refine ⟨e,?_⟩
  exact (Entry.mk.injEq ..).mpr ⟨(Graph.mk.injEq ..).mpr
    ⟨(Matrix.ext edge).symm,(funext color).symm⟩,(funext name).symm⟩

structure Candidates (G : Graph V C) (X : Finset V) (q n : ℕ) where
  pool : Index G X q → Set (Entry (Fin n) C (Fin q → Bit))
  live : ∀ i, (pool i).Nonempty
  valid : ∀ i, ∀ a ∈ pool i, Displays G X i.basisOf.word a

namespace Candidates
variable (A : Candidates G X q n) (enc : C ↪ ℕ)

theorem minimum (i : Index G X q) :
    ∃ a ∈ A.pool i, ∀ b ∈ A.pool i, Entry.code enc a ≤ Entry.code enc b := by
  classical
  have fin : (A.pool i).Finite :=
    (finite_entries (G := G) (X := X) (n := n) i.basisOf.word).subset (fun _ => A.valid i _)
  obtain ⟨x,m⟩ := A.live i
  obtain ⟨a,ma,le⟩ := exists_min_image fin.toFinset (Entry.code enc)
    ⟨x,fin.mem_toFinset.mpr m⟩
  exact ⟨a,fin.mem_toFinset.mp ma,fun b hb => le _ (fin.mem_toFinset.mpr hb)⟩

def select : Table G X q n where
  entry i := (A.minimum enc i).choose
  sound i := A.valid i _ (A.minimum enc i).choose_spec.1

theorem select_eq (B : Candidates H Y q n) (i : Index G X q) (j : Index H Y q)
    (same : A.pool i = B.pool j) : (A.select enc).entry i = (B.select enc).entry j := by
  have l := (A.minimum enc i).choose_spec
  have r := (B.minimum enc j).choose_spec
  apply Entry.code_injective enc
  exact le_antisymm (l.2 _ (same.symm ▸ r.1)) (r.2 _ (same ▸ l.1))

end Candidates
end Rankwidth
end
