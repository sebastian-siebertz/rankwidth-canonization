module

public import Rankwidth.Labelings
public import Rankwidth.Tables
public import Mathlib.Data.List.Lex

/-! Taking minima at the root. We separate the proof for an arbitrary
invariant family from its exhaustive, factorial-size example. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V C : Type} {n : ℕ}

/-- An unambiguous numbered adjacency matrix with colors in its first column. -/
def key (enc : C ↪ ℕ) (H : Graph (Fin n) C) : List (List ℕ) :=
  List.ofFn fun i => enc (H.color i) :: List.ofFn (fun j => (H.edge i j).val)

theorem key_injective (enc : C ↪ ℕ) : Function.Injective (key (n := n) enc) := by
  intro G H eq
  have line (i : Fin n) := List.cons.inj (congrFun (List.ofFn_injective eq) i)
  have hc : G.color = H.color := funext fun i => enc.injective (line i).1
  have he : G.edge = H.edge := by
    ext i j
    exact ZMod.val_injective 2 (congrFun (List.ofFn_injective (line i).2) j)
  cases G; cases H
  congr

def renumber (G : Graph V C) (e : V ≃ Fin n) : Graph (Fin n) C where
  edge := G.edge.submatrix e.symm e.symm
  color := G.color ∘ e.symm
  sym := fun _ _ => G.sym _ _
  loop := fun _ => G.loop _

theorem renumber_iso (G : Graph V C) (e : V ≃ Fin n) : Iso G (renumber G e) e := by
  constructor <;> intros <;> simp [renumber]

variable [Fintype V]

/-- Obligations for a rule producing the root candidates. The size of
the family and the cost of constructing it are separate issues. -/
structure RootFamily (V C : Type) [Fintype V] where
  pool : Graph V C → Finset (Graph (Fin (Fintype.card V)) C)
  nonempty : ∀ G, (pool G).Nonempty
  sound : ∀ G, ∀ H ∈ pool G, ∃ e, Iso G H e
  natural : ∀ {G H : Graph V C} {e}, Iso G H e → pool G = pool H

def RootFamily.canonizer (F : RootFamily V C) (enc : C ↪ ℕ) : Canonizer V C where
  run G := ((F.pool G).exists_min_image (key enc) (F.nonempty G)).choose
  copy G := F.sound _ _ ((F.pool G).exists_min_image (key enc) (F.nonempty G)).choose_spec.1
  invariant := by
    intro G H e iso
    have hg := ((F.pool G).exists_min_image (key enc) (F.nonempty G)).choose_spec
    have hh := ((F.pool H).exists_min_image (key enc) (F.nonempty H)).choose_spec
    apply key_injective enc
    exact le_antisymm (hg.2 _ (by rw [F.natural iso]; exact hh.1))
      (hh.2 _ (by rw [← F.natural iso]; exact hg.1))

/-- The semantics are inhabited even without a decomposition algorithm.
This construction examines all numberings and has no FPT claim. -/
def exhaustive (V C : Type) [Fintype V] : RootFamily V C := by
  classical
  let choices (G : Graph V C) := univ.image (renumber (n := Fintype.card V) G)
  have mem (G : Graph V C) (H) : H ∈ choices G ↔ ∃ e, Iso G H e := by
    constructor
    · intro h
      obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact ⟨e,renumber_iso G e⟩
    · rintro ⟨e,h⟩
      refine mem_image.mpr ⟨e,mem_univ _,?_⟩
      have m : (renumber G e).edge = H.edge := by
        ext i j; exact h.symm.edge i j
      have c : (renumber G e).color = H.color := funext fun i => h.symm.color i
      have extG : ∀ A B : Graph (Fin (Fintype.card V)) C, A.edge = B.edge →
          A.color = B.color → A = B := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp; tauto
      exact extG _ _ m c
  refine ⟨choices,fun G => ⟨_,(mem G _).mpr ⟨_,renumber_iso G (Fintype.equivFin V)⟩⟩,
    fun G H h => (mem G H).mp h,?_⟩
  intro G H e i
  ext K
  rw [mem,mem]
  exact ⟨fun ⟨_,j⟩ => ⟨_,i.symm.trans j⟩,fun ⟨_,j⟩ => ⟨_,i.trans j⟩⟩

end Rankwidth
end
