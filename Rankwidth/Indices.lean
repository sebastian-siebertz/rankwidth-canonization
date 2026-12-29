module

public import Rankwidth.Words

/-! Forget the multiplicities of rows before indexing a table.
Two choices of representatives of the same ordered tuple give
identical port words, including at the empty root basis. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V C : Type} [Fintype V] [DecidableEq V] {G : Graph V C}
  {X : Finset V} {q : ℕ} {p r : Fin q → V}

def PortBasis.tuple (b : PortBasis G X p) (i : Fin q) : Ports G.edge X :=
  ⟨_,⟨⟨p i,b.inside i⟩,rfl⟩⟩

theorem PortBasis.same_word (b : PortBasis G X p) (d : PortBasis G X r)
    (same : b.tuple = d.tuple) : b.word = d.word := by
  funext x
  by_cases m : x ∈ X
  · apply (d.basis x m).unique _ (d.spec m)
    intro z hz
    rw [← b.spec m z hz]
    apply sum_congr rfl
    intro i _
    have eq : G.edge (p i) z = G.edge (r i) z :=
      congrArg (fun t : Ports G.edge X => t.val ⟨z,mem_compl.mpr hz⟩) (congrFun same i)
    rw [eq]
  · simp [word,m]

/-- The basis tuple is the index. Representatives never occur
in the entries. -/
abbrev Index (G : Graph V C) (X : Finset V) (q : ℕ) :=
  {t : Fin q → Ports G.edge X // ∃ (p : Fin q → V) (b : PortBasis G X p), b.tuple = t}

theorem index_bound (G : Graph V C) (X : Finset V) :
    Nat.card (Index G X (cutRank G.edge X)) ≤ 2 ^ (cutRank G.edge X ^ 2) :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (table_count G.edge X)

def PortBasis.index (b : PortBasis G X p) : Index G X q := ⟨b.tuple,p,b,rfl⟩

def Index.rep (i : Index G X q) := i.property.choose
theorem Index.basisOf (i : Index G X q) : PortBasis G X i.rep := i.property.choose_spec.choose

theorem Index.tuple_eq (i : Index G X q) : i.basisOf.tuple = i.val :=
  i.property.choose_spec.choose_spec

theorem PortBasis.index_word (b : PortBasis G X p) : b.index.basisOf.word = b.word :=
  b.index.basisOf.same_word b (Index.tuple_eq _)

theorem index_live (G : Graph V C) (X : Finset V) :
    Nonempty (Index G X (cutRank G.edge X)) := by
  obtain ⟨_,b⟩ := has_basis G X
  exact ⟨b.index⟩

structure Table (G : Graph V C) (X : Finset V) (q n : ℕ) where
  entry : Index G X q → Entry (Fin n) C (Fin q → Bit)
  sound : ∀ i, Displays G X i.basisOf.word (entry i)

theorem Table.displays {n : ℕ} (T : Table G X q n) (b : PortBasis G X p) :
    Displays G X b.word (T.entry b.index) := by
  simpa only [b.index_word] using T.sound b.index

omit [DecidableEq V] in
theorem rootBasis (G : Graph V C) : PortBasis G univ (Fin.elim0 : Fin 0 → V) where
  inside i := Fin.elim0 i
  basis _ _ := ⟨0,fun _ n => False.elim (n (mem_univ _)),fun _ _ => Subsingleton.elim _ _⟩

theorem root_unique (i : Index G univ 0) : i = (rootBasis G).index :=
  Subtype.ext (Subsingleton.elim _ _)

end Rankwidth
end
