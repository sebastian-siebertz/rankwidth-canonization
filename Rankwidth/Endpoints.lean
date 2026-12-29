module

public import Rankwidth.BinaryMap
public import Rankwidth.Pipeline

/-! Initial and final tables. An index of the whole graph is unique,
so an invariant root table gives the singleton candidate family needed
for the labeling reduction, with no minimization over numberings. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {e : V ≃ W} {q n : ℕ}

def singleTable (G : Graph V C) (x : V) (q : ℕ) : Table G {x} q 1 where
  entry i :=
    ⟨⟨0,fun _ => G.color x,fun _ _ => rfl,fun _ => rfl⟩,fun _ => i.basisOf.word x⟩
  sound i := by
    refine ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _,?_,fun _ => rfl,?_,fun _ => rfl⟩
    · intro v
      simp [eq_comm]
    · exact fun _ _ => (G.loop x).symm

theorem single_map (iso : Iso G H e) (x : V) (q : ℕ) :
    Matches e (singleTable G x q) (singleTable H (e x) q) := by
  intro i j names
  simp only [singleTable,iso.color,names x (mem_singleton_self _)]

def emptyTable (G : Graph V C) : Table G ∅ 0 0 where
  entry _ := ⟨⟨0,Fin.elim0,fun _ _ => rfl,fun _ => rfl⟩,Fin.elim0⟩
  sound _ := ⟨Fin.elim0,fun i => Fin.elim0 i,by simp,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Candidates.combine {X : Finset V} {Y : Finset W}
    {A : Candidates G X q n} {B : Candidates H Y q n}
    (enc : C ↪ ℕ)
    (same : ∀ i j, Across e i j → A.pool i = B.pool j) :
    Matches e (A.select enc) (B.select enc) :=
  fun i j h => A.select_eq enc B i j (same i j h)

def Table.output (A : Table G univ 0 n) := (A.entry (rootBasis G).index).graph

theorem Table.output_iso (A : Table G univ 0 n) : ∃ f, Iso G A.output f :=
  (A.sound (rootBasis G).index).root

theorem Table.output_eq {A : Table G univ 0 n} {B : Table H univ 0 n}
    (agree : Matches e A B) : A.output = B.output := by
  apply congrArg Entry.graph
  exact agree _ _ (fun _ _ => Subsingleton.elim _ _)

structure RootTables (V C : Type) [Fintype V] [DecidableEq V] where
  build : ∀ G : Graph V C, Table G univ 0 (Fintype.card V)
  natural : ∀ {G H : Graph V C} {e}, Iso G H e → Matches e (build G) (build H)

def RootTables.family (A : RootTables V C) : RootFamily V C where
  pool G := {(A.build G).output}
  nonempty _ := singleton_nonempty _
  sound G H m := (mem_singleton.mp m).symm ▸ (A.build G).output_iso
  natural := by
    intro G H e iso
    rw [Table.output_eq (A.natural iso)]

theorem RootTables.canonization (A : RootTables (Fin n) C)
    (B : RootTables (Fin n) (C × Option (Fin n))) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let H := A.family.numbered enc G
    let D := B.family.canonizer tag
    let π := witness (isoTest D G H) ∅ 1
    let S := generators (isoTest D G G)
    (∀ K, H = A.family.numbered enc K ↔ ∃ e, Iso G K e) ∧
    Iso G H π ∧ S.card ≤ n*n ∧ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = Aut G ∧
      ∀ d, Iso G H d ↔ ∃ a ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), a.trans π = d :=
  A.family.canonization enc B.family tag G

end Rankwidth
end
