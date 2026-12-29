module

public import Rankwidth.HierarchyMap
public import Rankwidth.RootSchedule
public import Rankwidth.Endpoints

/-! Start with arbitrary numberings. On a set of at most one vertex there is no freedom in a displayed table entry. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

def seed (G : Graph V C) (S : Finset V) : PieceTable G S :=
  let f := S.equivFin.symm
  { entry := fun i =>
      ⟨⟨G.edge.submatrix (fun j => (f j).val) (fun j => (f j).val),
        fun j => G.color (f j),fun _ _ => G.sym _ _,fun _ => G.loop _⟩,
        fun j => i.basisOf.word (f j)⟩
    sound := by
      intro i
      refine ⟨fun j => (f j).val,Subtype.val_injective.comp f.injective,?_,
        fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
      intro x
      constructor
      · intro h
        exact ⟨f.symm ⟨x,h⟩,by simp⟩
      · rintro ⟨i,rfl⟩
        exact (f i).property }

theorem Aligned.thin {S T : Finset V} {q r n m : ℕ} (iso : Iso G H e)
    (sets : ∀ i, i ∈ S ↔ e i ∈ T) (small : T.card ≤ 1)
    (A : Table G S q n) (B : Table H T r m) (rank : q = r) (size : n = m) : Aligned e A B := by
  subst r m
  apply Aligned.of_match
  intro i j names
  obtain ⟨f,_,cf,hf,af,nf⟩ := A.sound i
  obtain ⟨g,_,cg,hg,ag,ng⟩ := B.sound j
  have inside (x) := (cf (f x)).mpr ⟨x,rfl⟩
  have same (x) : g x = e (f x) :=
    card_le_one.mp small _ ((cg _).mpr ⟨x,rfl⟩) _ ((sets _).mp (inside x))
  cases h : A.entry i with
  | mk left l =>
    cases h' : B.entry j with
    | mk right r =>
      rw [h] at hf af nf
      rw [h'] at hg ag ng
      apply (Entry.mk.injEq ..).mpr
      refine ⟨(Graph.mk.injEq ..).mpr ⟨Matrix.ext ?_,funext ?_⟩,funext ?_⟩
      · intro x y
        exact (af x y).trans (by rw [ag,same,same,iso.edge])
      · intro x
        exact (hf x).trans (by rw [hg,same,iso.color])
      · intro x
        exact (nf x).trans ((ng x).trans (by rw [same,names _ (inside x)])).symm

theorem thin_map (iso : Iso G H e) (S : Finset V) (small : S.card ≤ 1)
    (A : Bank G id) (B : Bank H id) : Bank.At e e A B S := by
  apply Aligned.thin iso
  · intro x
    simp [expand_id]
  · simpa [expand_id] using small
  · rw [expand_id,expand_id,iso.rank]
  · simp [expand_id]

def start (G : Graph V C) : Bank G id := fun S => seed G (expand id S)

end Rankwidth
end
