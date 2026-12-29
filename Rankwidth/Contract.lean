module

public import Rankwidth.TerminalCall

/-! Rebuild a contracted instance directly from a partition of the
active region. All original vertices stay available. The only other
atom is the exterior, and it is created only when nonempty. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {S X : Finset D} {F : Finset (Finset D)} {f : Finset V → ℕ} {a : V → D} {k : ℕ}

structure Instance (f : Finset V → ℕ) (k : ℕ) (a : V → D) (X : Finset D) : Prop where
  onto : Function.Surjective a
  passive : Xᶜ.card ≤ 1
  active : ∀ i ∈ X, Active f (expand a {i})
  outside : ∀ i ∉ X, Movable f (expand a {i})
  low : ∀ i, f (expand a {i}) ≤ k

theorem Instance.moves (I : Instance f k a X) (h : Connectivity f) (x : D) :
    Movable f (expand a {x}) := by
  by_cases m : x ∈ X
  · exact (I.active x m).movable h
  · exact I.outside x m

structure PiecesOf (S : Finset D) (F : Finset (Finset D)) : Prop where
  parts : ∀ B ∈ F, B.Nonempty ∧ B ⊆ S
  cover : ∀ x ∈ S, ∃! B, B ∈ F ∧ x ∈ B

namespace PiecesOf

def ground (S : Finset D) (F : Finset (Finset D)) :=
  if S = univ then F else insert Sᶜ F

def inc (S : Finset D) (F : Finset (Finset D)) : ↥F ↪ ↥(ground S F) where
  toFun B := ⟨B,by unfold ground; split; exact B.property; exact mem_insert_of_mem B.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : ↥(ground S F) => z.val) h)

def region (S : Finset D) (F : Finset (Finset D)) := univ.map (inc S F)

theorem mem_region (B : ↥(ground S F)) : B ∈ region S F ↔ B.val ∈ F := by
  constructor
  · intro m
    obtain ⟨A,_,rfl⟩ := mem_map.mp m
    exact A.property
  · intro m
    exact mem_map.mpr ⟨⟨B,m⟩,mem_univ _,rfl⟩

theorem region_card : (region S F).card = F.card := by simp [region]

theorem exterior {B : ↥(ground S F)} (m : B ∉ region S F) :
    B.val = Sᶜ ∧ S ≠ univ := by
  have n := mt (mem_region B).mpr m
  have g := B.property
  unfold ground at g
  split at g
  · contradiction
  · exact ⟨(mem_insert.mp g).resolve_right n,by assumption⟩

theorem few : (region S F)ᶜ.card ≤ 1 := by
  apply card_le_one.mpr
  intro B bm A am
  exact Subtype.ext ((exterior (mem_compl.mp bm)).1.trans (exterior (mem_compl.mp am)).1.symm)

omit [Fintype D] [DecidableEq D] in
theorem not_outside (P : PiecesOf S F) {A : Finset D} (m : A ∈ F) {x : D} (out : x ∉ S) :
    x ∉ A := fun n => out ((P.parts A m).2 n)

theorem total (P : PiecesOf S F) (x : D) : ∃! B : ↥(ground S F), x ∈ B.val := by
  by_cases m : x ∈ S
  · obtain ⟨A,⟨g,u⟩,unique⟩ := P.cover x m
    refine ⟨inc S F ⟨A,g⟩,u,?_⟩
    intro B h
    by_cases inF : B ∈ region S F
    · exact Subtype.ext (unique _ ⟨(mem_region _).mp inF,h⟩)
    · rw [(exterior inF).1] at h
      exact False.elim (mem_compl.mp h m)
  · have ne : S ≠ univ := fun eq => m (eq.symm ▸ mem_univ _)
    refine ⟨⟨Sᶜ,by simp [ground,ne]⟩,mem_compl.mpr m,?_⟩
    intro B h
    by_cases inF : B ∈ region S F
    · exact False.elim (P.not_outside ((mem_region B).mp inF) m h)
    · exact Subtype.ext (exterior inF).1

def contract (P : PiecesOf S F) (a : V → D) (x : V) := (P.total (a x)).choose

omit [Fintype V] [DecidableEq V] in
theorem contract_eq (P : PiecesOf S F) (a : V → D) (x : V) (B : ↥(ground S F)) :
    P.contract a x = B ↔ a x ∈ B.val := by
  constructor
  · rintro rfl
    exact (P.total (a x)).choose_spec.1
  · exact fun m => (P.total (a x)).unique (P.total (a x)).choose_spec.1 m

omit [DecidableEq V] in
theorem fiber (P : PiecesOf S F) (a : V → D) (B : ↥(ground S F)) :
    expand (P.contract a) {B} = expand a B.val := by
  ext x
  simp [mem_expand,contract_eq]

omit [DecidableEq V] in
theorem support (P : PiecesOf S F) (a : V → D) :
    expand (P.contract a) (region S F) = expand a S := by
  ext x
  rw [mem_expand,mem_expand,mem_region]
  have h := (P.contract_eq a x _).mp rfl
  constructor
  · intro m
    exact (P.parts _ m).2 h
  · intro m
    obtain ⟨A,⟨hit,z⟩,_⟩ := P.cover _ m
    rw [(P.contract_eq a x (inc S F ⟨A,hit⟩)).mpr z]
    exact hit

theorem next (P : PiecesOf S F) (onto : Function.Surjective a)
    (live : ∀ B ∈ F, Active f (expand a B) ∧ f (expand a B) ≤ k)
    (outside : S ≠ univ → Movable f (expand a Sᶜ) ∧ f (expand a Sᶜ) ≤ k) :
    Instance f k (P.contract a) (region S F) := by
  constructor
  · intro B
    have ne : B.val.Nonempty := by
      by_cases m : B ∈ region S F
      · exact (P.parts _ ((mem_region _).mp m)).1
      · rw [(exterior m).1]
        by_contra! empty
        apply (exterior m).2
        ext x
        have no : x ∉ Sᶜ := by simp [empty]
        simpa using no
    obtain ⟨i,m⟩ := ne
    obtain ⟨x,rfl⟩ := onto i
    exact ⟨x,(P.contract_eq _ _ _).mpr m⟩
  · exact few
  · intro i m
    rw [fiber]
    exact (live _ ((mem_region _).mp m)).1
  · intro i m
    rw [fiber,(exterior m).1]
    exact (outside (exterior m).2).1
  · intro i
    rw [fiber]
    by_cases m : i ∈ region S F
    · exact (live _ ((mem_region _).mp m)).2
    · rw [(exterior m).1]
      exact (outside (exterior m).2).2

end PiecesOf
end Rankwidth
end
