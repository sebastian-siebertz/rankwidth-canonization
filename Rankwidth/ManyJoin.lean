module

public import Rankwidth.Tables
public import Rankwidth.Records

/-! A child may have any index type. Their ordered concatenation is
represented by a dependent sum, so there is no padding. The equations
for the output determine a unique entry. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D C R S : Type} {J : D → Type} {G : Graph V C}
  {X : Finset V} {c : V → D} {s : V → S} {r : V → R}
  {E : ∀ i, Entry (J i) C (S × R)} {link : R → R → Bit}

structure Assembled (E : ∀ i, Entry (J i) C (S × R)) (link : R → R → Bit)
    (out : Entry (Sigma J) C S) : Prop where
  colors : ∀ i u, out.graph.color ⟨i,u⟩ = (E i).graph.color u
  names : ∀ i u, out.name ⟨i,u⟩ = ((E i).name u).1
  within : ∀ i u v, out.graph.edge ⟨i,u⟩ ⟨i,v⟩ = (E i).graph.edge u v
  across : ∀ i j, i ≠ j → ∀ u v, out.graph.edge ⟨i,u⟩ ⟨j,v⟩ =
    link ((E i).name u).2 ((E j).name v).2

theorem Assembled.unique {A B : Entry (Sigma J) C S} (p : Assembled E link A)
    (q : Assembled E link B) : A = B := by
  have hc : A.graph.color = B.graph.color := funext fun ⟨i,u⟩ =>
    (p.colors i u).trans (q.colors i u).symm
  have hn : A.name = B.name := funext fun ⟨i,u⟩ => (p.names i u).trans (q.names i u).symm
  have he : A.graph.edge = B.graph.edge := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      exact (p.within i u v).trans (q.within i u v).symm
    · exact (p.across i j h u v).trans (q.across i j h u v).symm
  rcases A with ⟨⟨_,_,_,_⟩,_⟩
  rcases B with ⟨⟨_,_,_,_⟩,_⟩
  exact (Entry.mk.injEq ..).mpr ⟨(Graph.mk.injEq ..).mpr ⟨he,hc⟩,hn⟩

variable [DecidableEq D]

def child (X : Finset V) (c : V → D) (i : D) := X.filter fun x => c x = i

theorem assemble (copies : ∀ i, Displays G (child X c i) (fun x => (s x,r x)) (E i))
    (cross : ∀ x ∈ X, ∀ y ∈ X, c x ≠ c y → link (r x) (r y) = G.edge x y) :
    ∃ out, Assembled E link out ∧ Displays G X s out := by
  choose e inj onto colors edges names using copies
  have hit (i) (u : J i) : e i u ∈ X ∧ c (e i u) = i :=
    mem_filter.mp ((onto i _).mpr ⟨u,rfl⟩)
  let a : Sigma J → V := fun t => e t.1 t.2
  let out : Entry (Sigma J) C S := {
    graph := {
      color := G.color ∘ a
      edge := G.edge.submatrix a a
      sym := fun _ _ => G.sym _ _
      loop := fun _ => G.loop _ }
    name := s ∘ a }
  refine ⟨out,⟨fun i u => (colors i u).symm,fun i u => (congrArg Prod.fst (names i u)).symm,
    fun i u v => (edges i u v).symm,?_⟩,a,?_,?_,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro i j ne u v
    rw [names,names]
    exact (cross _ (hit i u).1 _ (hit j v).1 (by rwa [(hit i u).2,(hit j v).2])).symm
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    change e i u = e j v at eq
    have same := (hit i u).2.symm.trans ((congrArg c eq).trans (hit j v).2)
    subst j
    exact congrArg (Sigma.mk i) (inj i eq)
  · intro x
    constructor
    · intro m
      obtain ⟨u,h⟩ := (onto (c x) x).mp (mem_filter.mpr ⟨m,rfl⟩)
      exact ⟨⟨c x,u⟩,h⟩
    · rintro ⟨⟨i,u⟩,rfl⟩
      exact (hit i u).1

end Rankwidth
end
