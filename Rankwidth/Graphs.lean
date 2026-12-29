module

public import Rankwidth.CutRank
public import Mathlib.Data.Fintype.Perm

/-! Colored graphs and the semantics of a numbered copy. Colors may
be arbitrary, for instance strings, or strings paired with indices. -/
@[expose] public section
namespace Rankwidth
open Finset
structure Graph (V C : Type) where
  edge : Matrix V V Bit
  color : V → C
  sym : ∀ i j, edge i j = edge j i
  loop : ∀ i, edge i i = 0

variable {V W U C : Type} {G : Graph V C} {H : Graph W C} {K : Graph U C}

structure Iso (G : Graph V C) (H : Graph W C) (e : V ≃ W) : Prop where
  color : ∀ x, H.color (e x) = G.color x
  edge : ∀ x y, H.edge (e x) (e y) = G.edge x y

theorem Iso.refl (G : Graph V C) : Iso G G (Equiv.refl V) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Iso.trans {e : V ≃ W} {d : W ≃ U} (a : Iso G H e) (b : Iso H K d) :
    Iso G K (e.trans d) :=
  ⟨fun x => (b.color _).trans (a.color x), fun x y => (b.edge _ _).trans (a.edge x y)⟩

theorem Iso.symm {e : V ≃ W} (a : Iso G H e) : Iso H G e.symm := by
  constructor
  · intro x; simpa using (a.color (e.symm x)).symm
  · intro x y; simpa using (a.edge (e.symm x) (e.symm y)).symm

theorem Iso.rank [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {e : V ≃ W} (a : Iso G H e) (X : Finset V) :
    cutRank H.edge (X.map e.toEmbedding) = cutRank G.edge X := by
  let i : ↥X ≃ ↥(X.map e.toEmbedding) :=
    e.subtypeEquiv (by intro x; simp)
  let j : ↥Xᶜ ≃ ↥((X.map e.toEmbedding)ᶜ) :=
    e.subtypeEquiv (by intro x; simp)
  unfold cutRank
  rw [← Matrix.rank_submatrix (rectangle H.edge _ _) i j]
  congr 1
  ext x y
  exact a.edge _ _

def Aut (G : Graph V C) : Subgroup (Equiv.Perm V) where
  carrier := {e | Iso G G e}
  one_mem' := Iso.refl G
  mul_mem' := fun {a b} ha hb => Iso.trans (e := b) (d := a) hb ha
  inv_mem' := fun {a} h => Iso.symm (e := a) h

/-- All labelings to a fixed target, with no arbitrary choice of generators. -/
theorem coset {e : V ≃ W} (h : Iso G H e) (d : V ≃ W) :
    Iso G H d ↔ ∃ a ∈ Aut G, a.trans e = d := by
  constructor
  · intro hd
    exact ⟨d.trans e.symm, hd.trans h.symm, by ext; simp⟩
  · rintro ⟨a,ha,rfl⟩
    exact Iso.trans ha h

/-- The extension test marks a set of vertices by distinct names.
The partial injection is the restriction of p to this set. -/
def mark (G : Graph V C) (label : V → Option U) : Graph V (C × Option U) where
  edge := G.edge
  color x := (G.color x, label x)
  sym := G.sym
  loop := G.loop

def tags [DecidableEq V] (S : Finset V) (x : V) : Option V :=
  if x ∈ S then some x else none

theorem marked_iff [DecidableEq V] (S : Finset V) (p d : V ≃ W) :
    Iso (mark G (tags S)) (mark H (fun x => tags S (p.symm x))) d ↔
      Iso G H d ∧ ∀ x ∈ S, d x = p x := by
  constructor
  · intro h
    refine ⟨⟨fun x => congrArg Prod.fst (h.color x), h.edge⟩, ?_⟩
    intro x hx
    have q : tags S (p.symm (d x)) = tags S x := congrArg Prod.snd (h.color x)
    unfold tags at q
    rw [ite_eq_left hx] at q
    split at q
    · exact p.symm_apply_eq.mp (Option.some.inj q)
    · contradiction
  · rintro ⟨h,fix⟩
    refine ⟨?_,h.edge⟩
    intro x
    change (H.color (d x),tags S (p.symm (d x))) = (G.color x,tags S x)
    rw [h.color]
    by_cases hx : x ∈ S
    · rw [fix x hx, p.symm_apply_apply]
    have hn : p.symm (d x) ∉ S := by
      intro m
      have q := fix _ m
      rw [p.apply_symm_apply] at q
      exact hx (d.injective q ▸ m)
    simp [tags,hx,hn]

/-- A canonizer has to return an isomorphic graph on the standard ground set,
and be invariant for every isomorphism of its inputs. -/
structure Canonizer (V C : Type) [Fintype V] where
  run : Graph V C → Graph (Fin (Fintype.card V)) C
  copy : ∀ G, ∃ e, Iso G (run G) e
  invariant : ∀ {G H : Graph V C} {e}, Iso G H e → run G = run H

theorem Canonizer.complete [Fintype V] (F : Canonizer V C) (G H : Graph V C) :
    F.run G = F.run H ↔ ∃ e, Iso G H e := by
  refine ⟨fun h => ?_, fun ⟨_,i⟩ => F.invariant i⟩
  obtain ⟨e,he⟩ := F.copy G
  obtain ⟨d,hd⟩ := F.copy H
  rw [h] at he
  exact ⟨_,he.trans hd.symm⟩

theorem extension_test [Fintype V] [DecidableEq V] (F : Canonizer V (C × Option V))
    (G H : Graph V C) (S : Finset V) (p : Equiv.Perm V) :
    F.run (mark G (tags S)) = F.run (mark H (fun x => tags S (p.symm x))) ↔
    ∃ d : Equiv.Perm V, Iso G H d ∧ ∀ x ∈ S, d x = p x := by
  rw [F.complete]
  exact exists_congr fun d => marked_iff S p d

end Rankwidth
