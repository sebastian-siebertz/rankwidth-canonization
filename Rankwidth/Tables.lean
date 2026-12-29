module

public import Rankwidth.Graphs

/-! Section 3. Gluing numbered copies with exterior port names. The
copy's index type is independent of the original set of vertices. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V I J C P Q R : Type}

structure Entry (I C P : Type) where
  graph : Graph I C
  name : I → P

/-- The order on the copy covers the piece exactly once. -/
def Displays (G : Graph V C) (X : Finset V) (p : V → P) (a : Entry I C P) : Prop :=
  ∃ e : I → V, Function.Injective e ∧ (∀ x, x ∈ X ↔ ∃ i, e i = x) ∧
    (∀ i, a.graph.color i = G.color (e i)) ∧
    (∀ i j, a.graph.edge i j = G.edge (e i) (e j)) ∧ ∀ i, a.name i = p (e i)

def PortNames (G : Graph V C) (X : Finset V) (p : V → P) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, p x = p y ↔ ∀ z ∉ X, G.edge x z = G.edge y z

/-- A representative is chosen only at ports that actually occur. -/
noncomputable def rep (X : Finset V) (p : V → P) (u : P) (h : X.Nonempty) : V := by
  classical
  exact if e : ∃ x ∈ X, p x = u then e.choose else h.choose

noncomputable def join (a : Entry I C P) (b : Entry J C Q)
    (link : P → Q → Bit) (l : P → R) (r : Q → R) : Entry (I ⊕ J) C R where
  graph := {
    color := Sum.elim a.graph.color b.graph.color
    edge := Matrix.of fun i j => match i,j with
      | .inl x,.inl y => a.graph.edge x y
      | .inr x,.inr y => b.graph.edge x y
      | .inl x,.inr y => link (a.name x) (b.name y)
      | .inr y,.inl x => link (a.name x) (b.name y)
    sym := by
      intro i j
      cases i <;> cases j
      · exact a.graph.sym _ _
      · rfl
      · rfl
      · exact b.graph.sym _ _
    loop := by
      rintro (i|i)
      · exact a.graph.loop _
      · exact b.graph.loop _ }
  name := Sum.elim (l ∘ a.name) (r ∘ b.name)

variable [DecidableEq V] {G : Graph V C} {X Y : Finset V} {p : V → P} {q : V → Q}
  {a : Entry I C P} {b : Entry J C Q} {s : V → R}

theorem Displays.join_of_tables (da : Displays G X p a) (db : Displays G Y q b)
    (dis : Disjoint X Y) (link : P → Q → Bit) (l : P → R) (r : Q → R)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, link (p x) (q y) = G.edge x y)
    (left : ∀ x ∈ X, l (p x) = s x) (right : ∀ y ∈ Y, r (q y) = s y) :
    Displays G (X ∪ Y) s (join a b link l r) := by
  obtain ⟨i,ii,ix,ic,ie,ip⟩ := da
  obtain ⟨j,jj,jy,jc,je,jq⟩ := db
  have xi (u) := (ix _).mpr ⟨u,rfl⟩
  have yj (v) := (jy _).mpr ⟨v,rfl⟩
  have ne (u v) : i u ≠ j v := fun e => disjoint_left.mp dis (xi u) (e.symm ▸ yj v)
  have link_eq (u v) : link (a.name u) (b.name v) = G.edge (i u) (j v) := by
    rw [ip,jq]; exact cross _ (xi u) _ (yj v)
  refine ⟨Sum.elim i j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (u|v) (w|z) h
    · exact congrArg Sum.inl (ii h)
    · exact False.elim (ne u z h)
    · exact False.elim (ne w v h.symm)
    · exact congrArg Sum.inr (jj h)
  · intro x
    rw [mem_union,ix,jy]
    exact ⟨fun h => h.elim (fun ⟨u,e⟩ => ⟨.inl u,e⟩) (fun ⟨v,e⟩ => ⟨.inr v,e⟩),
      by rintro ⟨(u|v),e⟩; exact Or.inl ⟨u,e⟩; exact Or.inr ⟨v,e⟩⟩
  · rintro (u|v)
    · exact ic u
    · exact jc v
  · rintro (u|v) (w|z)
    · exact ie u w
    · exact link_eq u z
    · exact (link_eq w v).trans (G.sym _ _)
    · exact je v z
  · rintro (u|v)
    · exact (congrArg l (ip u)).trans (left _ (xi u))
    · exact (congrArg r (jq v)).trans (right _ (yj v))

omit [DecidableEq V] in
theorem rep_spec (h : X.Nonempty) (p : V → P) {x} (hx : x ∈ X) :
    rep X p (p x) h ∈ X ∧ p (rep X p (p x) h) = p x := by
  have e : ∃ z ∈ X, p z = p x := ⟨x,hx,rfl⟩
  simp only [rep,dite_eq_left e]
  exact e.choose_spec

/-- Link bits and parent names can be read using any representatives of
the child ports. No isomorphism of an isolated child needs to extend. -/
theorem Displays.glue (da : Displays G X p a) (db : Displays G Y q b)
    (dis : Disjoint X Y) (hx : X.Nonempty) (hy : Y.Nonempty)
    (px : PortNames G X p) (py : PortNames G Y q) (ps : PortNames G (X ∪ Y) s) :
    Displays G (X ∪ Y) s (join a b
      (fun u v => G.edge (rep X p u hx) (rep Y q v hy))
      (fun u => s (rep X p u hx)) (fun v => s (rep Y q v hy))) := by
  apply da.join_of_tables db dis
  · intro x ax y ay
    obtain ⟨mx,ex⟩ := rep_spec hx p ax
    obtain ⟨my,ey⟩ := rep_spec hy q ay
    rw [(px _ mx _ ax).mp ex _ (fun h => disjoint_left.mp dis h my), G.sym x,
      (py _ my _ ay).mp ey _ (disjoint_left.mp dis ax), G.sym y x]
  · intro x ax
    obtain ⟨mx,ex⟩ := rep_spec hx p ax
    apply (ps _ (mem_union_left _ mx) _ (mem_union_left _ ax)).mpr
    exact fun z hz => (px _ mx _ ax).mp ex z (fun h => hz (mem_union_left _ h))
  · intro x ax
    obtain ⟨mx,ex⟩ := rep_spec hy q ax
    apply (ps _ (mem_union_right _ mx) _ (mem_union_right _ ax)).mpr
    exact fun z hz => (py _ mx _ ax).mp ex z (fun h => hz (mem_union_right _ h))

omit [DecidableEq V] in
theorem Displays.root [Fintype V] {u : V → P} (d : Displays G univ u a) :
    ∃ e, Iso G a.graph e := by
  obtain ⟨i,ii,ix,ic,ie,_⟩ := d
  let e := Equiv.ofBijective i ⟨ii, fun v => (ix v).mp (mem_univ _)⟩
  exact ⟨_,Iso.symm (e := e) ⟨fun v => (ic v).symm,fun v w => (ie v w).symm⟩⟩

omit [DecidableEq V] in
/-- Transporting a numbered copy keeps its entries literally unchanged. -/
theorem Displays.transport {W : Type} {H : Graph W C} {e : V ≃ W}
    {p' : W → P} (d : Displays G X p a) (h : Iso G H e)
    (names : ∀ x ∈ X, p' (e x) = p x) :
    Displays H (X.map e.toEmbedding) p' a := by
  obtain ⟨i,ii,ix,ic,ie,ip⟩ := d
  refine ⟨e ∘ i,e.injective.comp ii,?_,fun u => (ic u).trans (h.color _).symm,
    fun u v => (ie u v).trans (h.edge _ _).symm,?_⟩
  · intro w
    rw [mem_map_equiv, ix]
    exact exists_congr fun u => e.eq_symm_apply
  · exact fun u => (ip u).trans (names _ ((ix _).mpr ⟨u,rfl⟩)).symm

/-- Two gluing procedures with the same child entries agree whenever
both display the parent via the same concatenation of the embeddings. -/
theorem join_congr {link link' : P → Q → Bit} {l l' : P → R} {r r' : Q → R}
    (cross : ∀ i j, link (a.name i) (b.name j) = link' (a.name i) (b.name j))
    (left : ∀ i, l (a.name i) = l' (a.name i))
    (right : ∀ j, r (b.name j) = r' (b.name j)) :
    join a b link l r = join a b link' l' r' := by
  have n : Sum.elim (l ∘ a.name) (r ∘ b.name) =
      Sum.elim (l' ∘ a.name) (r' ∘ b.name) := by
    funext x; cases x with
    | inl i => exact left i
    | inr j => exact right j
  have m : (join a b link l r).graph.edge = (join a b link' l' r').graph.edge := by
    ext x y
    cases x <;> cases y
    · rfl
    · exact cross _ _
    · exact cross _ _
    · rfl
  unfold join at *
  simp only [Entry.mk.injEq, Graph.mk.injEq]
  exact ⟨⟨m,trivial⟩,n⟩

end Rankwidth
