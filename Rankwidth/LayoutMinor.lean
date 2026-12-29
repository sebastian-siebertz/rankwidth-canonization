module

public import Rankwidth.VisibleScore

/-! The two directions of the correspondence between numerical layouts
and actual separated minors on a child partition. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe.Layout
open Finset Matrix Minor Roles
variable {V D R Z I : Type} [DecidableEq V] [DecidableEq D]
  [DecidableEq R] [Fintype I] [DecidableEq I]
  {c : V → D} {M : Matrix V V Bit} {P : Finset V}
  {h : Layout I R Z} {s : Listing P Z} {a : R ↪ D} {p : Minor M}

omit [DecidableEq V] [DecidableEq I] in
theorem roles_image {J : Type} [Fintype J] {role : Z → R} {v : Z → V}
    (pos : ∀ i, c (v i) = a (role i)) (l : I → Z) (u : J → V) (e : I ≃ J)
    (matchAt : ∀ i, v (l i) = u (e i)) :
    univ.image (c ∘ u) = (univ.image (role ∘ l)).map a := by
  classical
  ext d
  simp only [mem_map,mem_image,mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨_,⟨i,rfl⟩,by rw [← pos,matchAt]⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨e i,by rw [← matchAt,pos]⟩

omit [DecidableEq V] [DecidableEq R] [DecidableEq I] [Fintype I] in
theorem same_minor {role : Z → R} {v : Z → V} (pos : ∀ z, c (v z) = a (role z))
    (l r : I → Z) (ne : ∀ i j, role (l i) ≠ role (r j)) :
    (common M c v).submatrix l r = M.submatrix (v ∘ l) (v ∘ r) := by
  ext i j
  simp [common,mask,pos,ne i j]

omit [DecidableEq V] [DecidableEq D] [DecidableEq R] [DecidableEq I] [Fintype I] in
theorem assignment {f : D → Option R} {role : Z → R} {v : Z → V} (ex : Exact f)
    (pos : ∀ i, f (c (v i)) = some (role i)) :
    ∃ a : R ↪ D, ∀ i, c (v i) = a (role i) := by
  choose u hu using fun r => (ex r).exists
  have inj : Function.Injective u := fun i j eq =>
    Option.some.inj ((hu i).symm.trans ((congrArg f eq).trans (hu j)))
  exact ⟨⟨u,inj⟩,fun i => (ex _).unique (pos i) (hu _)⟩

variable [Fintype V] [Fintype Z]

theorem to_minor (pos : ∀ z, c (s.vertex z) = a (h.role z))
    (ok : h.Valid (common M c s.vertex)) (few : Fintype.card Z ≤ 6*Fintype.card I) :
    ∃ p : Minor M, Represents s a h p c ∧ Allowed p c P := by
  have nz := ok.inv
  rw [same_minor pos h.row h.col ok.apart] at nz
  let u : Minor M := ⟨I,s.vertex ∘ h.row,s.vertex ∘ h.col,nz⟩
  have sub : u.probes ⊆ P := by
    intro x m
    apply (s.covers x).mpr
    rcases mem_union.mp m with l | r
    · obtain ⟨i,_,rfl⟩ := mem_image.mp l
      exact ⟨h.row i,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact ⟨h.col i,rfl⟩
  have sep : u.separated c := by
    intro i j
    change c (s.vertex (h.row i)) ≠ c (s.vertex (h.col j))
    rw [pos,pos]
    exact a.injective.ne (ok.apart i j)
  have l : u.rowRoles c = h.A.map a := roles_image pos h.row _ (Equiv.refl I) (fun _ => rfl)
  have r : u.colRoles c = h.B.map a := roles_image pos h.col _ (Equiv.refl I) (fun _ => rfl)
  refine ⟨u,⟨pos,sep,rfl,sub,l,r⟩,sub,?_,?_⟩
  · intro x m
    obtain ⟨z,rfl⟩ := (s.covers _).mp m
    rw [mem_expand,pos,show u.touched c = u.rowRoles c ∪ u.colRoles c from rfl,l,r,
      ← map_union,mem_map']
    exact ok.support z
  · have eq : P = univ.image s.vertex := by ext x; simp [s.covers]
    rw [eq]
    exact card_image_le.trans (card_univ.le.trans few)

omit [Fintype Z] in
theorem of_minor (sep : p.separated c) (size : p.size = Fintype.card I)
    (inc : p.probes ⊆ P) {role : Z → R} (pos : ∀ z, c (s.vertex z) = a (role z))
    (sub : P ⊆ expand c (p.touched c)) :
    ∃ h : Layout I R Z, h.role = role ∧ h.Valid (common M c s.vertex) ∧ Represents s a h p c := by
  let e : I ≃ p.L := Fintype.equivOfCardEq size.symm
  have pick (i : I) := (s.covers _).mp (inc (mem_union_left p.cols
    (mem_image_of_mem p.row (mem_univ (e i)))))
  have take (i : I) := (s.covers _).mp (inc (mem_union_right p.rows
    (mem_image_of_mem p.col (mem_univ (e i)))))
  choose l hl using pick
  choose r hr using take
  let h : Layout I R Z := ⟨role,l,r⟩
  have L : p.rowRoles c = h.A.map a := roles_image pos l p.row e hl
  have T : p.colRoles c = h.B.map a := roles_image pos r p.col e hr
  have ne (i j) : role (l i) ≠ role (r j) := by
    intro eq
    apply sep (e i) (e j)
    rw [← hl,← hr,pos,pos,eq]
  refine ⟨h,rfl,⟨ne,?_,?_⟩,pos,sep,size,inc,L,T⟩
  · intro z
    have m := mem_expand.mp (sub ((s.covers _).mpr ⟨z,rfl⟩))
    rw [pos,show p.touched c = p.rowRoles c ∪ p.colRoles c from rfl,L,T,← map_union,mem_map'] at m
    exact m
  · have eq : M.submatrix (s.vertex ∘ l) (s.vertex ∘ r) =
        (M.submatrix p.row p.col).submatrix e e := by
      ext i j
      simp [hl,hr]
    change ((common M c s.vertex).submatrix l r).det ≠ 0
    rw [same_minor pos l r ne,eq,det_submatrix_equiv_self]
    exact p.inv

end Rankwidth.Probe.Layout
end
