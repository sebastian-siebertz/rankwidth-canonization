module

public import Rankwidth.CutCode

/-! Equal keys are interchangeable. Match a pivot by its slot and an outside vertex by itself. The resulting submatrix gives the rank inequality in each direction. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

def Link (M : Matrix V V Bit) (u v : Slots X m) (x y : V) :=
  (x ∈ Xᶜ ∧ x = y) ∨ ∃ i, ∃ a b : ↥X, u i = some a ∧ v i = some b ∧
    x = a.val ∧ y = b.val ∧ name M a = name M b

theorem links {u v : Slots X m} (l : Lists u A) (r : Lists v B)
    (same : ∀ i, (u i).map (name M) = (v i).map (name M))
    (sub : R ⊆ Xᶜ) (x : ↥(A ∪ R)) : ∃ y : ↥(B ∪ R), Link M u v x y := by
  rcases mem_union.mp x.property with h|h
  · obtain ⟨i,a,hi,eq⟩ := (l _).mp h
    have e := same i
    rw [hi] at e
    cases hv : v i with
    | none => simp [hv] at e
    | some b =>
      have m := (r b.val).mpr ⟨i,b,hv,rfl⟩
      exact ⟨⟨b,mem_union_left _ m⟩,.inr ⟨i,a,b,hi,hv,eq.symm,rfl,by simpa [hv] using e⟩⟩
  · exact ⟨⟨x,mem_union_right _ h⟩,.inl ⟨sub h,rfl⟩⟩

theorem key_read (sym : ∀ i j, M i j = M j i) {u v u' v' : Slots X m}
    (eq : key M u v = key M u' v') {x y x' y' : V}
    (h : Link M u u' x x') (g : Link M v v' y y') : M x y = M x' y' := by
  rcases h with ⟨mx,rfl⟩|⟨i,a,b,ha,hb,rfl,rfl,ab⟩ <;>
    rcases g with ⟨my,rfl⟩|⟨j,c,d,hc,hd,rfl,rfl,cd⟩
  · rfl
  · rw [sym x c,sym x d]
    exact congrFun (congrArg Subtype.val cd) ⟨x,mx⟩
  · exact congrFun (congrArg Subtype.val ab) ⟨y,my⟩
  · have e := congrFun (congrFun (congrArg (fun z => z.2.2) eq) i) j
    simpa [key,ha,hb,hc,hd,bit] using e

variable {p q : Pair V} {c : Key M X m}

theorem Realizes.le (sym : ∀ i j, M i j = M j i) (h : Realizes M X p c) (g : Realizes M X q c)
    (r : R ⊆ Xᶜ) (s : S ⊆ Xᶜ) :
    (rectangle M (p.1 ∪ R) (p.2 ∪ S)).rank ≤ (rectangle M (q.1 ∪ R) (q.2 ∪ S)).rank := by
  obtain ⟨u,v,l1,r1,e⟩ := h
  obtain ⟨u',v',l2,r2,f⟩ := g
  have eq := e.trans f.symm
  choose i left using links l1 l2 (M := M) (congrFun (congrArg Prod.fst eq)) r
  choose j right using links r1 r2 (M := M) (congrFun (congrArg (fun z => z.2.1) eq)) s
  have mat : rectangle M (p.1 ∪ R) (p.2 ∪ S) =
      (rectangle M (q.1 ∪ R) (q.2 ∪ S)).submatrix i j :=
    Matrix.ext fun x y => key_read sym eq (left x) (right y)
  rw [mat]
  exact Matrix.rank_submatrix_le ..

theorem Realizes.same (sym : ∀ i j, M i j = M j i) (h : Realizes M X p c) (g : Realizes M X q c) :
    Same M X p q := fun _ r _ s => le_antisymm (h.le sym g r s) (g.le sym h r s)

end Rankwidth.CutDP
end
