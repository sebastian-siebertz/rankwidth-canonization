module

public import Rankwidth.LayoutMinor

/-! A finite description to compare before minimizing the child lists.
Every specification has exactly 6d slots. Unused slots may repeat
a vertex. In the zero-rank case there are no slots and no roles are needed. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Finset Matrix Minor Roles Layout

structure Offer (b : ℕ) where
  d : ℕ
  r : ℕ
  width : d ≤ b
  roles : r ≤ 2*b
  layout : Layout (Fin d) (Fin r) (Fin (6*d))
  table : Matrix (Fin (6*d)) (Fin (6*d)) Bit
  valid : layout.Valid table

namespace Offer
variable {V D : Type} [DecidableEq V] [DecidableEq D]
  {c : V → D} {M : Matrix V V Bit} {P : Finset V} {p : Minor M} {b : ℕ}

def Possible (M : Matrix V V Bit) (c : V → D) (o : Offer b) :=
  ∃ (f : D → Option (Fin o.r)) (v : Fin (6*o.d) → V), Exact f ∧
    (∀ i, f (c (v i)) = some (o.layout.role i)) ∧ common M c v = o.table

def value (o : Offer b) := o.layout.prize o.table

def Best (M : Matrix V V Bit) (c : V → D) (o : Offer b) :=
  Possible M c o ∧ ∀ u : Offer b, Possible M c u →
    u.d ≤ o.d ∧ (u.d = o.d → u.value ≤ o.value)

omit [DecidableEq V] [DecidableEq D] in
theorem pad {n : ℕ} (le : P.card ≤ n) (pos : 0 < n → P.Nonempty) :
    Nonempty (Listing P (Fin n)) := by
  classical
  by_cases k : 0 < n
  · have : Nonempty ↥P := nonempty_coe_sort.mpr (pos k)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥P ≤ Fintype.card (Fin n) by simpa)
    let f := Function.invFun e
    refine ⟨fun i => (f i).val,fun x => ⟨fun m => ?_,fun ⟨i,h⟩ => h ▸ (f i).property⟩⟩
    obtain ⟨j,h⟩ := Function.invFun_surjective e.injective (⟨x,m⟩ : ↥P)
    exact ⟨j,congrArg Subtype.val h⟩
  · have nz : n = 0 := by omega
    subst n
    have e : P = ∅ := card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0,fun x => by simp [e]⟩

variable [Fintype V]

theorem offer_of_minor (sym : ∀ i j, M i j = M j i)
    (sep : p.separated c) (bd : p.size ≤ b) (ok : Allowed p c P) :
    ∃ o : Offer b, Possible M c o ∧ o.d = p.size ∧
      o.value = score p c P + score (p.flip sym) c P := by
  have pos (h : 0 < 6*p.size) : P.Nonempty := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < p.size by omega)
    exact ⟨p.row i,ok.1 (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))⟩
  obtain ⟨s⟩ := pad ok.2.2 pos
  let T := p.touched c
  let e := T.equivFin
  let a : Fin T.card ↪ D := ⟨fun i => (e.symm i).val,fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  have inside (i) : c (s.vertex i) ∈ T :=
    mem_expand.mp (ok.2.1 ((s.covers _).mpr ⟨i,rfl⟩))
  let role := fun i => e ⟨_,inside i⟩
  have hit (i) : c (s.vertex i) = a (role i) := by
    exact (congrArg Subtype.val (e.symm_apply_apply ⟨_,inside i⟩)).symm
  obtain ⟨h,hr,valid,w⟩ := of_minor sep
    (show p.size = Fintype.card (Fin p.size) by simp) ok.1 hit ok.2.1
  let o : Offer b := ⟨p.size,T.card,bd,(p.touched_size c).trans (Nat.mul_le_mul_left _ bd),
    h,common M c s.vertex,valid⟩
  refine ⟨o,?_,rfl,w.prize_eq sym⟩
  let f (x : D) := if m : x ∈ T then some (e ⟨x,m⟩) else none
  refine ⟨f,s.vertex,?_,?_,rfl⟩
  · intro r
    refine ⟨a r,?_,?_⟩
    · change f (e.symm r).val = some r
      simp [f]
    · intro x hx
      unfold f at hx
      split at hx
      · exact congrArg Subtype.val (e.eq_symm_apply.mpr (Option.some.inj hx))
      · contradiction
  · intro i
    change f (c (s.vertex i)) = some (h.role i)
    simp [f,hr,role,inside]

theorem possible_minor {o : Offer b} {v : Fin (6*o.d) → V} {f : D → Option (Fin o.r)}
    (ex : Exact f) (pos : ∀ i, f (c (v i)) = some (o.layout.role i))
    (eq : common M c v = o.table) :
    ∃ (P : Finset V) (s : Listing P (Fin (6*o.d))) (a : Fin o.r ↪ D) (p : Minor M),
      s.vertex = v ∧ Represents s a o.layout p c ∧ Allowed p c P := by
  let P := univ.image v
  let s : Listing P (Fin (6*o.d)) := ⟨v,fun x => by simp [P]⟩
  obtain ⟨a,hit⟩ := assignment ex pos
  have h : o.layout.Valid (common M c s.vertex) := eq.symm ▸ o.valid
  obtain ⟨p,w,ok⟩ := to_minor (s := s) hit h (by simp)
  exact ⟨P,s,a,p,rfl,w,ok⟩

end Offer
end Rankwidth.Probe
end
