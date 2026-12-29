module

public import Rankwidth.Trim

/-! A compressed key stores the two lists of exterior rows and the internal rectangle, with unused slots left blank. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

abbrev Slots (X : Finset V) (m : ℕ) := Fin m → Option ↥X

def Lists (u : Slots X m) (A : Finset V) : Prop :=
  ∀ x, x ∈ A ↔ ∃ i, ∃ a : ↥X, u i = some a ∧ a.val = x

omit [Fintype V] [DecidableEq V] in
theorem slots (sub : A ⊆ X) (bd : A.card ≤ m) : ∃ u : Slots X m, Lists u A := by
  let u (i : Fin m) : Option ↥X :=
    if h : i.val < A.card then
      let x := A.equivFin.symm ⟨i.val,h⟩
      some ⟨x.val,sub x.property⟩ else none
  refine ⟨u,fun x => ⟨fun h => ?_,?_⟩⟩
  · exact ⟨Fin.castLE bd (A.equivFin ⟨x,h⟩),⟨x,sub h⟩,by simp [u],rfl⟩
  · rintro ⟨i,a,h,rfl⟩
    by_cases v : i.val < A.card
    · simp [u,v] at h
      rw [← h]
      exact (A.equivFin.symm ⟨i.val,v⟩).property
    · simp [u,v] at h

abbrev Key (M : Matrix V V Bit) (X : Finset V) (m : ℕ) :=
  (Fin m → Option (Ports M X)) × (Fin m → Option (Ports M X)) × (Fin m → Fin m → Bit)

def name (M : Matrix V V Bit) (x : ↥X) : Ports M X :=
  ⟨(rectangle M X Xᶜ).row x,⟨x,rfl⟩⟩

def bit (M : Matrix V V Bit) : Option ↥X → Option ↥X → Bit
  | some x,some y => M x y
  | _,_ => 0

def key (M : Matrix V V Bit) (u v : Slots X m) : Key M X m :=
  (fun i => (u i).map (name M),fun i => (v i).map (name M),fun i j => bit M (u i) (v j))

def Realizes (M : Matrix V V Bit) (X : Finset V) (p : Pair V) (c : Key M X m) :=
  ∃ u v : Slots X m, Lists u p.1 ∧ Lists v p.2 ∧ key M u v = c

theorem Short.code {p : Pair V} (h : Short X m p) (M : Matrix V V Bit) :
    ∃ c : Key M X m, Realizes M X p c := by
  obtain ⟨u,l⟩ := slots h.inside.1 h.left
  obtain ⟨v,r⟩ := slots h.inside.2 h.right
  exact ⟨_,u,v,l,r,rfl⟩

theorem key_count (width : cutRank M X ≤ w) :
    Nat.card (Key M X (b+w)) ≤ 2^(5*(b+w)^2) := by
  classical
  let _ : Fintype (Ports M X) := Fintype.ofFinite _
  have bound : Fintype.card (Ports M X) ≤ 2^w := by
    rw [← Nat.card_eq_fintype_card]
    exact (port_count M X).trans (Nat.pow_le_pow_right (by decide) width)
  have plus : Fintype.card (Ports M X)+1 ≤ 2^(w+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow w 2 (by decide)
    omega
  rw [Nat.card_eq_fintype_card]
  simp only [Key,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
    show Fintype.card Bit = 2 from ZMod.card 2]
  have p := Nat.pow_le_pow_left plus (b+w)
  apply (Nat.mul_le_mul p (Nat.mul_le_mul_right _ p)).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.le_mul_self (b+w)]

end Rankwidth.CutDP
end
