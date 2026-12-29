module

public import Rankwidth.SeparatorSlots
public import Rankwidth.RowChoices

/-! A slot is indexed by two short lists of atoms. Updating an occupied slot takes a union. Each effective update increases the total size, counting one extra unit for each occupied slot. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open Rankwidth.Metric

def keys (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) :=
  subsets (univ : Finset V) j ×ˢ subsets (univ : Finset V) j

abbrev Key (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) := ↥(keys V j)
abbrev Table (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) := Key V j → Option (Finset V)

theorem key_count (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) :
    Fintype.card (Key V j) ≤ (Fintype.card V + 1)^(2*j) := by
  rw [Fintype.card_coe,keys,card_product,two_mul,pow_add]
  have bd := subsets_bound (univ : Finset V) j
  rw [card_univ] at bd
  exact Nat.mul_le_mul bd bd

def Member (f : Finset V → ℕ) (i : Key V j) (S : Finset V) :=
  Minimum f (i.val.1 ∪ i.val.2) i.val.1 S ∧ f S ≤ j

theorem member_exists (h : Connectivity f) (low : f X ≤ j) :
    ∃ i : Key V j, Member f i X := by
  obtain ⟨P,Q,p,q,m⟩ := h.slot X
  exact ⟨⟨(P,Q),mem_product.mpr ⟨subset_mem (subset_univ _) (p.trans low),
    subset_mem (subset_univ _) (q.trans low)⟩⟩,m,low⟩

variable {P : Finset V → Prop} {T : Table V j} {i : Key V j}

theorem Member.union (h : Connectivity f) (a : Member f i A) (b : Member f i B) :
    Member f i (A ∪ B) := by
  have u := a.1.join h b.1
  exact ⟨u,(u.optimal _ a.1.prescribed).trans a.2⟩

def Stored (T : Table V j) (S : Finset V) := ∃ i, T i = some S

def Sound (f : Finset V → ℕ) (P : Finset V → Prop) (T : Table V j) :=
  ∀ i S, T i = some S → Member f i S ∧ closure f j P S

def New (T : Table V j) (i : Key V j) (S : Finset V) :=
  ∀ U, T i = some U → ¬ S ⊆ U

def add (T : Table V j) (i : Key V j) (S : Finset V) : Table V j :=
  Function.update T i (some (S ∪ (T i).getD ∅))

theorem Sound.add_ok (h : Connectivity f) (ok : Sound f P T)
    (m : Member f i X) (d : closure f j P X) : Sound f P (add T i X) := by
  intro u S e
  by_cases eq : u = i
  · subst u
    rw [add,Function.update_self] at e
    cases t : T i with
    | none =>
      simp [t] at e
      exact e ▸ And.intro m d
    | some U =>
      simp [t] at e
      obtain ⟨prev,cl⟩ := ok i U t
      have cur := m.union h prev
      subst S
      exact ⟨cur,close_join d cl cur.2 (Subset.refl _)⟩
  rw [add,Function.update_of_ne eq] at e
  exact ok _ _ e

def units : Option (Finset V) → ℕ
  | none => 0
  | some S => S.card + 1

def used (T : Table V j) := ∑ i, units (T i)

def cap (V : Type) [Fintype V] (j : ℕ) := (Fintype.card V + 1)^(2*j+1)

theorem used_le (T : Table V j) : used T ≤ cap V j := by
  unfold used cap
  rw [pow_succ]
  apply (sum_le_card_nsmul _ _ (Fintype.card V + 1) ?_).trans
  · rw [smul_eq_mul,card_univ]
    exact Nat.mul_le_mul_right _ (key_count _ _)
  · intro i _
    cases T i with
    | none => exact Nat.zero_le _
    | some S => exact Nat.succ_le_succ (card_le_univ _)

theorem increases (fresh : New T i X) : used T < used (add T i X) := by
  have less : units (T i) < units (add T i X i) := by
    rw [add,Function.update_self]
    cases t : T i with
    | none => simp [units]
    | some U =>
      have lt : U ⊂ X ∪ U := ⟨subset_union_right,fun m => fresh U t (subset_union_left.trans m)⟩
      exact Nat.succ_lt_succ (card_lt_card lt)
  apply sum_lt_sum _ ⟨i,mem_univ _,less⟩
  intro u _
  by_cases h : u = i
  · subst u; exact less.le
  rw [add,Function.update_of_ne h]

end Slots

end Rankwidth
end
