module

public import Rankwidth.RootCost

/-! Charge the two marked graphs in an extension test. In the search for an image we can evaluate the full row before looking for the first successful candidate. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace LabelCost
open Finset Equiv Rankwidth.Metric
variable {n : ℕ} {C : Type} {t : Test (Fin n)}

abbrev Fee (n : ℕ) := Finset (Fin n) → Perm (Fin n) → Bool → ℕ → Prop

def Marked (rules : ∀ i, FarRule (Fin n) i) (tag : (C × Option (Fin n)) ↪ ℕ)
    (G H : Graph (Fin n) C) : Fee n := fun S p out r =>
  ∃ K L s z, RootCost rules tag (mark G (tags S)) K s ∧
    RootCost rules tag (mark H (fun x => tags S (p.symm x))) L z ∧
    (out = true ↔ K = L) ∧ r = s+z

def Pays (t : Test (Fin n)) (fee : Fee n) (b : ℕ) :=
  ∀ S p, ∃ r, fee S p (t S p) r ∧ r ≤ b

theorem marked_pays (rules : ∀ i, FarRule (Fin n) i) (tag : (C × Option (Fin n)) ↪ ℕ)
    {G H : Graph (Fin n) C} (same : width G = width H) :
    Pays (isoTest ((hierarchy rules tag).family.canonizer tag) G H)
      (Marked rules tag G H) (2 * rootLimit (width G) n) := by
  intro S p
  obtain ⟨r,l,u⟩ := root_cost rules tag (mark G (tags S))
  obtain ⟨s,h,v⟩ := root_cost rules tag (mark H (fun x => tags S (p.symm x)))
  rw [mark_width,Fintype.card_fin] at u v
  rw [← same] at v
  exact ⟨r+s,⟨_,_,r,s,l,h,by simp [isoTest],rfl⟩,by omega⟩

inductive Scan (t : Test (Fin n)) (fee : Fee n) :
    List (Fin n) → Finset (Fin n) → Perm (Fin n) → Perm (Fin n) → ℕ → Prop
  | stop (S : Finset (Fin n)) (p : Perm (Fin n)) : Scan t fee [] S p p 0
  | miss {x : Fin n} {xs : List (Fin n)} {S : Finset (Fin n)} {p : Perm (Fin n)}
      (r : Fin n → ℕ)
      (row : ∀ y, fee (insert x S) (move p x y) (t (insert x S) (move p x y)) (r y))
      (no : (vertices n).find? (candidate t S p x) = none) :
      Scan t fee (x :: xs) S p p (∑ y, r y)
  | hit {x y : Fin n} {xs : List (Fin n)} {S : Finset (Fin n)} {p u : Perm (Fin n)} {s : ℕ}
      (r : Fin n → ℕ)
      (row : ∀ z, fee (insert x S) (move p x z) (t (insert x S) (move p x z)) (r z))
      (ok : (vertices n).find? (candidate t S p x) = some y)
      (tail : Scan t fee xs (insert x S) (move p x y) u s) :
      Scan t fee (x :: xs) S p u ((∑ z, r z) + s)

variable {fee : Fee n} {b : ℕ}

theorem scan (pay : Pays t fee b) (xs : List (Fin n)) (S : Finset (Fin n)) (p : Perm (Fin n)) :
    ∃ r, Scan t fee xs S p (search t (vertices n) xs S p) r ∧ r ≤ xs.length * (n*b) := by
  induction xs generalizing S p with
  | nil => exact ⟨_,.stop _ _,by simp⟩
  | cons x xs ih =>
    choose r row le using fun y => pay (insert x S) (move p x y)
    have cap : ∑ y, r y ≤ n*b := by
      apply (sum_le_sum (fun y _ => le y)).trans
      simp
    rw [search,List.length_cons,add_mul,one_mul]
    cases q : (vertices n).find? (candidate t S p x) with
    | none => exact ⟨_,.miss r row q,by omega⟩
    | some y =>
      obtain ⟨s,h,u⟩ := ih (insert x S) (move p x y)
      exact ⟨_,.hit r row q h,by omega⟩

theorem find_label (pay : Pays t fee b) (S : Finset (Fin n)) (p : Perm (Fin n)) :
    ∃ r, Scan t fee (vertices n) S p (witness t S p) r ∧ r ≤ n*(n*b) := by
  simpa only [vertices,List.length_finRange,witness] using scan pay (vertices n) S p

end LabelCost

end Rankwidth
end
