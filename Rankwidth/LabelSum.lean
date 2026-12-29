module

public import Rankwidth.TestSum

/-! The stabilizer chain processes all ordered pairs of vertices. Charge one initial feasibility test and at most one greedy completion to each pair. -/
@[expose] public section
noncomputable section
namespace Rankwidth
namespace LabelCost
open Finset Equiv Rankwidth.Metric
variable {n : ℕ} {C : Type} {t : Test (Fin n)}

variable {fee : Fee n} {b : ℕ}

def One (t : Test (Fin n)) (fee : Fee n) (i y : Fin n) (out : Perm (Fin n)) (r : ℕ) :=
  let S := first i
  let p := swap i y
  ∃ s, fee S p (t S p) s ∧
    if i ≤ y ∧ t S p = true then
      ∃ z, Scan t fee (vertices n) S p out z ∧ r = s+z
    else out = 1 ∧ r = s

def All (t : Test (Fin n)) (fee : Fee n) (out : Finset (Perm (Fin n))) (r : ℕ) :=
  ∃ (d : Fin n × Fin n → Perm (Fin n)) (c : Fin n × Fin n → ℕ),
    (∀ p, One t fee p.1 p.2 (d p) (c p)) ∧ out = univ.image d ∧ r = ∑ p, c p

theorem one (pay : Pays t fee b) (i y : Fin n) :
    ∃ r, One t fee i y (representative t i y) r ∧ r ≤ b + n*(n*b) := by
  obtain ⟨s,row,u⟩ := pay (first i) (swap i y)
  by_cases ok : i ≤ y ∧ t (first i) (swap i y) = true
  · obtain ⟨z,h,v⟩ := find_label pay (first i) (swap i y)
    refine ⟨s+z,⟨s,row,?_⟩,Nat.add_le_add u v⟩
    rw [ite_eq_left ok,representative,ite_eq_left ok]
    exact ⟨_,h,rfl⟩
  refine ⟨s,⟨s,row,?_⟩,by omega⟩
  rw [ite_eq_right ok,representative,ite_eq_right ok]
  exact ⟨rfl,rfl⟩

theorem all_pairs (pay : Pays t fee b) :
    ∃ r, All t fee (generators t) r ∧ r ≤ n*n*(b + n*(n*b)) := by
  choose c run le using fun p : Fin n × Fin n => one pay p.1 p.2
  refine ⟨_,⟨_,c,run,rfl,rfl⟩,?_⟩
  apply (sum_le_sum (fun p _ => le p)).trans
  simp [Fintype.card_prod]

def limit (k n : ℕ) :=
  let a := rootLimit k n
  let b := 2*a
  a + n*(n*b) + n*n*(b+n*(n*b))

def OutputRun (rules : ∀ i, FarRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G H : Graph (Fin n) C)
    (π : Perm (Fin n)) (S : Finset (Perm (Fin n))) (r : ℕ) :=
  let D := (hierarchy rules tag).family.canonizer tag
  ∃ K x y z, RootCost rules enc G K x ∧ H = renumber K (finCongr (Fintype.card_fin n)) ∧
    Scan (isoTest D G H) (Marked rules tag G H) (vertices n) ∅ 1 π y ∧
    All (isoTest D G G) (Marked rules tag G G) S z ∧ r = x+y+z

theorem output (rules : ∀ i, FarRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let A := hierarchy rules enc
    let H := A.family.numbered enc G
    let D := (hierarchy rules tag).family.canonizer tag
    ∃ r, OutputRun rules enc tag G H (witness (isoTest D G H) ∅ 1)
      (generators (isoTest D G G)) r ∧ r ≤ limit (width G) n := by
  intro A H D
  obtain ⟨x,h,u⟩ := root_cost rules enc G
  rw [Fintype.card_fin] at u
  obtain ⟨_,iso⟩ := A.family.numbered_copy enc G
  obtain ⟨y,g,v⟩ := find_label (marked_pays rules tag iso.width_eq) ∅ 1
  obtain ⟨z,j,l⟩ := all_pairs (marked_pays rules tag (G := G) rfl)
  exact ⟨_,⟨_,_,_,_,h,rfl,g,j,rfl⟩,Nat.add_le_add (Nat.add_le_add u v) l⟩

end LabelCost

end Rankwidth
end
