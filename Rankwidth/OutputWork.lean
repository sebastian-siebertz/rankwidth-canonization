module

public import Rankwidth.RootWork

/-! Charge both marked computations and a marking and comparison step per extension test. Use the complete rows of the greedy scan and every ordered pair of the stabilizer chain. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace High
variable {n b : ℕ}

open Equiv LabelCost
def Extension (rules : ∀ i, DistanceRule (Fin n) i) (tag : (C × Option (Fin n)) ↪ ℕ)
    (G H : Graph (Fin n) C) : Fee n := fun S p out r =>
  ∃ K L s z, Root rules tag (mark G (tags S)) K s ∧
    Root rules tag (mark H (fun x => tags S (p.symm x))) L z ∧
    (out = true ↔ K = L) ∧ r = 1+(s+z)

theorem extensions (rules : ∀ i, DistanceRule (Fin n) i) (tag : (C × Option (Fin n)) ↪ ℕ)
    {G H : Graph (Fin n) C} (same : width G = width H) :
    Pays (isoTest ((hierarchy (fun i => (rules i).rule) tag).family.canonizer tag) G H)
      (Extension rules tag G H) (scale (width G) n ^ 20) := by
  intro S p
  obtain ⟨r,l,u⟩ := root rules tag (mark G (tags S))
  obtain ⟨s,h,v⟩ := root rules tag (mark H (fun x => tags S (p.symm x)))
  rw [mark_width,Fintype.card_fin] at u v
  rw [← same] at v
  have f := fits (width_spec G).1 n
  exact ⟨_,⟨_,_,r,s,l,h,by simp [isoTest],rfl⟩,f.plus (f.line f.large (by decide)) (f.plus u v)⟩

def Calculation (rules : ∀ i, DistanceRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G H : Graph (Fin n) C)
    (π : Perm (Fin n)) (S : Finset (Perm (Fin n))) (r : ℕ) :=
  let D := (hierarchy (fun i => (rules i).rule) tag).family.canonizer tag
  ∃ K x y z, Root rules enc G K x ∧ H = renumber K (finCongr (Fintype.card_fin n)) ∧
    Scan (isoTest D G H) (Extension rules tag G H) (vertices n) ∅ 1 π y ∧
    All (isoTest D G G) (Extension rules tag G G) S z ∧ r = (x+y)+z

theorem output (rules : ∀ i, DistanceRule (Fin n) i) (enc : C ↪ ℕ)
    (tag : (C × Option (Fin n)) ↪ ℕ) (G : Graph (Fin n) C) :
    let A := hierarchy (fun i => (rules i).rule) enc
    let H := A.family.numbered enc G
    let D := (hierarchy (fun i => (rules i).rule) tag).family.canonizer tag
    ∃ r, Calculation rules enc tag G H (witness (isoTest D G H) ∅ 1)
      (generators (isoTest D G G)) r ∧ r ≤ scale (width G) n ^ 26 := by
  intro A H D
  obtain ⟨x,h,u⟩ := root rules enc G
  rw [Fintype.card_fin] at u
  obtain ⟨_,iso⟩ := A.family.numbered_copy enc G
  obtain ⟨y,g,v⟩ := find_label (extensions rules tag iso.width_eq) ∅ 1
  obtain ⟨z,j,l⟩ := all_pairs (extensions rules tag (G := G) rfl)
  let b := scale (width G) n
  have f : Fits (width G) n b := fits (width_spec G).1 n
  have nn : n ≤ b^1 := f.line (Nat.le_of_succ_le f.size)
  have pay : b^20 ≤ b^20 := le_rfl
  have row : n*(n*b^20) ≤ b^22 := Fits.times nn (Fits.times nn pay)
  have chain := Fits.times (Fits.times nn nn) (f.plus (f.up pay (by decide)) row)
  have total := f.plus (f.up u (show 18 ≤ 22 by decide)) (v.trans row)
  exact ⟨_,⟨_,_,_,_,h,rfl,g,j,rfl⟩,f.plus (f.up total (by decide)) (l.trans chain)⟩


end High

end Rankwidth
end
