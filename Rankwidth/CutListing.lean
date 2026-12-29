module

public import Rankwidth.Listing

/-! Enumerating tuples of cuts using the same weighted optimization at every prefix. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {D : Type} [DecidableEq D] [DecidableEq I] {a : V → D} {L H : Finset D}
  {cost : D → Finset I → K}

variable {H : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {p : H → ℕ} {t : ∀ i, Tangle (cutRank M ∘ expand a) (p i)}
  {W : H → Finset (Finset D)} {j : I → ℕ}
  {R : Type} [LinearOrderedAddCommMonoidWithTop R] {E : Type} [AddCommMonoid E]

open Classical MinTropical

def bit (U : I → Finset D) (q : D × I) := q.1 ∈ U q.2

def fixBit (P : D → Finset I → Prop) (q : D × I) (d : Bool) (x : D) (s : Finset I) :=
  P x s ∧ (x = q.1 → (q.2 ∈ s ↔ d = true))

variable (t) (slot : H → I) (big : H → Prop) (mass : D → Finset I → E)
    (priceFn : D → Finset I → R) (j) (e : E) (r : R) (P : D → Finset I → Prop)

def goals :=
  univ.filter fun U => accepts M a j P U ∧ agrees t slot big U ∧
    totalMass mass U = e ∧ totalMass priceFn U ≤ r

omit [Fintype H] [DecidableEq H] in
theorem goals_branch (q : D × I) (d : Bool) :
    Listing.branch bit (goals t j slot big mass priceFn e r P) q d =
      goals t j slot big mass priceFn e r (fixBit P q d) := by
  apply Finset.ext
  intro U
  rw [Listing.branch,mem_filter]
  unfold goals
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and,accepts,fixBit,
    forall_and,forall_eq,bit,pattern,mem_filter]
  tauto

omit [Fintype H] [DecidableEq H] in
theorem enumerate :
    let F := goals t j slot big mass priceFn e r P
    let n := Fintype.card D * Fintype.card I
    ∃ tr, Listing.Walk bit F univ.toList tr ∧ tr.out.Nodup ∧
      (∀ U, U ∈ tr.out ↔ U ∈ F) ∧ tr.delay ≤ 3*n+2 ∧ tr.calls ≤ 1 + 2*tr.out.length*n := by
  intro F n
  have split : Listing.Split bit F univ.toList := by
    intro U _ Z _ h
    funext i
    ext x
    exact h (x,i) (by simp)
  obtain ⟨tr,h⟩ := Listing.split_walk split
  exact ⟨tr,h,h.exact.1,h.exact.2,by simpa [n] using h.wait_bound.2.2,
    by simpa [n] using h.total⟩

theorem goals_query (sym : ∀ i j, M i j = M j i)
    (ok : ∀ i, Witnesses (t i) (W i)) (low : ∀ i, j (slot i) ≤ p i)
    (tree : Tree (cutRank M ∘ expand a) w univ) (hj : ∀ i, j i ≤ b) (good : r < ⊤) :
    ∃ T : (H → Finset D) → Bag I V (AddMonoidAlgebra (MinTropical R) E),
      (∀ u, Run M a (tracked mass (price (require P slot big u) priceFn)) b w univ (T u)) ∧
      ((goals t j slot big mass priceFn e r P).Nonempty ↔
        ∃ u ∈ Fintype.piFinset W, untrop ((count (T u) M (blank I V) j).coeff e) ≤ r) := by
  choose T h using fun u =>
    run_exists sym (tracked mass (price (require P slot big u) priceFn)) b tree
  refine ⟨T,h,?_⟩
  simp only [goals,Finset.Nonempty,mem_filter,mem_univ,true_and,
    fun u => (h u).optimizes sym hj e r good]
  constructor
  · rintro ⟨U,acc,ori,eq,le⟩
    obtain ⟨u,m,z⟩ := (oriented sym ok slot big low U P).mp ⟨acc,ori⟩
    exact ⟨u,m,U,z,eq,le⟩
  rintro ⟨u,m,U,z,eq,le⟩
  obtain ⟨acc,ori⟩ := (oriented sym ok slot big low U P).mpr ⟨u,m,z⟩
  exact ⟨U,acc,ori,eq,le⟩

end Joint

end Rankwidth.CutDP
end
