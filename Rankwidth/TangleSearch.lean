module

public import Rankwidth.ReadWitness

/-! Branch on the orientation of each test and discard infeasible prefixes. Every remaining prefix comes from a tangle. At the final level it determines the tangle and gives the witness list. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Slots
open ClosedSides
variable {K L : Finset (Finset V)} {t : Tangle f j}

theorem Oracle.witnesses (h : Connectivity f) (zero : f ∅ = 0) (g : Oracle f t K) :
    let W := read f K (2*j+1) ∅ ∅
    Witnesses t W ∧ W.card ≤ 4^(j+1) ∧ ∀ U ∈ W, U.card ≤ j+1 := by
  have start : Progress f t.small ∅ := by intro S _ _; simp
  obtain ⟨le,ok,hit⟩ := g.good h zero (2*j+1) start start (by omega) (by simp) (by simp)
  refine ⟨?_,le.trans ?_,fun U m => (ok U m).2.1⟩
  · intro S low
    constructor
    · intro big
      obtain ⟨U,m,one⟩ := hit S (empty_subset _) (empty_subset _)
      exact ⟨U,m,one.resolve_right ((ok U m).2.2 _ ((t.orient S low).mpr big))⟩
    · rintro ⟨U,m,inc⟩ small
      exact (ok U m).2.2 _ small inc
  rw [show 4 = 2^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Classical in
def record (L : Finset (Finset V)) (t : Tangle f j) := L.filter t.small

def prefixes (f : Finset V → ℕ) (j : ℕ) (L : Finset (Finset V)) : Finset (Finset (Finset V)) := by
  classical
  exact L.powerset.filter fun K => ∃ t : Tangle f j, record L t = K

theorem prefix_iff : K ∈ prefixes f j L ↔ ∃ t : Tangle f j, record L t = K := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨t,rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),t,rfl⟩

theorem prefix_count (h : Connectivity f) (zero : f ∅ = 0) (j : ℕ) (L : Finset (Finset V)) :
    (prefixes f j L).card ≤ max 1 (Fintype.card V - 2) := by
  obtain ⟨T,_,all,cap,_⟩ := Tangle.catalogue h zero j
  have sub : prefixes f j L ⊆ T.image (record L) := by
    intro K m
    obtain ⟨t,rfl⟩ := prefix_iff.mp m
    exact mem_image.mpr ⟨t,all _,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

def demands (L K : Finset (Finset V)) (U : Finset V) :=
  U ∈ K ∨ ∃ S ∈ L, S ∉ K ∧ U = Sᶜ

theorem test_prefix (h : Connectivity f) (zero : f ∅ = 0)
    (low : ∀ S ∈ L, f S ≤ j) (sub : K ⊆ L) :
    ∃ (T : Table V j) (n : ℕ), Steps f (starting f j (demands L K)) (fun _ => none) T n ∧
      n ≤ cap V j ∧ (K ∈ prefixes f j L ↔ ¬ Stored T univ) := by
  classical
  have bound : ∀ U, demands L K U → f U ≤ j := by
    rintro U (m|⟨S,m,_,rfl⟩)
    · exact low _ (sub m)
    · rw [h.symm]; exact low _ m
  obtain ⟨T,n,steps,cap,ans⟩ := feasibility h zero bound
  refine ⟨T,n,steps,cap,?_⟩
  rw [← ans,prefix_iff]
  apply exists_congr
  intro t
  constructor
  · rintro rfl U (m|⟨S,m,n,rfl⟩)
    · exact (mem_filter.mp m).2
    exact (t.orient S (low S m)).mpr fun sm => n (mem_filter.mpr ⟨m,sm⟩)
  intro choose
  ext S
  rw [record,mem_filter]
  constructor
  · rintro ⟨m,g⟩
    by_contra no
    exact (t.orient _ (low _ m)).mp (choose _ (.inr ⟨S,m,no,rfl⟩)) g
  exact fun m => ⟨sub m,choose _ (.inl m)⟩

theorem next_level (f : Finset V → ℕ) (j : ℕ) (L : Finset (Finset V)) (X : Finset V) :
    prefixes f j (insert X L) ⊆
      prefixes f j L ∪ (prefixes f j L).image (insert X) := by
  classical
  intro K m
  obtain ⟨t,rfl⟩ := prefix_iff.mp m
  have old := (prefix_iff (f := f) (j := j) (L := L) (K := record L t)).mpr ⟨t,rfl⟩
  rw [record,filter_insert]
  split
  · exact mem_union_right _ (mem_image.mpr ⟨_,old,rfl⟩)
  · exact mem_union_left _ old

theorem output (h : Connectivity f) (zero : f ∅ = 0) (m : K ∈ prefixes f j (tests h j)) :
    ∃! t : Tangle f j, record (tests h j) t = K ∧
      Witnesses t (read f K (2*j+1) ∅ ∅) := by
  classical
  obtain ⟨t,rfl⟩ := prefix_iff.mp m
  refine ⟨t,⟨rfl,((oracle h zero t).witnesses h zero).1⟩,?_⟩
  rintro u ⟨e,_⟩
  apply determined h zero
  intro S mem
  have eq := congrArg (fun F : Finset (Finset V) => S ∈ F) e
  simpa [record,mem] using eq

end Slots

end Rankwidth
end
