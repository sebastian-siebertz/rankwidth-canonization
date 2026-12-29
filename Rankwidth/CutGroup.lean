module

public import Rankwidth.CutBatch

/-! Sum the counts in each occupied key and keep just one shortened pair of pivot sets. The representative may depend on the input order. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Batch
variable {T U W Z : Batch V} {Y : Finset V}

namespace Encode
variable (e : Encode M X b w T)
open Classical

def occupied := (T.low M b).image e.val

def rep (c : Key M X (b+w)) : Pair V :=
  if h : c ∈ e.occupied then e.pair (mem_image.mp h).choose else (∅,∅)

def group : Batch V where
  Index := Key M X (b+w)
  ids := e.occupied
  showPair := e.rep
  weight c := ∑ i ∈ T.low M b with e.val i = c, T.weight i

theorem represents (c : Key M X (b+w)) (h : c ∈ e.occupied) :
    Short X (b+w) (e.rep c) ∧ Realizes M X (e.rep c) c := by
  let i := (mem_image.mp h).choose
  have data : i ∈ T.low M b ∧ e.val i = c := (mem_image.mp h).choose_spec
  obtain ⟨m,l⟩ := mem_filter.mp data.1
  obtain ⟨size,_,real⟩ := e.spec i m l
  rw [rep,dite_eq_left h]
  rw [data.2] at real
  exact ⟨size,real⟩

theorem within : e.group.Within X :=
  fun c m => (e.represents c m).1.inside

theorem size (width : cutRank M X ≤ w) :
    e.group.ids.card ≤ 2^(5*(b+w)^2) := by
  let _ : Fintype (Key M X (b+w)) := Fintype.ofFinite _
  apply (card_le_univ e.occupied).trans
  rw [← Nat.card_eq_fintype_card]
  exact key_count width

theorem correct (sym : ∀ i j, M i j = M j i) : Agrees M X b e.group T := by
  intro R r S s j l
  rw [low_count T M R S l]
  unfold count
  rw [← sum_fiberwise_of_maps_to (s := T.low M b) (t := e.occupied) (g := e.val)
    (fun i m => mem_image_of_mem _ m) (fun i => T.weight i * score M R S j (T.showPair i))]
  change ∑ c ∈ e.occupied, (∑ i ∈ T.low M b with e.val i = c, T.weight i) *
    score M R S j (e.rep c) = _
  apply sum_congr rfl
  intro c hc
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨m,eq⟩ := mem_filter.mp hi
  obtain ⟨u,v⟩ := mem_filter.mp m
  obtain ⟨_,same,real⟩ := e.spec i u v
  rw [eq] at real
  have agree := ((e.represents c hc).2.same sym real).trans same
  rw [score,score,agree R r S s]

end Encode
end Batch

end Rankwidth.CutDP
end
