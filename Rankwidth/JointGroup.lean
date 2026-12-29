module

public import Rankwidth.JointBatch

/-! Group simultaneous colorings by tuples of occupied keys, adding their coefficients. The exponent in the state count is linear in the number of cuts. -/
@[expose] public section
noncomputable section
namespace Rankwidth.CutDP
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {M : Matrix V V Bit} {X A B R S : Finset V} {b w m : ℕ}

namespace Joint
variable {I K : Type} [Fintype I] [CommSemiring K] {Y : Finset V}

variable {T U W Z : Bag I V K} {j : I → ℕ}

namespace Encode
variable (e : Encode M X b w T)
open Classical

def occupied := (low T M b).image e.val

def rep (c : I → Key M X (b+w)) : State I V :=
  if h : c ∈ e.occupied then e.pair (mem_image.mp h).choose else fun _ => (∅,∅)

def group : Bag I V K where
  Index := I → Key M X (b+w)
  ids := e.occupied
  states := e.rep
  weight c := ∑ i ∈ low T M b with e.val i = c, T.weight i

omit [CommSemiring K] in
theorem represents (c : I → Key M X (b+w)) (h : c ∈ e.occupied) (t : I) :
    Short X (b+w) (e.rep c t) ∧ Realizes M X (e.rep c t) (c t) := by
  let i := (mem_image.mp h).choose
  have data : i ∈ low T M b ∧ e.val i = c := (mem_image.mp h).choose_spec
  obtain ⟨m,l⟩ := mem_filter.mp data.1
  obtain ⟨size,_,real⟩ := e.spec i m l t
  rw [rep,dite_eq_left h]
  rw [data.2] at real
  exact ⟨size,real⟩

theorem within : Within e.group X := fun c h t => (e.represents c h t).1.inside

theorem size (width : cutRank M X ≤ w) :
    e.group.ids.card ≤ 2^(5*(b+w)^2*Fintype.card I) := by
  let _ : Fintype (Key M X (b+w)) := Fintype.ofFinite _
  apply (card_le_univ e.occupied).trans
  rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := Key M X (b+w)),pow_mul]
  exact Nat.pow_le_pow_left (key_count width) _

theorem correct (sym : ∀ i j, M i j = M j i) : Agrees M X b e.group T := by
  intro r h j l
  rw [low_count T M r l]
  unfold count
  rw [← sum_fiberwise_of_maps_to (s := low T M b) (t := e.occupied) (g := e.val)
    (fun i m => mem_image_of_mem _ m) (fun i => test M (T.states i) r j (T.weight i))]
  change ∑ c ∈ e.occupied, test M (e.rep c) r j (∑ i ∈ low T M b with e.val i = c, T.weight i) = _
  apply sum_congr rfl
  intro c hc
  have agree (i) (hi : i ∈ (low T M b).filter (fun i => e.val i = c)) :
      orders M (glue (e.rep c) r) = orders M (glue (T.states i) r) := by
    obtain ⟨m,eq⟩ := mem_filter.mp hi
    obtain ⟨u,v⟩ := mem_filter.mp m
    funext t
    obtain ⟨_,same,real⟩ := e.spec i u v t
    rw [eq] at real
    exact (((e.represents c hc t).2.same sym real).trans same) _ (h t).1 _ (h t).2
  unfold test
  split
  next ok =>
    apply sum_congr rfl
    intro i hi
    rw [← agree i hi,ite_eq_left ok]
  next bad =>
    symm
    apply sum_eq_zero
    intro i hi
    rw [← agree i hi,ite_eq_right bad]

end Encode

end Joint

end Rankwidth.CutDP
end
