module

public import Rankwidth.OrderBudget

/-! Use one common rank limit for all intermediate tables of a suitable-set computation. The small-set sweep can start above the repair threshold. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

def localSteps (k n : ℕ) := sweepSteps k n + n*markerSteps (550*k)

variable {T : Terminal (cutRank G.edge ∘ expand a) k j}
  (tree : Tree (cutRank G.edge) k univ) (pos : 1 ≤ k)
  (live : ∀ x ∈ X, Active (cutRank G.edge) (expand a {x}))
  (low : cutRank G.edge (expand a X) ≤ 35*k)

include tree pos live low

theorem small_cost (atoms : ∀ i, cutRank G.edge (expand a {i}) ≤ k)
    (few : X.card < 6*k) (given : points X ⊆ F) (enc : C ↪ ℕ) (A : Bank G a) :
    Circuit enc (cutRank G.edge ∘ expand a) (550*k) A F X
      (small enc k A X) (localSteps k X.card) := by
  let L := Listings.all (points X)
  have short := short_orders (k := k) (J := points X) (card_image_le.trans few.le)
  unfold localSteps
  apply Circuit.relax _ (Nat.le_add_right ..)
  apply merge_cost (marker_sizes G a (550*k)) (marker_repairs G.sym pos tree live)
    ((cutRank_connectivity G.edge G.sym).contract a) L (g := 35*k) low (by omega)
    (by omega) _ short.1 short.2
  · intro x h
    have leaf (P) (m : P ∈ L.orders) :
        sweep (cutRank G.edge ∘ expand a) (3*k) (markerFamily G.edge a) x P X = {x} := by
      apply point_leaf h
      rw [← List.mem_toFinset,L.full P m]
      exact mem_image_of_mem (fun i => ({i} : Finset D)) h
    obtain ⟨P,u⟩ := L.live
    have eq : subdivision G a X k L.orders x = {x} := by
      ext y
      simp only [subdivision,partition,block,mem_filter,id_eq]
      exact ⟨fun z => leaf P u ▸ z.2 P u, fun m =>
        ⟨(mem_singleton.mp m).symm ▸ h,fun Q hq => by rw [leaf Q hq]; exact m⟩⟩
    apply given
    change subdivision G a X k L.orders x ∈ points X
    rw [eq]
    exact mem_image_of_mem (fun i => ({i} : Finset D)) h
  intro Z m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  simp only [Function.comp_apply]
  have := atoms x
  omega

theorem stage_cost (surj : Function.Surjective a)
    (moves : ∀ x, Movable (cutRank G.edge) (expand a {x}))
    (ok : T.Suitable X) (big : 6*k ≤ X.card) (enc : C ↪ ℕ) (A : Bank G a) :
    Circuit enc (cutRank G.edge ∘ expand a) (550*k) A (children G a k X) X
      (stage enc k A X) (localSteps k X.card) := by
  classical
  have safe := marker_repairs G.sym pos tree live
  have sizes := marker_sizes G a (550*k)
  have rank : (cutRank G.edge ∘ expand a) X ≤ 550*k := by simp only [Function.comp_apply]; omega
  unfold stage localSteps
  by_cases high : 3*k < cutRank G.edge (expand a X)
  · rw [ite_eq_left high]
    have eq : children G a k X = X.image (cell X (markerFamily G.edge a X)) := by
      simp only [children,nextCell,ite_eq_left high]
    rw [eq]
    apply Circuit.relax _ (Nat.le_add_left ..)
    rw [markerSteps,← zero_add (overhead ..)]
    apply all_cost _ rank (safe X (Subset.refl _) high).1 _ (sizes X rank).1 (sizes X rank).2
    intro x h
    rw [mul_zero]
    exact .input (mem_image_of_mem _ h)
  rw [ite_eq_right high]
  have bd := le_of_not_gt high
  by_cases use : useCover G a X
  · obtain ⟨_,cov⟩ := (suitable_step T tree surj moves live pos big ok bd).resolve_right
      (fun z => z.1 use)
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < X.card by omega)
    have can : CanJoin G a X (coverGroup G a X) (3*k) := by
      obtain ⟨v,rfl⟩ := surj x
      exact ⟨⟨v,mem_expand.mpr m⟩,cov.input G.sym bd⟩
    rw [ite_eq_left use,cover,dite_eq_left can]
    apply (Circuit.group _ can rank (by omega) _).relax
    · unfold sweepSteps; omega
    intro i hit
    obtain ⟨y,u,rfl⟩ := mem_image.mp hit
    have eq : X ∩ expand (coverGroup G a X) {coverGroup G a X y} = coverGroup G a X y := by
      ext z
      rw [mem_inter,mem_expand,mem_singleton]
      constructor
      · rintro ⟨zX,e⟩
        rw [← e]
        exact mem_cell.mpr ⟨zX,fun _ _ => Iff.rfl⟩
      intro hz
      exact ⟨(mem_cell.mp hz).1,cell_same hz⟩
    rw [eq]
    simp only [children,nextCell,ite_eq_right high,ite_eq_left use]
    exact mem_image_of_mem _ u
  rw [ite_eq_right use]
  obtain ⟨num,len,orders⟩ := order_budget tree surj moves live pos big ok bd use
  apply Circuit.relax _ (Nat.le_add_right ..)
  apply merge_cost sizes safe ((cutRank_connectivity G.edge G.sym).contract a)
    (ordersOf G a X) (g := 3*k) bd le_rfl (by omega) orders num len
  intro x m
  simp only [children,nextCell,ite_eq_right high,ite_eq_right use]
  exact mem_image_of_mem _ m

end Bank

end Rankwidth
end
