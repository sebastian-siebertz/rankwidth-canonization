module

public import Rankwidth.Children

/-! Child sizes may differ within a partition. Matching tables along an
isomorphism carries both dimensions along with the table. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W} {n q : ℕ}

inductive Aligned (e : V ≃ W) {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W} :
    {q n k m : ℕ} → Table G X q n → Table H Y k m → Prop where
  | of_match {q n : ℕ} {A : Table G X q n} {B : Table H Y q n} :
    Matches e A B → Aligned e A B

theorem Aligned.decorate {e : V ≃ W} {k m z : ℕ} {A : Table G X q n} {B : Table H Y k m}
    (iso : Iso G H e) (sets : ∀ x, x ∈ X ↔ e x ∈ Y) (align : Aligned e A B)
    (encode : Item C S z ↪ U) (s : V → S × (Fin z → Option Bit)) (t : W → S × (Fin z → Option Bit))
    (words : ∀ x ∈ X, s x = t (e x)) :
    letI := Classical.typeDecidableEq U
    (A.decorated s).image (fun u => encode ⟨n,u⟩) = (B.decorated t).image (fun u => encode ⟨m,u⟩) := by
  cases align with
  | of_match ok =>
    rw [A.decorated_eq s _ t iso sets ok words]

variable [DecidableEq D] {c : V → D} {q n : D → ℕ} {s : V → S} {z : ℕ}

namespace Children
open Probe Roles
variable (A : Children G X c q n) (s : V → S)
  (encode : ∀ z, Item C S z ↪ U)

variable [DecidableEq E] {d : W → E} {k m : E → ℕ}
  (B : Children H Y d k m) (t : W → S) {e : V ≃ W} {a : D ≃ E}

structure Agree (e : V ≃ W) (a : D ≃ E) (A : Children G X c q n) (B : Children H Y d k m) : Prop where
  iso : Iso G H e
  sets : ∀ x, x ∈ X ↔ e x ∈ Y
  group : ∀ x ∈ X, d (e x) = a (c x)
  tables : ∀ i j, a i = j → Aligned e (A.table i) (B.table j)

def inside (g : Agree e a A B) : ↥X ≃ ↥Y := e.subtypeEquiv g.sets

theorem options_map (g : Agree e a A B) (words : ∀ x ∈ X, s x = t (e x)) :
    Offer.Correspond (inside A B g) a (rectangle G.edge X X) (rectangle H.edge Y Y)
      (A.options s encode) (B.options t encode) := by
  classical
  refine ⟨fun x => g.group _ x.property,fun x y => (g.iso.edge x y).symm,?_⟩
  intro r z i j l u v eq matchAt
  have sets (x) : x ∈ child X c i ↔ e x ∈ child Y d j := by
    rw [child,child,mem_filter,mem_filter,← g.sets]
    by_cases h : x ∈ X
    · simp [g.group x h,eq.symm,h]
    · simp [h]
  apply Aligned.decorate g.iso sets (g.tables i j eq) (encode z) (names s i u) (names t j v)
  intro x hx
  rw [names,names,dite_eq_left hx,dite_eq_left ((sets x).mp hx),words _ (mem_filter.mp hx).1]
  exact congrArg (Prod.mk _) (matchAt _ _ rfl)

end Children
end Rankwidth
end
