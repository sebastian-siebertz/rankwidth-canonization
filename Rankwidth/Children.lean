module

public import Rankwidth.Decorate

/-! Child tables give an instance of the compressed search. A label
in a child consists of its parent word and its masked record. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C S U : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Graph V C} {H : Graph W C} {X : Finset V} {Y : Finset W}

abbrev Item (C S : Type) (z : ℕ) := Σ n : ℕ, Entry (Fin n) C (S × (Fin z → Option Bit))

structure Children (G : Graph V C) (X : Finset V) [DecidableEq D] (c : V → D)
    (q n : D → ℕ) where
  table : ∀ i, Table G (child X c i) (q i) (n i)
  live : ∀ i, Nonempty (Index G (child X c i) (q i))
  present : ∀ i, (child X c i).Nonempty

variable [DecidableEq D] {c : V → D} {q n : D → ℕ} {s : V → S} {z : ℕ}

namespace Children
open Probe Roles
variable (A : Children G X c q n) (s : V → S)
  (encode : ∀ z, Item C S z ↪ U)

def names (i : D) (l : {x : ↥X // c x = i} → Fin z → Option Bit) (x : V) :=
  (s x, if h : x ∈ child X c i then
    l ⟨⟨x,(mem_filter.mp h).1⟩,(mem_filter.mp h).2⟩ else fun _ => none)

def options (r z : ℕ) : Make (fun x : ↥X => c x) (Fin r) (Fin z) U := by
  classical
  exact fun i _ l => ((A.table i).decorated (names s i l)).image fun a => encode z ⟨n i,a⟩

def reports (G : Graph V C) (c : V → D) (v : Fin z → ↥X) (x : V) (j : Fin z) :=
  if c x = c (v j) then none else some (G.edge x (v j))

omit [Fintype V] in
theorem name_eq (i : D) (v : Fin z → ↥X) (x : V) (hx : x ∈ child X c i) :
    names (c := c) s i (fun u => mask (rectangle G.edge X X) (fun y : ↥X => c y) v u.val) x =
      (s x,reports G c v x) := by
  rw [names,dite_eq_left hx]
  rfl

theorem available (parent : PortNames G X s) :
    Offer.Available (rectangle G.edge X X) (A.options s encode) := by
  classical
  intro r z f v i
  apply Finset.Nonempty.image
  apply Table.decorated_live _ _ (A.live i) (A.present i)
  intro x mx y my outside
  rw [name_eq s i v x mx,name_eq s i v y my]
  obtain ⟨lx,hx⟩ := mem_filter.mp mx
  obtain ⟨ly,hy⟩ := mem_filter.mp my
  apply Prod.ext
  · exact (parent _ lx _ ly).mpr (fun u n => outside u (fun h => n (mem_filter.mp h).1))
  · change reports G c v x = reports G c v y
    funext j
    unfold reports
    rw [hx,hy]
    by_cases h : i = c (v j)
    · simp [h]
    · rw [outside _ (fun m => h (mem_filter.mp m).2.symm)]

theorem options_sound {i : D} {r : ℕ} {k : Option (Fin r)} (v : Fin z → ↥X)
    {w : U} (m : w ∈ A.options s encode r z i k
      (fun u => mask (rectangle G.edge X X) (fun y : ↥X => c y) v u.val)) :
    ∃ a : Entry (Fin (n i)) C (S × (Fin z → Option Bit)),
      encode z ⟨n i,a⟩ = w ∧ Displays G (child X c i) (fun x => (s x,reports G c v x)) a := by
  classical
  obtain ⟨a,u,rfl⟩ := mem_image.mp m
  have display := (A.table i).decoration_sound _ (((A.table i).mem_decorated _).mp u)
  obtain ⟨e,inj,onto,col,edge,lab⟩ := display
  refine ⟨a,rfl,e,inj,onto,col,edge,?_⟩
  intro j
  exact (lab j).trans (name_eq s i v _ ((onto _).mpr ⟨j,rfl⟩))

end Children
end Rankwidth
end
