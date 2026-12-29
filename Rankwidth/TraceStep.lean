module

public import Rankwidth.TestsRun

/-! When a trace reaches a nonempty piece, a single atom identifies
its node in the original tree. Any atom in that piece works. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V W D E C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [DecidableEq D] [DecidableEq E] {G : Graph V C} {H : Graph W C}
  {a : V → D} {b : W → E} {e : V ≃ W} {p : D ≃ E}

namespace Bank
variable (enc : C ↪ ℕ) (iso : Iso G H e) (atoms : ∀ i, b (e i) = p (a i))
  {A : Bank G a} {B : Bank H b} {U S : Finset D}

def follow (part : D → Finset D) (K : Finset D → Bank G a) : Bank G a :=
  fun U => if h : U.Nonempty then K (part h.choose) U else K ∅ U

theorem follow_at (part : D → Finset D) (K : Finset D → Bank G a)
    {x : D} (hit : x ∈ U) (same : ∀ y ∈ U, part y = part x) :
    follow part K U = K (part x) U := by
  have ne : U.Nonempty := ⟨x,hit⟩
  rw [follow,dite_eq_left ne,same _ ne.choose_spec]

theorem follow_map {P : D → Finset D} {Q : E → Finset E}
    {K : Finset D → Bank G a} {J : Finset E → Bank H b} {x : D}
    (hit : x ∈ U) (change : ∀ z, Q (p z) = (P z).map p.toEmbedding)
    (same : ∀ y ∈ U, P y = P x) (ok : At e p (K (P x)) (J ((P x).map p.toEmbedding)) U) :
    At e p (follow P K) (follow Q J) U := by
  have other : ∀ y ∈ U.map p.toEmbedding, Q y = Q (p x) := by
    intro y h
    obtain ⟨z,m,rfl⟩ := mem_map.mp h
    exact (change z).trans (by rw [same z m,change])
  unfold At
  rw [follow_at _ _ hit same,follow_at _ _ (mem_map_of_mem p.toEmbedding hit) other,Equiv.coe_toEmbedding,change]
  exact ok

include iso atoms

theorem step_map {F : Finset (Finset D)} {J : Finset (Finset E)}
    (L : Listings D F) (R : Listings E J)
    (fam : J = mapTests p F) (orders : R.orders = L.orders.image (reindex p))
    (K : Finset D → Bank G a) (N : Finset E → Bank H b)
    (sub : U ⊆ S) (ok : ∀ x ∈ U, At e p (K (cell S F x))
      (N ((cell S F x).map p.toEmbedding)) (U ∩ cell S F x)) :
    At e p (allTests enc L (follow (cell S F) K))
      (allTests enc R (follow (cell (S.map p.toEmbedding) J) N)) U := by
  apply allTests_map enc iso atoms L R orders
  intro x hx
  have eq : cell U F x = U ∩ cell S F x := by
    ext y
    simp only [cell,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq]
  apply follow_map (x := x)
  · exact mem_inter.mpr ⟨hx,mem_filter.mpr ⟨sub hx,fun _ _ => Iff.rfl⟩⟩
  · intro z
    rw [fam,cell_map]
  · exact fun _ m => cell_same (mem_inter.mp m).2
  · exact ok x hx

theorem side_step_map (T : Finset D) (K : Finset D → Bank G a)
    (N : Finset E → Bank H b) (sub : U ⊆ S)
    (ok : ∀ x ∈ U, At e p (K (side S T x))
      (N ((side S T x).map p.toEmbedding)) (U ∩ side S T x)) :
    At e p (divide enc T (follow (side S T) K))
      (divide enc (T.map p.toEmbedding)
        (follow (side (S.map p.toEmbedding) (T.map p.toEmbedding)) N)) U := by
  apply divide_side enc iso atoms
  intro x hx
  have eq : side U T x = U ∩ side S T x := by
    ext y
    simp only [side_spec,mem_inter]
    exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq]
  apply follow_map (x := x)
  · exact mem_inter.mpr ⟨hx,(side_spec ..).mpr ⟨sub hx,Iff.rfl⟩⟩
  · exact side_map p S T
  · intro y m
    have eq := ((side_spec ..).mp (mem_inter.mp m).2).2
    ext z
    simp only [side_spec,eq]
  · exact ok x hx

end Bank
end Rankwidth
end
