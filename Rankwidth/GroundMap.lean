module

public import Rankwidth.Rebase

/-! A bijection preserving the parts induces a bijection on contracted atoms, including any exterior. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace PiecesOf
variable {L : Finset (Finset D)} {R : Finset (Finset E)}

def Correspond (p : D ≃ E) (L : Finset (Finset D)) (R : Finset (Finset E)) :=
  ∀ S, S ∈ L ↔ S.map p.toEmbedding ∈ R

omit [Fintype D] [Fintype E] in
theorem single_correspond (p : D ≃ E) (X : Finset D) :
    Correspond p (singles X) (singles (X.map p.toEmbedding)) := by
  intro S
  constructor
  · intro m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    rw [map_singleton]
    exact mem_image.mpr ⟨p x,by simpa using h,rfl⟩
  · intro m
    obtain ⟨y,h,eq⟩ := mem_image.mp m
    obtain ⟨x,u,rfl⟩ := mem_map.mp h
    rw [← map_singleton] at eq
    exact mem_image.mpr ⟨x,u,map_injective _ eq⟩

omit [Fintype D] [Fintype E] in
theorem Correspond.central (c : Correspond p L R) (X : Finset D) :
    Correspond p (merged X L) (merged (X.map p.toEmbedding) R) := by
  have eq : R.biUnion id = (L.biUnion id).map p.toEmbedding := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    rw [← Equiv.coe_toEmbedding,mem_map' ,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨U,h,m⟩
      rw [← map_back p U] at h m
      exact ⟨_,(c _).mpr h,by simpa using m⟩
    · rintro ⟨U,h,m⟩
      exact ⟨_,(c U).mp h,by simpa using m⟩
  intro S
  rw [merged,merged,mem_union,mem_union,eq,← map_sdiff,c S,single_correspond p _ S]

variable (X) (c : Correspond p L R)

include c in
theorem ground_mem (S : Finset D) :
    S ∈ ground X L ↔ S.map p.toEmbedding ∈ ground (X.map p.toEmbedding) R := by
  have eq : X.map p.toEmbedding = univ ↔ X = univ := by
    have m : (univ : Finset D).map p.toEmbedding = univ := map_univ_of_surjective p.surjective
    rw [← m,(map_injective _).eq_iff]
  unfold ground
  by_cases u : X = univ
  · rw [ite_eq_left u,ite_eq_left (eq.mpr u)]
    exact c S
  rw [ite_eq_right u,ite_eq_right (mt eq.mp u)]
  rw [mem_insert,mem_insert,map_complement,(map_injective _).eq_iff,c S]

def induced (c : Correspond p L R) : ↥(ground X L) ≃ ↥(ground (X.map p.toEmbedding) R) :=
  p.finsetCongr.subtypeEquiv (ground_mem X c)

theorem region_map (c : Correspond p L R) :
    (region X L).map (induced X c).toEmbedding = region (X.map p.toEmbedding) R := by
  ext B
  obtain ⟨A,rfl⟩ := (induced X c).surjective B
  rw [← Equiv.coe_toEmbedding,mem_map',mem_region,mem_region]
  exact c A.val

variable {X}
omit [Fintype V] [DecidableEq V] in
theorem induced_atoms (c : Correspond p L R) (P : PiecesOf X L)
    (Q : PiecesOf (X.map p.toEmbedding) R) (atoms : ∀ i, b (e i) = p (a i)) (i) :
    Q.contract b (e i) = induced X c (P.contract a i) := by
  rw [contract_eq,atoms]
  exact mem_map.mpr ⟨_,(P.contract_eq a i _).mp rfl,rfl⟩

theorem lift_map (c : Correspond p L R) (P : PiecesOf X L)
    (Q : PiecesOf (X.map p.toEmbedding) R) {A : Bank G a} {B : Bank H b}
    (given : ∀ S ∈ L, Bank.At e p A B S) (U) (m : U ∈ region X L) :
    Bank.At e (induced X c) (P.lift A) (Q.lift B) {U} := by
  rw [Bank.At,map_singleton,lift,lift]
  apply Bank.cast_at (p := p)
  · simp [spread]; rfl
  · apply given
    simpa [spread] using (mem_region _).mp m

end PiecesOf

end Rankwidth
end
