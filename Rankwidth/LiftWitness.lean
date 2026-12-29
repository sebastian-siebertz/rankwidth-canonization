module

public import Rankwidth.RecoverTangle

/-! Replace a witness marker by each possible certificate in the contracted side. The resulting list recognizes the lifted tangle without enumerating cuts. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {f : Finset V → ℕ}
  {D A B X Y : Finset V} {j : ℕ}

namespace Titanic
open Tangle

def Certs (f : Finset V → ℕ) (B : Finset V) (C : Finset (Finset V)) :=
  (∀ U ∈ C, U ⊆ B ∧ U.card ≤ f B ∧ ∀ S ⊆ B, U ⊆ S → f B ≤ f S) ∧
  ∀ S, ∃ U ∈ C, U ⊆ S ∨ U ⊆ Sᶜ

def replace (U : Finset (Ground B)) (Z : Finset V) :=
  expand (collapse B) (U.erase none) ∪ if none ∈ U then Z else ∅

theorem replace_sub {U : Finset (Ground B)} {Z : Finset V} :
    replace U Z ⊆ X ↔ (∀ x : ↥(Bᶜ), some x ∈ U → x.val ∈ X) ∧ (none ∈ U → Z ⊆ X) := by
  rw [replace,union_subset_iff]
  apply and_congr
  · constructor
    · intro sub x m
      exact sub (by simp [mem_expand,collapse,mem_compl.mp x.property,m])
    · intro yes x m
      by_cases sub : x ∈ B
      · simp [mem_expand,collapse,sub] at m
      exact yes ⟨x,mem_compl.mpr sub⟩ (by simpa [mem_expand,collapse,sub] using m)
  · split <;> simp_all

def replacements (W : Finset (Finset (Ground B))) (C : Finset (Finset V)) :=
  (W ×ˢ C).image fun z => replace z.1 z.2

theorem replacements_bound {W : Finset (Finset (Ground B))} {C : Finset (Finset V)}
    (few : W.card ≤ 4^(j+1)) (bd : C.card ≤ 4^(f B)) :
    (replacements W C).card ≤ 4^(j+1+f B) := by
  apply card_image_le.trans
  rw [card_product,pow_add]
  exact Nat.mul_le_mul few bd

theorem lift_witnesses (h : Connectivity f) (g : Titanic f B) (a : Titanic f Bᶜ)
    {t : Tangle (contracted f B) j} {W : Finset (Finset (Ground B))}
    {C : Finset (Finset V)} (ok : Witnesses t W) (cert : Certs f B C) :
    Witnesses (lift h g a t) (replacements W C) := by
  intro S low
  change ¬orientation t S ↔ _
  constructor
  · intro big
    obtain ⟨Z,z,side⟩ := cert.2 S
    obtain ⟨sub,_,strong⟩ := cert.1 Z z
    have place : ∃ U, Place f B S U ∧ (none ∈ U → Z ⊆ S) := by
      rcases side with l|r
      · exact ⟨_,positive (strong _ inter_subset_right (subset_inter l sub)),fun _ => l⟩
      exact ⟨_,negative (strong _ inter_subset_right (subset_inter r sub)),
        fun m => False.elim (none_drop _ _ m)⟩
    obtain ⟨U,p,q⟩ := place
    obtain ⟨Y,y,i⟩ := (ok _ ((p.order h).trans low)).mp (mt (reads h a t low p).mpr big)
    refine ⟨replace Y Z,mem_image.mpr ⟨(Y,Z),mem_product.mpr ⟨y,z⟩,rfl⟩,
      replace_sub.mpr ⟨fun x m => (p.1 x).mp (i m),fun m => q (i m)⟩⟩
  · rintro ⟨R,r,inc⟩ sm
    obtain ⟨⟨Y,Z⟩,m,rfl⟩ := mem_image.mp r
    obtain ⟨y,z⟩ := mem_product.mp m
    obtain ⟨outside,ifMarker⟩ := replace_sub.mp inc
    have place : ∃ U, Place f B S U ∧ (none ∈ Y → none ∈ U) := by
      by_cases hit : none ∈ Y
      · obtain ⟨sub,_,strong⟩ := cert.1 Z z
        exact ⟨_,positive (strong _ inter_subset_right (subset_inter (ifMarker hit) sub)),
          fun _ => mem_insert_self ..⟩
      obtain ⟨U,p⟩ := g.place_exists S
      exact ⟨U,p,fun n => False.elim (hit n)⟩
    obtain ⟨U,p,q⟩ := place
    apply (ok _ ((p.order h).trans low)).mpr _ ((reads h a t low p).mp sm)
    refine ⟨Y,y,?_⟩
    rintro (_|x) m
    · exact q m
    exact (p.1 x).mpr (outside x m)

end Titanic

end Rankwidth
end
