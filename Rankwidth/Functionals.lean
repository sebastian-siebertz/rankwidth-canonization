module

public import Rankwidth.BinaryMap
public import Rankwidth.NaturalTests

/-! A functional is determined by its values on an ordered basis
of ports. The same list of binary words therefore orders the tests
on both sides of an isomorphism. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D C : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {G : Graph V C} {H : Finset V} {q : ℕ} {p : Fin q → V}

def PortBasis.values (b : PortBasis G H p) (t : Patterns G.edge H) (i : Fin q) :=
  t.val ⟨p i,b.inside i⟩

theorem PortBasis.evaluate (b : PortBasis G H p) (t : Patterns G.edge H) (x : ↥H) :
    (∑ i, b.word x i * b.values t i) = t.val x := by
  obtain ⟨v,hv⟩ := t.property
  have ev (z : ↥H) : t.val z = ∑ y : ↥(Hᶜ), G.edge z y * v y := by
    rw [← hv]
    rfl
  unfold values
  simp only [ev,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← mul_assoc,← sum_mul]
  rw [b.spec x.property y (mem_compl.mp y.property)]

theorem PortBasis.functional_codes (b : PortBasis G H p) (rank : cutRank G.edge H = q) :
    Function.Bijective b.values := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro t u eq
    apply Subtype.ext
    funext x
    rw [← b.evaluate t x,← b.evaluate u x,eq]
  · rw [patterns_card,rank,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

variable {X : Finset D} {a : V → D}

def kernelTest (a : V → D) (X : Finset D) (word : V → Fin q → Bit)
    (u : Fin q → Bit) : Finset D := by
  classical
  exact X.filter fun i => ∀ x : V, a x = i → (∑ j, word x j * u j) = 0

theorem kernel_flat (i : Index G (expand a X) q) (t : Patterns G.edge (expand a X)) :
    kernelTest a X i.basisOf.word (i.basisOf.values t) = flat G.edge a X t := by
  classical
  ext z
  simp only [kernelTest,flat,mem_filter]
  apply and_congr_right
  intro hz
  constructor
  · intro all x hx
    rw [← i.basisOf.evaluate t x]
    exact all x hx
  · intro all x hx
    let y : ↥(expand a X) := ⟨x,mem_expand.mpr (by rwa [hx])⟩
    exact (i.basisOf.evaluate t y).trans (all y hx)

variable [Fintype D]

def flatSide (i : Index G (expand a X) q) (u : Fin q → Bit) :=
  (best_exists ((cutRank_connectivity G.edge G.sym).contract a) X
    (kernelTest a X i.basisOf.word u)).choose

def flatOrder (i : Index G (expand a X) q) :=
  (((univ : Finset (Fin q → Bit)).erase 0).toList.map (flatSide i)).filter
    (fun Y => decide Y.Nonempty)

theorem order_length (i : Index G (expand a X) q) : (flatOrder i).length ≤ 2^q - 1 := by
  unfold flatOrder
  apply List.length_filter_le _ _ |>.trans
  rw [List.length_map,length_toList,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem order_tests (i : Index G (expand a X) q) (rank : cutRank G.edge (expand a X) = q) :
    (flatOrder i).toFinset = flatTests G.edge a X := by
  classical
  have bij := i.basisOf.functional_codes rank
  have zero : i.basisOf.values 0 = 0 := rfl
  have side (t : Patterns G.edge (expand a X)) :
      Best (cutRank G.edge ∘ expand a) X (flat G.edge a X t)
        (flatSide i (i.basisOf.values t)) := by
    rw [← kernel_flat i]
    exact (best_exists ((cutRank_connectivity G.edge G.sym).contract a) _ _).choose_spec.1
  ext Y
  simp only [flatOrder,List.mem_toFinset,List.mem_filter,List.mem_map,mem_toList,
    mem_erase,mem_univ,and_true,decide_eq_true_eq,flatTests,mem_filter,true_and]
  constructor
  · rintro ⟨⟨u,nz,rfl⟩,live⟩
    obtain ⟨t,rfl⟩ := bij.2 u
    exact ⟨live,t,fun h => nz (h.symm ▸ zero),side t⟩
  · rintro ⟨live,t,nz,best⟩
    refine ⟨⟨_,fun h => nz (bij.1 (h.trans zero.symm)),?_⟩,live⟩
    exact (best_exists ((cutRank_connectivity G.edge G.sym).contract a) X _).unique (side t) best

end Rankwidth
end
