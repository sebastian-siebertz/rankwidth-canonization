module

public import Rankwidth.BestOffer

/-! Count even invalid descriptions. We allow all bits in the common
table, all role orders and all pairs of maps for the initial lists. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe.Offer
open Finset
variable {b : ℕ}

abbrev Raw (d r : ℕ) :=
  (Fin (6*d) → Fin r) × (Fin d → Fin (6*d)) × (Fin d → Fin (6*d)) ×
    (Fin (6*d) → Fin (6*d) → Bit)

abbrev Space (b : ℕ) := Σ d : Fin (b+1), Σ r : Fin (2*b+1), Raw d.val r.val

def key (o : Offer b) : Space b :=
  ⟨⟨o.d,Nat.lt_succ_of_le o.width⟩,⟨o.r,Nat.lt_succ_of_le o.roles⟩,o.layout.role,
    o.layout.row,o.layout.col,fun i j => o.table i j⟩

theorem key_injective : Function.Injective (key (b := b)) := by
  rintro ⟨d,r,w,s,⟨f,x,y⟩,A,h⟩ ⟨e,t,u,v,⟨g,i,j⟩,B,k⟩ eq
  have de : d = e := congrArg (fun z : Space b => z.1.val) eq
  have rt : r = t := congrArg (fun z : Space b => z.2.1.val) eq
  subst e t
  simp only [key,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at eq
  obtain ⟨rfl,rfl,rfl,a⟩ := eq
  have m : A = B := Matrix.ext fun i j => congrFun (congrFun a i) j
  subst B
  rfl

instance : Fintype (Offer b) := Fintype.ofInjective key key_injective

theorem raw_bound {d r : ℕ} (a : d ≤ b) (c : r ≤ 2*b) :
    Fintype.card (Raw d r) ≤ 2^(60*b^2) := by
  have l : r ≤ 2^(2*b) := c.trans (Nat.lt_two_pow_self (n := 2*b)).le
  have m : 6*d ≤ 2^(6*b) := (Nat.mul_le_mul_left 6 a).trans (Nat.lt_two_pow_self (n := 6*b)).le
  have u := (Nat.pow_le_pow_left l (6*d)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 6 a))
  have v := (Nat.pow_le_pow_left m d).trans (Nat.pow_le_pow_right (by positivity) a)
  have w : (2^(6*d))^(6*d) ≤ (2^(6*b))^(6*b) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 6 a)) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 6 a))
  simp only [Raw,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
  apply (Nat.mul_le_mul u (Nat.mul_le_mul v (Nat.mul_le_mul v w))).trans
  simp only [← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun i : ℕ => 2^i) (by ring))

theorem space_bound (b : ℕ) : Fintype.card (Space b) ≤ 2^(63*b^2) := by
  simp only [Space,Fintype.card_sigma]
  apply (sum_le_card_nsmul _ _ ((2*b+1)*2^(60*b^2)) ?_).trans
  · simp only [card_univ,Fintype.card_fin,smul_eq_mul]
    have l := Nat.lt_two_pow_self (n := b)
    have r := Nat.lt_two_pow_self (n := 2*b)
    apply (Nat.mul_le_mul l (Nat.mul_le_mul_right _ r)).trans
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.le_mul_self b]
  · intro d _
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_card_nsmul (univ : Finset (Fin (2*b+1)))
        (fun r => Fintype.card (Raw d.val r.val)) (2^(60*b^2))
        (fun r _ => raw_bound (Nat.le_of_lt_succ d.isLt) (Nat.le_of_lt_succ r.isLt))

abbrev Types (b : ℕ) := Fin ((2*b+1)*2^b)

theorem description_bound (b : ℕ) :
    Fintype.card (Σ o : Offer b, Fin (6*o.d) → Types b) ≤ 2^(81*b^2) := by
  rw [Fintype.card_sigma]
  apply (sum_le_card_nsmul _ _ (2^(18*b^2)) ?_).trans
  · rw [card_univ,smul_eq_mul]
    have cap := (Fintype.card_le_of_injective key key_injective).trans (space_bound b)
    apply (Nat.mul_le_mul_right _ cap).trans
    rw [← pow_add]
    exact le_of_eq (congrArg (fun i : ℕ => 2^i) (by ring))
  · intro o _
    simp only [Fintype.card_fun,Types,Fintype.card_fin]
    have r : 2*b+1 ≤ 2^(2*b) := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^b) r) _).trans
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left b o.width]

end Rankwidth.Probe.Offer
end
