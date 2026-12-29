module

public import Rankwidth.InvariantWeights
public import Rankwidth.Separation

/-! Section 7.3. We compare integers after multiplying by the common
denominator. B is 4^p, E is the reciprocal of epsilon. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ}
  {X Y U : Finset V} {j k p : ℕ}

theorem Terminal.outside (T : Terminal f k p) (few : Xᶜ.card ≤ 1) (no : ¬ T.Suitable X) :
    ∃ j, p = j+1 ∧ ∃ t : Tangle f j, T.small = t.small ∧
      ∀ S R, t.small S → t.small R → ¬ X ⊆ S ∪ R := by
  have fail : ¬ (∀ A B, T.small A → T.small B → ¬ Xᶜ ⊆ A ∪ B) := fun c => no (.inr c)
  push Not at fail
  obtain ⟨A,B,a,b,c⟩ := fail
  have := T.low A a
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨t,eq⟩ := T.realized j e
  have one : ∃ Z, t.small Z ∧ Xᶜ ⊆ Z := by
    rw [eq] at a b
    by_cases q : Xᶜ ⊆ A
    · exact ⟨A,a,q⟩
    obtain ⟨x,hx,out⟩ := not_subset.mp q
    refine ⟨B,b,?_⟩
    intro y hy
    rw [card_le_one.mp few y hy x hx]
    exact (mem_union.mp (c hx)).resolve_left out
  obtain ⟨Z,z,m⟩ := one
  refine ⟨j,e,t,eq,?_⟩
  intro S R s r cover
  apply t.three S R Z s r z
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases hx : x ∈ X
  · exact Or.inl (mem_union.mp (cover hx))
  · exact Or.inr (m (mem_compl.mpr hx))

namespace Weight
variable {w : V → ℕ} {m B E : ℕ} {t : Tangle f j}

theorem optimal_exists (empty : t.small ∅) (X U : Finset V) (w : V → ℕ) (m : ℕ) :
    ∃ R, Optimal t X w m U R := by
  classical
  let F := univ.filter t.small
  have any : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  let c := loss X w m f U
  obtain ⟨y,a,low⟩ := F.exists_min_image c any
  obtain ⟨z,r,hi⟩ := (F.filter fun x => c x = c y).exists_max_image card
    ⟨y,mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨b,e⟩ := mem_filter.mp r
  refine ⟨z,(mem_filter.mp b).2,?_⟩
  intro u h
  have v : u ∈ F := mem_filter.mpr ⟨mem_univ _,h⟩
  exact ⟨e.trans_le (low u v),fun le => hi u
    (mem_filter.mpr ⟨v,le_antisymm (le.trans_eq e) (low u v)⟩)⟩

def rescale (B E k : ℕ) (w : V → ℕ) (x : V) := 8*B*E*k*w x

omit [Fintype V] in
theorem rescale_missing (X U : Finset V) :
    missing X (rescale B E k w) U = 8*B*E*k*missing X w U := by
  simp only [missing,rescale,mul_sum]

omit [Fintype V] in
theorem residual_mass (X U S : Finset V) (w : V → ℕ) :
    missing X w (U ∪ S) + total ((X \ U) ∩ S) w = missing X w U := by
  have e : X \ (U ∪ S) = (X \ U) \ ((X \ U) ∩ S) := by
    ext; simp only [mem_sdiff,mem_union,mem_inter]; tauto
  unfold missing total
  rw [e]
  exact sum_sdiff inter_subset_left

def Light (t : Tangle f j) (X : Finset V) (w : V → ℕ) (E : ℕ) :=
  ∀ R, t.small R → E*total (X ∩ R) w < total X w

/-- At the third side we either finish or obtain the strict hypothesis
needed for the distance argument. Both alternatives hold for every tie. -/
theorem enter (T : Terminal f k (j+1)) (same : T.small = t.small)
    (bound : j ≤ k) (pos : 1 ≤ k) (b : 0 < B) (live : 0 < total X w)
    (guarantee : ∀ S R, t.small S → t.small R → total X w ≤ 2*B*missing X w (S ∪ R))
    {z : Pair V} (o : z ∈ winners t X (rescale B E k w) (total X w))
    {R : Finset V} (third : Optimal t X (rescale B E k w) (total X w) (covered z) R) :
    let U := covered z
    let Y := X \ U
    0 < total Y w ∧
    (if loss X (rescale B E k w) (total X w) f U R + 2*k*total X w <
        missing X (rescale B E k w) U
     then T.Suitable (Y \ R)
     else Light t Y w E) := by
  classical
  intro U Y
  obtain ⟨_,⟨a,c⟩,opt⟩ := mem_filter.mp o
  have g : total X w ≤ 2*B*total Y w := guarantee _ _ a c
  have py : 0 < total Y w := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at g
    omega
  refine ⟨py,?_⟩
  split
  · next more =>
    right
    intro S Q s q cover
    rw [same] at s q
    have comp := (opt (S,Q) ⟨s,q⟩).1
    have sub : X \ (S ∪ Q) ⊆ X \ (U ∪ R) := by
      intro i hi
      have l : i ∈ Y \ R := by
        by_contra h
        exact (mem_sdiff.mp hi).2 (cover (mem_compl.mpr h))
      unfold Y at l
      simp only [mem_sdiff,mem_union] at l ⊢
      tauto
    have le : missing X (rescale B E k w) (S ∪ Q) ≤ missing X (rescale B E k w) (U ∪ R) :=
      sum_le_sum_of_subset sub
    have cost : f S + f Q ≤ 2*k := by have := t.low _ s; have := t.low _ q; omega
    unfold charge at comp
    change missing X _ U + _ ≤ missing X _ (S ∪ Q) + total X w * (f S + f Q) at comp
    unfold loss at more
    nlinarith only [more,le,comp,Nat.mul_le_mul_left (total X w) cost,
      Nat.zero_le (total X w*f R),Nat.zero_le (total X w*(f z.1+f z.2))]
  · next stop =>
    intro S s
    have le := (third.2 S s).1
    have low := (t.low _ s).trans bound
    have cap : missing X (rescale B E k w) U ≤
        missing X (rescale B E k w) (U ∪ S) + 3*k*total X w := by
      have le' : loss X (rescale B E k w) (total X w) f U R ≤
          loss X (rescale B E k w) (total X w) f U S := le
      unfold loss at le' stop
      linarith [Nat.mul_le_mul_left (total X w) low]
    have eq := residual_mass X U S (rescale B E k w)
    have excess : total (Y ∩ S) (rescale B E k w) ≤ 3*k*total X w := by
      unfold Y; omega
    simp only [total,rescale,← mul_sum] at excess
    change 8*B*E*k*total (Y ∩ S) w ≤ 3*k*total X w at excess
    have good : 0 < B*k*total Y w := Nat.mul_pos (Nat.mul_pos b pos) py
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8*B*k))
    nlinarith only [excess,good,Nat.mul_le_mul_left (3*k) g]

theorem order_after (h : Connectivity f) (order : f X ≤ k)
    {z : Pair V} (a : allowed t z) (bound : j ≤ k) :
    f (X \ covered z) ≤ 3*k := by
  have := h.submod z.1 z.2
  have := h.posi X (z.1 ∪ z.2)
  have := t.low _ a.1
  have := t.low _ a.2
  unfold covered; omega

end Weight
end Rankwidth
end
