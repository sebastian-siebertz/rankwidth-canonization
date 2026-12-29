module

public import Rankwidth.Entrance
public import Rankwidth.Balls
public import Mathlib.Order.Interval.Finset.Nat

/-! Section 8.1. In every balanced cut the side away from the center
has at least a sixth of the mass. This direct estimate avoids drawing
a second random atom. All radii are integer thresholds. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {f : Finset V → ℕ}
  {X Y S : Finset V} {w : V → ℕ} {L : List (Finset V)} {i j k E : ℕ}

def Fair (X : Finset V) (w : V → ℕ) (S : Finset V) :=
  total X w ≤ 6*total (X ∩ S) w ∧ total X w ≤ 6*total (X \ S) w

theorem mean_distance (fair : ∀ S ∈ L, Fair X w S) (x : V) :
    L.length * total X w ≤ 6 * ∑ y ∈ X, w y * distance L x y := by
  induction L with
  | nil => simp [distance,counts]
  | cons S L ih =>
    have avg := ih (fun U u => fair U (List.mem_cons_of_mem _ u))
    have step := fair S (by simp)
    have bd : total X w ≤ 6*total (X ∩ away x S) w := by
      unfold away
      split
      · rw [← sdiff_eq_inter_compl]; exact step.2
      · exact step.1
    have d (y) : distance (S :: L) x y =
        distance L x y + if y ∈ away x S then 1 else 0 := rfl
    simp only [d,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_filter]
    have eq : X.filter (fun y => y ∈ away x S) = X ∩ away x S := by ext; simp
    rw [eq,List.length_cons,Nat.add_mul]
    unfold total at *
    omega

theorem outside_ball (fair : ∀ S ∈ L, Fair X w S) (ne : 0 < L.length)
    (mass : 0 < total X w) (x : V) (radius : 16*i ≤ L.length) :
    total X w < 16 * total (X \ ball L x i) w := by
  let B := ball L x i
  let u := fun y => w y * distance L x y
  have inside : ∑ y ∈ X ∩ B, u y ≤ total X w * i := by
    apply le_trans _ (Nat.mul_le_mul_right i
      (show total (X ∩ B) w ≤ total X w from sum_le_sum_of_subset inter_subset_left))
    unfold total
    rw [sum_mul]
    exact sum_le_sum (fun y h => Nat.mul_le_mul_left _
      (mem_filter.mp (mem_inter.mp h).2).2)
  have out : ∑ y ∈ X \ B, u y ≤ total (X \ B) w * L.length := by
    unfold total
    rw [sum_mul]
    exact sum_le_sum (fun y _ => Nat.mul_le_mul_left _
      (by rw [distance_counts]; apply List.length_filter_le))
  have eq := sum_inter_add_sum_sdiff X B u
  have low : L.length * total X w ≤ 6 * ∑ y ∈ X, u y := mean_distance fair x
  by_contra! h
  change 16 * total (X \ B) w ≤ total X w at h
  nlinarith only [eq,inside,out,low,Nat.mul_le_mul_left (total X w) radius,
    Nat.mul_le_mul_right L.length h,Nat.mul_pos ne mass]

theorem interval_ball (h : Connectivity f) (ne : 0 < L.length)
    (low : ∀ S ∈ L, f S ≤ k) (x : V) :
    ∃ i, L.length/32 ≤ i ∧ 16*i ≤ L.length ∧ f (ball L x i) ≤ 32*k := by
  let I := Ico (L.length/32) (L.length/16+1)
  have inR : I ⊆ range L.length := by
    intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  have size : L.length ≤ 32*I.card := by unfold I; rw [Nat.card_Ico]; omega
  have pos : 0 < I.card := by omega
  obtain ⟨i,m,e⟩ := cheap_ball h L x I inR (card_pos.mp pos)
  have u := List.sum_le_length_nsmul (L.map f) k (by
    intro r hr
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hr
    exact low _ hS)
  rw [List.length_map,smul_eq_mul] at u
  have := mem_Ico.mp m
  refine ⟨i,this.1,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [e,u,Nat.mul_le_mul_right k size]

theorem suitable_mass {t : Tangle f j} (T : Terminal f k (j+1))
    (same : T.small = t.small) (light : Light t X w E)
    (mass : 2*total X w ≤ E*total (X \ Y) w) : T.Suitable Y := by
  right
  intro A B a b cover
  rw [same] at a b
  have s : X \ Y ⊆ (X ∩ A) ∪ (X ∩ B) := by
    intro x h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    have p := cover (mem_compl.mpr n)
    rw [← inter_union_distrib_left]
    exact mem_inter.mpr ⟨m,p⟩
  have bd : total (X \ Y) w ≤ total (X ∩ A) w + total (X ∩ B) w := by
    apply (sum_le_sum_of_subset s).trans
    unfold total
    exact (Nat.le_add_right _ _).trans (sum_union_inter (f := w)).le
  have e := Nat.mul_le_mul_left E bd
  rw [Nat.mul_add] at e
  have := light A a
  have := light B b
  omega

theorem large_ball {t : Tangle f j} (T : Terminal f k (j+1))
    (same : T.small = t.small) (h : Connectivity f) (light : Light t X w E)
    (large : 32 ≤ E) (mass : 0 < total X w) (order : f X ≤ 3*k)
    (ne : 0 < L.length) (low : ∀ S ∈ L, f S ≤ k) (fair : ∀ S ∈ L, Fair X w S)
    (x : V) (heavy : 2*total X w < E*total (X ∩ ball L x (L.length/32)) w) :
    ∃ i, L.length/32 ≤ i ∧ 16*i ≤ L.length ∧
      let S := ball L x i
      T.Suitable (X ∩ S) ∧ T.Suitable (X \ S) ∧ f (X ∩ S) ≤ 35*k ∧
        f (X \ S) ≤ 35*k ∧ (X ∩ S).Nonempty ∧ (X \ S).Nonempty := by
  obtain ⟨i,l,r,small⟩ := interval_ball h ne low x
  let S := ball L x i
  have sub : X ∩ ball L x (L.length/32) ⊆ X ∩ S := inter_subset_inter (Subset.refl _)
    (fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans l⟩)
  have left : 2*total X w < E*total (X ∩ S) w :=
    heavy.trans_le (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))
  have o : total X w < 16*total (X \ S) w := outside_ball fair ne mass x r
  have right : 2*total X w < E*total (X \ S) w :=
    lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ large)
  have live (Z) (big : 2*total X w < E*total Z w) : Z.Nonempty := by
    by_contra! no
    simp [no,total] at big
  have l' : X \ (X \ S) = X ∩ S := by ext; simp
  have r' : X \ (X ∩ S) = X \ S := by ext; simp
  refine ⟨i,l,r,suitable_mass T same light (by rw [r']; exact right.le),
    suitable_mass T same light (by rw [l']; exact left.le),?_,?_,live _ left,live _ right⟩
  · change f (X ∩ S) ≤ 35*k
    have := h.submod X S
    change f S ≤ _ at small
    omega
  · change f (X \ S) ≤ 35*k
    have := h.posi X S
    change f S ≤ _ at small
    omega

end Rankwidth.Weight
end
