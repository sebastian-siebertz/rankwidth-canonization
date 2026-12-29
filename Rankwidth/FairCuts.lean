module

public import Rankwidth.Passive

/-! A weighted version of the balanced edge argument. A cut is
rounded on all atoms. Only the active atoms split by the original
cut can affect the mass of either side. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Weight
open Finset Rankwidth.Metric
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {f : Finset V → ℕ} {a : V → D} {X : Finset D} {w : D → ℕ} {k : ℕ}

theorem weighted_edge (tree : Tree f k univ) (g : D → V) (inj : Function.Injective g)
    (mass : 0 < total X w) (tiny : ∀ x ∈ X, 6*w x ≤ total X w) :
    ∃ W, f W ≤ k ∧ total X w ≤ 3*total (X ∩ expand g W) w ∧
      3*total (X ∩ expand g W) w ≤ 2*total X w := by
  let m := fun A => total (X ∩ expand g A) w
  have heavy (A) (t : Tree f k A) (big : 2*total X w < 3*m A) :
      ∃ W, f W ≤ k ∧ total X w ≤ 3*m W ∧ 3*m W ≤ 2*total X w := by
    induction t with
    | @leaf U one _ =>
      have inc : (X ∩ expand g U).image g ⊆ U := by
        intro i hi
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_expand.mp (mem_inter.mp hx).2
      have card := (card_le_card inc).trans one
      rw [card_image_of_injective _ inj] at card
      have bd := sum_le_sum (s := X ∩ expand g U) (fun x hx => tiny x (mem_inter.mp hx).1)
      rw [← mul_sum,sum_const,nsmul_eq_mul] at bd
      have cap := (Nat.mul_le_mul_right (total X w) card)
      rw [one_mul] at cap
      change 6*m U ≤ _ at bd
      have := bd.trans cap
      omega
    | @fork L R tl tr _ _ il ir =>
      by_cases l : 2*total X w < 3*m L
      · exact il l
      by_cases r : 2*total X w < 3*m R
      · exact ir r
      have step : m (L ∪ R) ≤ m L + m R := by
        unfold m total
        rw [show expand g (L ∪ R) = expand g L ∪ expand g R by ext; simp [mem_expand],
          inter_union_distrib_left]
        exact (Nat.le_add_right _ _).trans (sum_union_inter (f := w)).le
      by_cases yes : total X w ≤ 3*m L
      · exact ⟨L,tl.order,yes,by omega⟩
      · exact ⟨R,tr.order,by omega,by omega⟩
  apply heavy univ tree
  have eq : expand g univ = univ := by ext; simp [mem_expand]
  rw [show m univ = total X w by simp [m,eq]]
  omega

theorem rounded (moves : ∀ t, Movable f (expand a {t})) (W : Finset V)
    (g : D → V) (right : Function.RightInverse g a) :
    ∃ Y, f (expand a Y) ≤ f W ∧ ∀ x ∉ splitBy a W, (x ∈ Y ↔ g x ∈ W) := by
  obtain ⟨U,le,whole,fix⟩ := move_family (E := univ) (fun t _ => moves t) W
  let Y := expand g U
  have eq : expand a Y = U := by
    ext i
    rw [mem_expand,show Y = expand g U from rfl,mem_expand]
    exact whole _ (mem_univ _) _ (mem_expand.mpr (mem_singleton.mpr (right _)))
      i (mem_expand.mpr (mem_singleton_self _))
  refine ⟨Y,by rwa [eq],?_⟩
  intro x hx
  apply mem_expand.trans
  apply fix _ (.inr ?_)
  rw [right x]
  intro i hi j hj
  have step (u v) (mu : u ∈ expand a {x}) (mv : v ∈ expand a {x}) (inW : u ∈ W) : v ∈ W := by
    by_contra n
    exact hx (mem_inter.mpr ⟨mem_image.mpr ⟨u,inW,mem_singleton.mp (mem_expand.mp mu)⟩,
      mem_image.mpr ⟨v,mem_compl.mpr n,mem_singleton.mp (mem_expand.mp mv)⟩⟩)
  exact ⟨step i j hi hj,step j i hj hi⟩

omit [Fintype V] [Fintype D] [DecidableEq V] in
theorem transfer {Z A B : Finset D} (few : Z.card ≤ k) (inside : Z ⊆ X)
    (tiny : ∀ x ∈ X, 6*k*w x ≤ total X w) (pos : 0 < k)
    (sub : A ⊆ B ∪ Z) (le : total X w ≤ 3*total A w) :
    total X w ≤ 6*total B w := by
  have bd := sum_le_sum (s := Z) (fun x hx => tiny x (inside hx))
  rw [← mul_sum,sum_const,nsmul_eq_mul] at bd
  have cap := bd.trans (Nat.mul_le_mul_right _ few)
  rw [mul_comm 6 k,mul_assoc] at cap
  have loss : 6*total Z w ≤ total X w := Nat.le_of_mul_le_mul_left cap pos
  have step : total A w ≤ total B w + total Z w :=
    (sum_le_sum_of_subset sub).trans ((Nat.le_add_right _ _).trans (sum_union_inter (f := w)).le)
  omega

theorem fair_exists (tree : Tree f k univ) (h : Connectivity f) (surj : Function.Surjective a)
    (moves : ∀ t, Movable f (expand a {t})) (live : ∀ x ∈ X, Active f (expand a {x}))
    (pos : 0 < k) (mass : 0 < total X w) (tiny : ∀ x ∈ X, 6*k*w x ≤ total X w) :
    ∃ Y, f (expand a Y) ≤ k ∧ Fair X w Y := by
  let g := Function.surjInv surj
  have right : Function.RightInverse g a := Function.rightInverse_surjInv surj
  obtain ⟨W,low,l,r⟩ := weighted_edge tree g right.injective mass
    (fun x hx => (Nat.mul_le_mul_right _ (show 6 ≤ 6*k by omega)).trans (tiny x hx))
  obtain ⟨Y,le,fix⟩ := rounded moves W g right
  let Z := X ∩ splitBy a W
  have few : Z.card ≤ k := (split_active h Z
    (fun x hx => live x (mem_inter.mp hx).1) inter_subset_right).trans low
  have eq : total (X ∩ expand g W) w + total (X \ expand g W) w = total X w :=
    sum_inter_add_sum_sdiff _ _ _
  refine ⟨Y,le.trans low,transfer few inter_subset_left tiny pos ?_ l,
    transfer (A := X \ expand g W) few inter_subset_left tiny pos ?_ (by omega)⟩
  · intro x hx
    obtain ⟨m,n⟩ := mem_inter.mp hx
    by_cases q : x ∈ splitBy a W
    · exact mem_union_right _ (mem_inter.mpr ⟨m,q⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨m,(fix x q).mpr (mem_expand.mp n)⟩)
  · intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    by_cases q : x ∈ splitBy a W
    · exact mem_union_right _ (mem_inter.mpr ⟨m,q⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨m,fun y => n (mem_expand.mpr ((fix x q).mp y))⟩)

theorem uniform_cut (tree : Tree f k univ) (h : Connectivity f) (surj : Function.Surjective a)
    (moves : ∀ t, Movable f (expand a {t})) (live : ∀ x ∈ X, Active f (expand a {x}))
    (pos : 0 < k) (size : 6*k ≤ X.card) :
    ∃ Y, f (expand a Y) ≤ k ∧ Balanced X Y 6 := by
  obtain ⟨Y,low,one,two⟩ := fair_exists (X := X) (w := fun _ => 1)
    tree h surj moves live pos (by simpa [total,← card_pos] using (show 0 < X.card by omega)) (fun _ _ => by simpa [total] using size)
  exact ⟨Y,low,by simpa [Balanced,total,sdiff_eq_inter_compl] using And.intro one two⟩

end Rankwidth.Weight
end
