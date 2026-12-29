module

public import Rankwidth.SweepCost

/-! Count every ordinary test in every sweep. Once the first sweep finishes, all later traces are settled. The input tables at the bottom are precisely those of the common refinement. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset Weight Rankwidth.Metric
variable {V D E C : Type} [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {a : V → D} {b : V → E} {G H : Graph V C}
  {e : V ≃ V} {p : D ≃ E} {X Y : Finset D} {k j : ℕ}

namespace Bank
variable {enc : C ↪ ℕ} {f : Finset D → ℕ} {b r z d : ℕ}
  {F J : Finset (Finset D)} {A B : Bank G a} {S U : Finset D}

variable {m : Families D} {l : ∀ S, Listings D (m S)} {p : ℕ}

omit [Fintype D] in
theorem sweep_entrance {x : D} (ok : Repairs f b X m) (L : List (Finset D)) (sub : S ⊆ X)
    (level : b ≤ r) (low : f S ≤ r) (hx : x ∈ S) (allowed : ∀ T ∈ L, T ∈ J) :
    let Z := sweep f b m x L S
    x ∈ Z ∧ Z ⊆ S ∧ Path f J S Z ∧ Settled L.toFinset Z ∧ f Z ≤ r ∧
      ∀ y ∈ Z, sweep f b m y L S = Z := by
  cases L with
  | nil => exact ⟨hx,Subset.refl _,.start,by simp [Settled],low,fun _ _ => rfl⟩
  | cons T L =>
    let P := side S T x
    have le : P ⊆ S := fun z h => ((side_spec _ _ _ _).mp h).1
    have self : x ∈ P := (side_spec ..).mpr ⟨hx,Iff.rfl⟩
    have path : Path f J S P := .step .start (.inl (allowed T (by simp))) (side_shape ..)
    obtain ⟨a,u,p,lo,same⟩ := repair_leaf (F := J) ok (f P) (le.trans sub) le_rfl self
    obtain ⟨z,v,q,settled,small,e⟩ := sweep_leaf (F := J) ok L (u.trans (le.trans sub)) lo a
      (fun A t => allowed _ (List.mem_cons_of_mem _ t))
    simp only [sweep,List.toFinset_cons]
    refine ⟨z,v.trans (u.trans le),(path.concat p).concat q,?_,small.trans level,?_⟩
    · intro A h
      rcases mem_insert.mp h with rfl | mA
      · rcases side_shape S A x with l | r
        · exact Or.inl ((v.trans u).trans (show P ⊆ A by unfold P; rw [l]; exact inter_subset_right))
        · exact Or.inr (Disjoint.mono_left (v.trans u)
            (show Disjoint P A by unfold P; rw [r]; exact sdiff_disjoint))
      · exact settled A mA
    · intro y hy
      have eq := ((side_spec _ _ _ _).mp (u (v hy))).2
      have w : side S T y = P := by unfold P side; simp only [eq]
      rw [w,same y (v hy)]
      exact e y hy

theorem series_cost (sizes : Sizes f b l z d) (safe : Repairs f p X m)
    (h : Connectivity f) (Z : List (List (Finset D))) (sub : U ⊆ X)
    (low : f U ≤ b) {g : ℕ} (bd : f X ≤ g) (level : p ≤ g) (le : g ≤ b)
    (bounds : ∀ T ∈ J, g + f T ≤ b)
    (full : ∀ L ∈ Z, L.toFinset = J ∧ L.length ≤ r)
    (mode : U = X ∨ Settled J U)
    (ok : ∀ x ∈ U, U ∩ partition f p m X id Z.toFinset x ∈ F) :
    Circuit enc f b A F U (series enc f p l X A Z U)
      (U.card*(Z.length*(r*stepCost b z d))) := by
  induction Z generalizing U with
  | nil =>
    rcases U.eq_empty_or_nonempty with h|⟨x,h⟩
    · subst U; exact (Circuit.empty _).relax (Nat.zero_le _)
    have m : U ∈ F := by simpa [partition,block,inter_eq_left.mpr sub] using ok x h
    exact (Circuit.input m).relax (Nat.zero_le _)
  | cons P Z ih =>
    obtain ⟨eq,len⟩ := full P (by simp)
    rw [series,List.length_cons,Nat.succ_mul]
    apply Circuit.relax _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))
    apply run_cost sizes safe h P sub (Subset.refl _) low bd level
      (fun T m => bounds T (eq ▸ List.mem_toFinset.mpr m)) (by rwa [eq])
    intro x hit
    have data := sweep_entrance (J := J) safe P (Subset.refl X) level bd (sub hit)
      (fun T m => eq ▸ List.mem_toFinset.mpr m)
    have small : f (U ∩ sweep f p m x P X) ≤ b := by
      rcases mode with rfl|settled
      · rw [inter_eq_right.mpr data.2.1]
        exact data.2.2.2.2.1.trans le
      exact (data.2.2.1.trace settled sub ⟨x,mem_inter.mpr ⟨hit,data.1⟩⟩).trans low
    have st : Settled J (sweep f p m x P X) := eq ▸ data.2.2.2.1
    apply ih (inter_subset_left.trans sub) small (fun L m => full L (List.mem_cons_of_mem _ m))
      (.inr (st.mono inter_subset_right))
    intro y hy
    obtain ⟨m,n⟩ := mem_inter.mp hy
    have g := ok y m
    rw [List.toFinset_cons,partition,block_insert] at g
    simp only [id_eq,sweep_same n] at g
    rw [inter_assoc,inter_comm (sweep ..)]
    exact g

theorem merge_cost (sizes : Sizes f b l z d) (safe : Repairs f p X m)
    (h : Connectivity f) (L : Listings D J) {g : ℕ} (bd : f X ≤ g) (level : p ≤ g) (le : g ≤ b)
    (bounds : ∀ T ∈ J, g + f T ≤ b)
    {c : ℕ} (num : L.orders.card ≤ c) (len : ∀ P ∈ L.orders, P.length ≤ r)
    (ok : ∀ x ∈ X, partition f p m X id L.orders x ∈ F) :
    Circuit enc f b A F X (merge enc f p l A L X)
      (1+c*(1+X.card*(c*(r*stepCost b z d)))) := by
  classical
  have : Nonempty ↥L.orders := nonempty_coe_sort.mpr L.live
  unfold merge
  apply (Circuit.best ↥L.orders (fun i => series enc f p l X A (L.sequence i.val) X)
    (X.card*(c*(r*stepCost b z d))) (bd.trans le) _).relax
  · rw [Fintype.card_coe]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1
  intro i
  apply Circuit.relax _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    ((L.sequence_size i.val).trans num)))
  apply series_cost sizes safe h _ (Subset.refl _) (bd.trans le) bd level le bounds _ (.inl rfl)
  · intro x hit
    rw [L.sequence_full i.property]
    have sub : partition f p m X id L.orders x ⊆ X := filter_subset _ _
    rw [inter_eq_right.mpr sub]
    exact ok x hit
  intro P m
  have u := List.mem_toFinset.mpr m
  rw [L.sequence_full i.property] at u
  exact ⟨L.full P u,len P u⟩

end Bank

end Rankwidth
end
