module

public import Rankwidth.Separation
public import Rankwidth.SplitCount

/-! Rounding for the passive part of a recursive call. No strict
improvement is needed when moving a passive atom. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {f : Finset V → ℕ} {a : V → D} {B : Finset V} {E : Finset D} {j : ℕ}

def Movable (f : Finset V → ℕ) (B : Finset V) :=
  ∀ W, ∃ U, f U ≤ f W ∧ Whole U B ∧ ∀ i ∉ B, i ∈ U ↔ i ∈ W

theorem Active.movable (history : Active f B) (h : Connectivity f) : Movable f B := by
  intro W
  obtain ⟨U,least,_⟩ := leastSide_exists h (show W ∩ Bᶜ ⊆ Bᶜ from inter_subset_right)
  refine ⟨U,least.optimal _ rfl,history.whole h least.toMinimum (Subset.refl _),?_⟩
  intro i hi
  simpa [hi] using (show i ∈ U ∩ Bᶜ ↔ i ∈ W ∩ Bᶜ by rw [least.prescribed])

omit [Fintype D] [DecidableEq V] in
theorem move_family (moves : ∀ t ∈ E, Movable f (expand a {t})) (W : Finset V) :
    ∃ U, f U ≤ f W ∧ (∀ t ∈ E, Whole U (expand a {t})) ∧
      ∀ i, (a i ∉ E ∨ Whole W (expand a {a i})) → (i ∈ U ↔ i ∈ W) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp,by simp⟩
  | @insert x T nx ih =>
    obtain ⟨Y,low,settled,fix⟩ := ih (fun t m => moves t (mem_insert_of_mem m))
    have step : ∃ U, f U ≤ f Y ∧ Whole U (expand a {x}) ∧
        ∀ i, (a i ≠ x ∨ Whole W (expand a {x})) → (i ∈ U ↔ i ∈ Y) := by
      by_cases good : Whole W (expand a {x})
      · refine ⟨Y,le_rfl,?_,fun _ _ => Iff.rfl⟩
        intro i hi l hl
        have out (u) (m : u ∈ expand a {x}) : a u ∉ T := by
          rwa [mem_singleton.mp (mem_expand.mp m)]
        exact (fix i (.inl (out i hi))).trans
          ((good i hi l hl).trans (fix l (.inl (out l hl))).symm)
      · obtain ⟨U,le,all,eq⟩ := moves x (mem_insert_self _ _) Y
        exact ⟨U,le,all,fun i m => eq i (by simp [mem_expand,m.resolve_right good])⟩
    obtain ⟨U,le,all,eq⟩ := step
    refine ⟨U,le.trans low,?_,?_⟩
    · intro t mt
      rcases mem_insert.mp mt with rfl | m
      · exact all
      have out (u) (h : u ∈ expand a {t}) : a u ≠ x := by
        rw [mem_singleton.mp (mem_expand.mp h)]
        exact fun e => nx (e ▸ m)
      intro i hi l hl
      exact (eq i (.inl (out i hi))).trans
        ((settled t m i hi l hl).trans (eq l (.inl (out l hl))).symm)
    · intro i m
      by_cases e : a i = x
      · have g := m.resolve_left (by simp [e])
        exact (eq i (.inr (by rwa [← e]))).trans (fix i (.inr g))
      · exact (eq i (.inl e)).trans (fix i (m.imp_left fun n h => n (mem_insert_of_mem h)))

theorem Chosen.passive (h : Connectivity f) (c : Chosen (f ∘ expand a) j E)
    (first : ∀ l < j, ∀ S, ¬ Distinguishes (f ∘ expand a) l S)
    (prior : ∀ t ∈ Eᶜ, Movable f (expand a {t})) : Movable f (expand a Eᶜ) := by
  intro W
  obtain ⟨U,le,whole,fix⟩ := move_family prior W
  let L := Eᶜ.filter fun t => ∃ i ∈ U, a i = t
  let H := expand a Eᶜ
  have left : expand a L = U ∩ H := by
    ext i
    simp only [H,L,mem_inter,mem_expand,mem_filter]
    constructor
    · rintro ⟨m,l,inU,eq⟩
      exact ⟨(whole _ m l (by simp [mem_expand,eq]) i (by simp [mem_expand])).mp inU,m⟩
    · exact fun m => ⟨m.2,i,m.1,rfl⟩
  have right : expand a (Eᶜ \ L) = H \ U := by
    rw [show expand a (Eᶜ \ L) = H \ expand a L by ext; simp [mem_expand,H],left]
    ext; simp
  have low : f H ≤ j := by
    have := (h.contract a).symm E
    exact this.le.trans c.low
  have split : f H ≤ f (U ∩ H) ∨ f H ≤ f (H \ U) := by
    by_contra! less
    obtain ⟨s,sm⟩ := c.diff.1
    obtain ⟨b,big⟩ := c.diff.2
    have small := (b.orient _ c.low).mpr big
    have side (A : Finset D) (sub : A ⊆ Eᶜ) (l : f (expand a A) < f H) : s.small A := by
      by_contra n
      let i := f (expand a A)
      have il : i ≤ j := (l.trans_le low).le
      apply first i (l.trans_le low) A
      exact ⟨⟨b.truncate (h.contract a) i il,le_rfl,b.down small il sub⟩,
        s.truncate (h.contract a) i il,fun m => n m.2⟩
    have a1 := side L (filter_subset _ _) (by rw [left]; exact less.1)
    have a2 := side (Eᶜ \ L) sdiff_subset (by rw [right]; exact less.2)
    exact ((s.orient E c.low).mp (s.cover a1 a2 low (by intro i hi; simp [hi]))) sm
  have fixed (i) (m : i ∉ H) : i ∈ U ↔ i ∈ W :=
    fix i (.inl (mt mem_expand.mpr m))
  change ∃ Z, f Z ≤ f W ∧ Whole Z H ∧ ∀ i ∉ H, i ∈ Z ↔ i ∈ W
  rcases round_step h U H split with l | r
  · exact ⟨U ∪ H,l.trans le,fun i hi z hz => by simp [hi,hz],
      fun i m => by simpa [m] using fixed i m⟩
  · exact ⟨U \ H,r.trans le,fun i hi z hz => by simp [hi,hz],
      fun i m => by simpa [m] using fixed i m⟩

end Rankwidth
