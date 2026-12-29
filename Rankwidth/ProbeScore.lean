module

public import Rankwidth.ReadBox

/-! Equivalently, maximize the sum of ranks visible on the chosen
probes in the extra rectangles. For each fixed first minor the seed
construction reaches the sum of the actual ranks. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe
open Finset Matrix Minor
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {c : V → D} {M : Matrix V V Bit} {P Q S T : Finset V} {p : Minor M}

theorem minor_cost {u : Minor (rectangle M S T)} (used : u.Uses P) :
    u.size ≤ cost M P S T := by
  let l := fun i => (⟨u.row i,mem_inter.mpr ⟨used.1 i,(u.row i).property⟩⟩ : ↥(P ∩ S))
  let r := fun j => (⟨u.col j,mem_inter.mpr ⟨used.2 j,(u.col j).property⟩⟩ : ↥(P ∩ T))
  have le : ((rectangle M S T).submatrix u.row u.col).rank ≤ cost M P S T :=
    (rectangle M (P ∩ S) (P ∩ T)).rank_submatrix_le l r
  rwa [rank_of_det_ne_zero u.inv] at le

theorem cost_mono (sub : P ⊆ Q) : cost M P S T ≤ cost M Q S T :=
  rectangle_mono M (inter_subset_inter sub (Subset.refl _)) (inter_subset_inter sub (Subset.refl _))

def Full (p : Minor M) (c : V → D) (P : Finset V) :=
  ∀ t ∈ p.rowRoles c, (p.box c t).rank ≤ cost M P (p.others c t) (p.opposite c t)

theorem Full.mono (a : Full p c P) (sub : P ⊆ Q) : Full p c Q :=
  fun t m => (a t m).trans (cost_mono sub)

theorem fill_half (opt : p.First c) :
    ∃ Z ⊆ expand c (p.touched c), Z.card ≤ 2*p.size ∧ Full p c (p.probes ∪ Z) := by
  classical
  have pick (i : ↥(p.rowRoles c)) :
      ∃ Z ⊆ expand c (p.touched c), Z.card ≤ 2*p.occurrences c i ∧
        (p.box c i).rank ≤ cost M (p.probes ∪ Z) (p.others c i) (p.opposite c i) := by
    obtain ⟨u,used,bd⟩ := p.seed c i
    obtain ⟨v,n,a,full⟩ := u.complete
    obtain ⟨Z,sub,few,probes⟩ := a.fresh used
    refine ⟨Z,sub.trans ?_,few.trans (Nat.mul_le_mul_left _ ?_),full.ge.trans (minor_cost probes)⟩
    · intro x m
      apply mem_expand.mpr
      rcases mem_union.mp m with l | r
      · exact mem_union_left _ (mem_sdiff.mp (mem_expand.mp l)).1
      · rcases mem_insert.mp (mem_expand.mp r) with e | g
        · exact mem_union_left _ (e.symm ▸ i.property)
        · exact mem_union_right _ g
    · have := a.size_eq
      have := opt.box_cap i
      omega
  choose Z h using pick
  let A := (univ : Finset ↥(p.rowRoles c)).biUnion Z
  refine ⟨A,biUnion_subset.mpr (fun i _ => (h i).1),?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => (h i).2.1)).trans
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    simpa only [attach_eq_univ] using
      (show ∑ i ∈ (p.rowRoles c).attach, p.occurrences c i.val ≤ p.size by
        rw [sum_attach]; exact p.occurrence_count c)
  · intro t m
    let i : ↥(p.rowRoles c) := ⟨t,m⟩
    have sub : Z i ⊆ A := fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,m⟩
    exact (h i).2.2.trans (cost_mono (union_subset_union (Subset.refl _) sub))

def score (p : Minor M) (c : V → D) (P : Finset V) :=
  ∑ t ∈ p.rowRoles c, cost M P (p.others c t) (p.opposite c t)

def Allowed (p : Minor M) (c : V → D) (P : Finset V) :=
  p.probes ⊆ P ∧ P ⊆ expand c (p.touched c) ∧ P.card ≤ 6*p.size

def Wins (sym : ∀ i j, M i j = M j i) (p : Minor M) (c : V → D) (P : Finset V) :=
  Allowed p c P ∧ ∀ Q, Allowed p c Q →
    score p c Q + score (p.flip sym) c Q ≤ score p c P + score (p.flip sym) c P

theorem both (sym : ∀ i j, M i j = M j i) (opt : p.First c) :
    ∃ P, Allowed p c P ∧ Full p c P ∧ Full (p.flip sym) c P := by
  obtain ⟨A,sa,ca,la⟩ := fill_half opt
  obtain ⟨B,sb,cb,lb⟩ := fill_half (opt.flip sym)
  rw [show (p.flip sym).touched c = p.touched c from union_comm (p.colRoles c) (p.rowRoles c)] at sb
  rw [show (p.flip sym).probes = p.probes from union_comm p.cols p.rows] at lb
  change B.card ≤ 2*p.size at cb
  have inc : p.probes ⊆ expand c (p.touched c) := by
    intro x m
    apply mem_expand.mpr
    rcases mem_union.mp m with u | v
    · obtain ⟨i,g,rfl⟩ := mem_image.mp u
      exact mem_union_left _ (mem_image_of_mem (c ∘ p.row) g)
    · obtain ⟨i,g,rfl⟩ := mem_image.mp v
      exact mem_union_right _ (mem_image_of_mem (c ∘ p.col) g)
  refine ⟨p.probes ∪ A ∪ B,⟨subset_union_left.trans subset_union_left,
    union_subset (union_subset inc sa) sb,?_⟩,la.mono subset_union_left,
    lb.mono (union_subset_union subset_union_left (Subset.refl _))⟩
  have := card_union_le p.probes A
  have := card_union_le (p.probes ∪ A) B
  have := p.probes_size
  omega

theorem full_ge (a : Full p c Q) (P : Finset V) : score p c P ≤ score p c Q :=
  sum_le_sum (fun t m => (rectangle_mono M inter_subset_right inter_subset_right).trans (a t m))

theorem full_of_score (a : Full p c Q) (le : score p c Q ≤ score p c P) : Full p c P := by
  intro t m
  by_contra! less
  apply le.not_gt
  exact sum_lt_sum (fun u n => (rectangle_mono M inter_subset_right inter_subset_right).trans
    (a u n)) ⟨t,m,less.trans_le (a t m)⟩

theorem winners_full {sym : ∀ i j, M i j = M j i} (opt : p.First c) (won : Wins sym p c P) :
    Full p c P ∧ Full (p.flip sym) c P := by
  obtain ⟨Q,can,l,r⟩ := both sym opt
  have := won.2 Q can
  have := full_ge l P
  have := full_ge r P
  exact ⟨full_of_score l (by omega),full_of_score r (by omega)⟩

theorem winners_exist (sym : ∀ i j, M i j = M j i) (opt : p.First c) :
    ∃ P, Wins sym p c P := by
  obtain ⟨P,can,l,r⟩ := both sym opt
  exact ⟨P,can,fun Q _ => Nat.add_le_add (full_ge l Q) (full_ge r Q)⟩

end Rankwidth.Probe
end
