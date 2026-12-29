module

public import Rankwidth.ProbeSets

/-! All inter-child entries are readable from at most 6b probes
meeting at most 2b children. Each witness uses only visible bits. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Minor
open Finset Matrix
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {c : V → D} {p : Minor M} {b : ℕ}

theorem First.half (opt : p.First c) :
    ∃ Z ⊆ expand c (p.touched c), Z.card ≤ 2*p.size ∧
      ∀ x y, c x ∈ p.rowRoles c → c y ∈ p.rowRoles c → c x ≠ c y →
        Reads M c (p.probes ∪ Z) x y := by
  classical
  have pick (i : ↥(p.rowRoles c)) := opt.extra i.property
  choose Z h using pick
  let A := (univ : Finset ↥(p.rowRoles c)).biUnion Z
  refine ⟨A,biUnion_subset.mpr (fun i _ => (h i).1),?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => (h i).2.1)).trans
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    simpa only [sum_attach,attach_eq_univ] using
      (show ∑ i ∈ (p.rowRoles c).attach, p.occurrences c i.val ≤ p.size by
        rw [sum_attach]; exact p.occurrence_count c)
  · intro x y l r ne
    let i : ↥(p.rowRoles c) := ⟨c y,r⟩
    have sub : Z i ⊆ A := fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,m⟩
    exact ((h i).2.2 x y l rfl ne).mono (union_subset_union (Subset.refl _) sub)

def Complete (M : Matrix V V Bit) (c : V → D) (P : Finset V) :=
  ∀ x y, c x ≠ c y → Reads M c P x y ∨ Reads M c P y x

theorem six_probes (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b) :
    ∃ P : Finset V, P.card ≤ 6*b ∧ (P.image c).card ≤ 2*b ∧ Complete M c P := by
  obtain ⟨p,opt,bd⟩ := first_exists h
  obtain ⟨A,sa,ca,la⟩ := opt.half
  obtain ⟨B,sb,cb,lb⟩ := (opt.flip sym).half
  have tf : (p.flip sym).touched c = p.touched c :=
    union_comm (p.colRoles c) (p.rowRoles c)
  have pf : (p.flip sym).probes = p.probes := union_comm p.cols p.rows
  rw [tf] at sb
  rw [pf] at lb
  change B.card ≤ 2*p.size at cb
  let P := p.probes ∪ A ∪ B
  have incl : p.probes ⊆ P := subset_union_left.trans subset_union_left
  refine ⟨P,?_,?_,?_⟩
  · have := card_union_le p.probes A
    have := card_union_le (p.probes ∪ A) B
    have := p.probes_size
    unfold P
    omega
  · have sub : P.image c ⊆ p.touched c := by
      intro i hi
      obtain ⟨x,m,rfl⟩ := mem_image.mp hi
      rcases mem_union.mp m with l | r
      · rcases mem_union.mp l with e | a
        · rcases mem_union.mp e with u | v
          · obtain ⟨i,g,rfl⟩ := mem_image.mp u
            exact mem_union_left _ (mem_image_of_mem (c ∘ p.row) g)
          · obtain ⟨i,g,rfl⟩ := mem_image.mp v
            exact mem_union_right _ (mem_image_of_mem (c ∘ p.col) g)
        · exact mem_expand.mp (sa a)
      · exact mem_expand.mp (sb r)
    exact (card_le_card sub).trans ((p.touched_size c).trans (Nat.mul_le_mul_left _ bd))
  · intro x y diff
    have first (i j) (l : c i ∉ p.colRoles c) (r : c j ∉ p.rowRoles c) (_ne : c i ≠ c j) :
        Reads M c P i j := by
      refine ⟨p,opt.1,incl,l,r,?_⟩
      intro u v a g n
      apply opt.blocked _ _ n
      · intro m
        obtain ⟨s,hs,e⟩ := mem_image.mp m
        exact l (mem_image.mpr ⟨s,hs,((a _ (incl (mem_union_right _
          (mem_image_of_mem _ hs)))).mpr e.symm).symm⟩)
      · intro m
        obtain ⟨s,hs,e⟩ := mem_image.mp m
        exact r (mem_image.mpr ⟨s,hs,((g _ (incl (mem_union_left _
          (mem_image_of_mem _ hs)))).mpr e.symm).symm⟩)
    by_cases xB : c x ∈ p.colRoles c
    · by_cases yB : c y ∈ p.colRoles c
      · exact .inl ((lb x y xB yB diff).mono (union_subset_union subset_union_left (Subset.refl _)))
      · exact .inr (first _ _ yB (fun m => disjoint_left.mp opt.1.roles m xB) diff.symm)
    · by_cases yA : c y ∈ p.rowRoles c
      · by_cases xA : c x ∈ p.rowRoles c
        · exact .inl ((la x y xA yA diff).mono subset_union_left)
        · exact .inr (first _ _ (disjoint_left.mp opt.1.roles yA) xA diff.symm)
      · exact .inl (first _ _ xB yA diff)

end Rankwidth.Minor
end
