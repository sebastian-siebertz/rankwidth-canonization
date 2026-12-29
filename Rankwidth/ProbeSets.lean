module

public import Rankwidth.Reuse

/-! The two lists of a minor need only be read at positions in
different children. In particular no diagonal block is ever queried. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Minor
open Finset Matrix
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
  {M : Matrix V V Bit} {c : V → D} {p : Minor M} {x y : V}
  {S T P : Finset V}

def Mask (c : V → D) (P : Finset V) (x u : V) :=
  ∀ z ∈ P, c x = c z ↔ c u = c z

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem Mask.restrict {U : Finset V} (h : Mask c U x y) (sub : P ⊆ U) : Mask c P x y :=
  fun i m => h i (sub m)

omit [Fintype V] in
theorem Mask.hit (h : Mask c P x y) (sub : p.probes ⊆ P) (m : c x ∈ p.rowRoles c) :
    c y = c x := by
  obtain ⟨i,hi,e⟩ := mem_image.mp m
  exact ((h _ (sub (mem_union_left _ (mem_image_of_mem _ hi)))).mp e.symm).trans e

def Reads (M : Matrix V V Bit) (c : V → D) (P : Finset V) (x y : V) :=
  ∃ q : Minor M, q.separated c ∧ q.probes ⊆ P ∧
    c x ∉ q.colRoles c ∧ c y ∉ q.rowRoles c ∧
    ∀ i j, Mask c P x i → Mask c P y j → c i ≠ c j → (q.border i j).det = 0

omit [Fintype V] in
theorem Reads.mono {U : Finset V} (h : Reads M c P x y) (sub : P ⊆ U) : Reads M c U x y := by
  obtain ⟨q,s,m,l,r,t⟩ := h
  exact ⟨q,s,m.trans sub,l,r,
    fun i j a b => t i j (a.restrict sub) (b.restrict sub)⟩

omit [Fintype V] in
theorem Adds.fresh {u v : Minor (rectangle M S T)} {n : ℕ} (a : u.Adds v n) (old : u.Uses P) :
    ∃ Z ⊆ S ∪ T, Z.card ≤ 2*n ∧ v.Uses (P ∪ Z) := by
  induction a with
  | start => exact ⟨∅,empty_subset _,by simp,by simpa using old⟩
  | @next q n prev i j h ih =>
    obtain ⟨Z,sub,few,l,r⟩ := ih
    let W := insert i.val (insert j.val Z)
    have inc : Z ⊆ W := (subset_insert _ _).trans (subset_insert _ _)
    have add : P ∪ Z ⊆ P ∪ W := union_subset_union (Subset.refl _) inc
    refine ⟨W,insert_subset (mem_union_left _ i.property)
      (insert_subset (mem_union_right _ j.property) sub),?_,?_,?_⟩
    · have := card_insert_le i.val (insert j.val Z)
      have := card_insert_le j.val Z
      unfold W
      omega
    · rintro (t|t)
      · exact add (l t)
      · exact mem_union_right _ (mem_insert_self _ _)
    · rintro (t|t)
      · exact add (r t)
      · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))

omit [Fintype V] in
theorem reads_rect {u : Minor (rectangle M S T)} (used : u.Uses P)
    (full : u.size = (rectangle M S T).rank)
    (diff : ∀ i ∈ S, ∀ j ∈ T, c i ≠ c j) (l : x ∈ S) (r : y ∈ T)
    (ok : ∀ i j, Mask c P x i → Mask c P y j → i ∈ S ∧ j ∈ T) :
    Reads M c P x y := by
  refine ⟨u.liftRect,fun i j => diff _ (u.row i).property _ (u.col j).property,?_,?_,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with m | m
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact used.1 i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact used.2 i
  · intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact diff _ l _ (u.col i).property e.symm
  · intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    exact diff _ (u.row i).property _ r e
  · intro s t a b _
    by_contra nz
    let i : ↥S := ⟨s,(ok s t a b).1⟩
    let j : ↥T := ⟨t,(ok s t a b).2⟩
    have eq : u.border i j = u.liftRect.border s t := by
      ext s t
      cases s <;> cases t <;> rfl
    have d : (u.border i j).det ≠ 0 := by rw [eq]; exact nz
    have := (u.append i j d).size_le
    have := (Adds.next (Adds.start (p := u)) i j d).size_eq
    omega

theorem First.extra (opt : p.First c) {t : D} (hit : t ∈ p.rowRoles c) :
    ∃ Z ⊆ expand c (p.touched c), Z.card ≤ 2*p.occurrences c t ∧
      ∀ x y, c x ∈ p.rowRoles c → c y = t → c x ≠ c y → Reads M c (p.probes ∪ Z) x y := by
  obtain ⟨u,used,bd⟩ := p.seed c t
  obtain ⟨v,n,a,full⟩ := u.complete
  obtain ⟨Z,sub,few,probes⟩ := a.fresh used
  refine ⟨Z,sub.trans ?_,few.trans (Nat.mul_le_mul_left _ ?_),?_⟩
  · intro i m
    apply mem_expand.mpr
    rcases mem_union.mp m with l | r
    · exact mem_union_left _ (mem_sdiff.mp (mem_expand.mp l)).1
    · rcases mem_insert.mp (mem_expand.mp r) with e | g
      · exact mem_union_left _ (e.symm ▸ hit)
      · exact mem_union_right _ g
  · have := a.size_eq
    have := opt.box_cap t
    omega
  · intro x y l r ne
    apply reads_rect probes full
    · intro i hi j hj eq
      obtain ⟨h,n⟩ := mem_sdiff.mp (mem_expand.mp hi)
      rw [eq] at h n
      rcases mem_insert.mp (mem_expand.mp hj) with u | m
      · exact n (mem_singleton.mpr u)
      · exact disjoint_left.mp opt.1.roles h m
    · exact mem_expand.mpr (mem_sdiff.mpr ⟨l,by simp [← r,ne]⟩)
    · exact mem_expand.mpr (mem_insert.mpr (.inl r))
    · intro i j mi mj
      have ei := mi.hit (p := p) subset_union_left l
      have ej := mj.hit (p := p) subset_union_left (by rwa [r])
      simp [others,opposite,mem_expand,ei,ej,← r,l,ne]

end Rankwidth.Minor
end
