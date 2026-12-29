module

public import Rankwidth.Partition
public import Rankwidth.Atoms

/-! Marker tests on the actual set of atoms D. All the vertices with a
given atom label must travel together. The auxiliary matrix can have
arbitrary entries between markers, subject to symmetry. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {a : V → D} {X Y S : Finset D} {M N : Matrix V V Bit}
  {H J A : Finset V}

structure Markers (M : Matrix V V Bit) (H J A : Finset V) (N : Matrix V V Bit) : Prop where
  out : J ⊆ Hᶜ
  card : J.card = cutRank M H
  basis : (rectangle M J H).rank = cutRank M H
  prescribed : A ⊆ J
  sym : ∀ i j, N i j = N j i
  keep : ∀ i ∈ H, ∀ j, N i j = M i j

def costOf (N : Matrix V V Bit) (a : V → D) (X : Finset D) (J A : Finset V)
    (S : Finset D) :=
  inducedOrder N (expand a X ∪ J) (expand a S ∪ A)

structure LeastTest (u : Finset D → ℕ) (X Y : Finset D) : Prop where
  sub : Y ⊆ X
  opt : ∀ Z ⊆ X, u Y ≤ u Z
  least : ∀ Z ⊆ X, u Z ≤ u Y → Y ⊆ Z

def markerFamily (M : Matrix V V Bit) (a : V → D) (X : Finset D) : Finset (Finset D) := by
  classical
  exact X.powerset.filter fun Y => ∃ J A N, Markers M (expand a X) J A N ∧
    LeastTest (costOf N a X J A) X Y

omit [Fintype D] in
theorem member_marker :
    Y ∈ markerFamily M a X ↔ ∃ J A N, Markers M (expand a X) J A N ∧
      LeastTest (costOf N a X J A) X Y := by
  simp only [markerFamily,mem_filter,mem_powerset]
  exact ⟨And.right,fun p => by obtain ⟨J,A,N,t,r⟩ := p; exact ⟨r.sub,J,A,N,t,r⟩⟩

omit [Fintype D] in
theorem expand_inter (a : V → D) (S Y : Finset D) :
    expand a (S ∩ Y) = expand a S ∩ expand a Y := by ext; simp [mem_expand]

omit [Fintype D] in
theorem expand_union (a : V → D) (S Y : Finset D) :
    expand a (S ∪ Y) = expand a S ∪ expand a Y := by ext; simp [mem_expand]

omit [Fintype D] in
theorem expand_diff (a : V → D) (S Y : Finset D) :
    expand a (S \ Y) = expand a S \ expand a Y := by ext; simp [mem_expand]

omit [Fintype D] in
theorem Markers.away (t : Markers M (expand a X) J A N) (s : S ⊆ X) :
    Disjoint (expand a S) A :=
  disjoint_left.mpr fun _ l r => mem_compl.mp (t.out (t.prescribed r)) (expand_mono a X s l)

omit [Fintype D] in
theorem Markers.agree (t : Markers M (expand a X) J A N)
    (sym : ∀ i j, M i j = M j i) (s : S ⊆ X) :
    inducedOrder N (expand a X ∪ J) (expand a S) = cutRank M (expand a S) := by
  rw [← marker_agreement M sym t.out t.basis (expand_mono a X s)]
  unfold inducedOrder
  congr 1
  ext i j
  exact t.keep _ (expand_mono a X s (mem_inter.mp i.property).2) _

omit [Fintype D] in
theorem cost_submod (sym : ∀ i j, N i j = N j i) (a : V → D) (X : Finset D)
    (J A : Finset V) (Y Z : Finset D) :
    let u := costOf N a X J A
    u (Y ∩ Z) + u (Y ∪ Z) ≤ u Y + u Z := by
  have t := (induced_connectivity N (expand a X ∪ J) sym).submod
    (expand a Y ∪ A) (expand a Z ∪ A)
  have e : (expand a Y ∪ A) ∪ (expand a Z ∪ A) = (expand a Y ∪ expand a Z) ∪ A := by
    ext; simp
  rw [← inter_union_distrib_right,e,← expand_inter,← expand_union] at t
  exact t

omit [Fintype D] in
theorem least_test_exists (u : Finset D → ℕ) (X : Finset D)
    (h : ∀ Y Z, u (Y ∩ Z) + u (Y ∪ Z) ≤ u Y + u Z) :
    ∃! Y, LeastTest u X Y := by
  classical
  obtain ⟨B,hb,m⟩ := X.powerset.exists_min_image u ⟨X,mem_powerset.mpr (Subset.refl _)⟩
  let F := X.powerset.filter fun Y => u Y = u B
  obtain ⟨Y,y,s⟩ := F.exists_min_image card ⟨B,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨hy,e⟩ := mem_filter.mp y
  have sub := mem_powerset.mp hy
  have low (Z) (z : Z ⊆ X) := e.trans_le (m Z (mem_powerset.mpr z))
  have p : LeastTest u X Y := by
    refine ⟨sub,low,?_⟩
    intro Z z l
    have := h Y Z
    have := low _ (union_subset sub z)
    have sm : Y ∩ Z ⊆ X := inter_subset_left.trans sub
    have := low _ sm
    have t := s (Y ∩ Z) (mem_filter.mpr ⟨mem_powerset.mpr sm,by omega⟩)
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left t)
  exact ⟨Y,p,fun Z q => Subset.antisymm (p.least _ q.sub (q.opt _ sub))
    (q.least _ sub (low _ q.sub)) |>.symm⟩

omit [Fintype D] in
theorem safe_family (sym : ∀ i j, M i j = M j i) (y : Y ∈ markerFamily M a X) :
    Safe (cutRank M ∘ expand a) X Y := by
  obtain ⟨J,A,N,t,c⟩ := member_marker.mp y
  intro S s
  have d := t.away s
  let g := inducedOrder N (expand a X ∪ J)
  let U := expand a Y ∪ A
  have one := c.opt (S ∪ Y) (union_subset s c.sub)
  have two := c.opt (Y \ S) (sdiff_subset.trans c.sub)
  have eq : expand a S ∩ U = expand a (S ∩ Y) := by
    rw [expand_inter,show U = expand a Y ∪ A from rfl,inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp d,union_empty]
  have eq' : expand a S \ U = expand a (S \ Y) := by
    rw [expand_diff]
    ext i
    have q : i ∈ expand a S → i ∉ A := fun m => disjoint_left.mp d m
    simp only [U,mem_sdiff,mem_union]; tauto
  have r : expand a S ∪ U = expand a (S ∪ Y) ∪ A := by rw [expand_union,union_assoc]
  have r' : U \ expand a S = expand a (Y \ S) ∪ A := by
    rw [expand_diff,show U = expand a Y ∪ A from rfl,union_sdiff_distrib,
      sdiff_eq_self_of_disjoint d.symm]
  have h : Connectivity g := induced_connectivity N _ t.sym
  have l := h.submod (expand a S) U
  have k := h.posi (expand a S) U
  rw [eq,r] at l
  rw [eq',r'] at k
  change g U ≤ g _ at one two
  change cutRank M _ ≤ cutRank M _ ∧ cutRank M _ ≤ cutRank M _
  rw [← t.agree sym (inter_subset_left.trans s),← t.agree sym (sdiff_subset.trans s),
    ← t.agree sym s]
  dsimp only [g] at *
  omega

end Rankwidth
end
