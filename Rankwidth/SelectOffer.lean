module

public import Rankwidth.OfferCount

/-! A deterministic rule for breaking ties. The order of the finite
descriptions must be the same on both inputs. Neither the temporary
types nor the order of the children enter this rule. -/
@[expose] public section
noncomputable section
namespace Rankwidth.Probe.Offer
open Finset Matrix Minor Roles Layout
variable {V D A T : Type} [DecidableEq D] [LinearOrder A] [Nonempty A] [Fintype T]
  {c : V → D} {M : Matrix V V Bit} {b : ℕ} {o : Offer b}
  (ds : Enumeration D) (build : ∀ r z : ℕ, Make c (Fin r) (Fin z) A)
  (t : Chart M c T) (order : Offer b ↪ ℕ)

def lists (o : Offer b) : Finset (List A) := by
  classical
  let L := o.layout.role
  let F := build o.r (6*o.d)
  let W := univ.filter fun w => compressed L t w = o.table
  exact W.biUnion fun w =>
    ((scan (ds.seq.map (options (choices F L t w)))).filter fun p => p.1 = univ).image Prod.snd

omit [DecidableEq D] [Nonempty A] in
theorem lists_spec (o : Offer b) (l : List A) : l ∈ lists ds build t o ↔ scanned ds build t o l := by
  classical
  simp only [lists,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,Prod.exists,
    scanned,reached,found]
  constructor
  · rintro ⟨w,e,x,y,⟨m,rfl⟩,rfl⟩
    exact ⟨w,e,m⟩
  · rintro ⟨w,e,m⟩
    exact ⟨w,e,univ,l,⟨m,rfl⟩,rfl⟩

def Winner (o : Offer b) (s : List A) :=
  selected ds build t o s ∧ ∀ u : Offer b, ∀ l, selected ds build t u l → order o ≤ order u

theorem selected_exists (live : Available M build) (u : Offer b) (ok : Best M c u) :
    ∃ l, selected ds build t u l := by
  obtain ⟨l,m⟩ := (scanned_iff ds build t live u).mpr ok.1
  obtain ⟨s,a,h⟩ := (lists ds build t u).exists_min_image id
    ⟨l,(lists_spec ..).mpr m⟩
  exact ⟨s,⟨(lists_spec ..).mp a,fun w j => h w ((lists_spec ..).mpr j)⟩,
    fun v w j => ok.2 v ((scanned_iff ds build t live v).mp ⟨w,j⟩)⟩

theorem winner_iff (live : Available M build) (o : Offer b) (s : List A) :
    Winner ds build t order o s ↔ Best M c o ∧ (∀ u : Offer b, Best M c u → order o ≤ order u) ∧
      least (actual ds (build o.r (6*o.d)) o.layout.role M o.table) s := by
  constructor
  · rintro ⟨sel,h⟩
    obtain ⟨ok,le⟩ := (selected_iff ds build t live o s).mp sel
    refine ⟨ok,fun u m => ?_,le⟩
    obtain ⟨l,j⟩ := selected_exists ds build t live u m
    exact h u l j
  · rintro ⟨ok,h,le⟩
    exact ⟨(selected_iff ds build t live o s).mpr ⟨ok,le⟩,
      fun u l m => h u ((selected_iff ds build t live u l).mp m).1⟩

variable [Fintype V] [DecidableEq V]

theorem best_exists (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b) :
    ∃ u : Offer b, Best M c u := by
  classical
  let L := univ.filter (Possible (b := b) M c)
  obtain ⟨u,m⟩ := possible sym h
  obtain ⟨x,g,high⟩ := L.exists_max_image Offer.d ⟨u,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  let K := L.filter fun v => v.d = x.d
  obtain ⟨y,j,top⟩ := K.exists_max_image Offer.value ⟨x,mem_filter.mpr ⟨g,rfl⟩⟩
  obtain ⟨q,e⟩ := mem_filter.mp j
  refine ⟨y,(mem_filter.mp q).2,?_⟩
  intro v r
  have ok : v ∈ L := mem_filter.mpr ⟨mem_univ _,r⟩
  exact ⟨(high v ok).trans e.ge,fun w => top _ (mem_filter.mpr ⟨ok,w.trans e⟩)⟩

theorem winner_exists (sym : ∀ i j, M i j = M j i) (h : BoundedUnions M c b)
    (live : Available M build) : ∃ o s, Winner ds build t order o s := by
  classical
  obtain ⟨w,r⟩ := best_exists sym h
  let L := univ.filter (Best (b := b) M c)
  obtain ⟨u,e,min⟩ := L.exists_min_image order ⟨w,mem_filter.mpr ⟨mem_univ _,r⟩⟩
  obtain ⟨l,g⟩ := selected_exists ds build t live u (mem_filter.mp e).2
  exact ⟨u,l,g,fun v j m => min v (mem_filter.mpr ⟨mem_univ _,
    ((selected_iff ds build t live v j).mp m).1⟩)⟩

end Rankwidth.Probe.Offer
end
