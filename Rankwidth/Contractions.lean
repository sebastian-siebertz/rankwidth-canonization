module

public import Rankwidth.Contract

/-! Inside each chosen side, keep its active atoms and collapse
the exterior. In the central call, collapse all chosen sides at
once and keep the remaining active atoms as singletons. -/
@[expose] public section
noncomputable section
namespace Rankwidth
open Finset
variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {X E : Finset D} {F : Finset (Finset D)} {f : Finset V → ℕ} {a : V → D} {k j : ℕ}

def singles (E : Finset D) := E.image (fun i => {i} : D → Finset D)

omit [Fintype D] in
theorem singles_size (E : Finset D) : (singles E).card = E.card :=
  card_image_of_injective _ (fun _ _ eq => singleton_injective eq)

omit [Fintype D] in
theorem singles_partition (E : Finset D) : PiecesOf E (singles E) := by
  constructor
  · intro B m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact ⟨singleton_nonempty _,singleton_subset_iff.mpr hx⟩
  · intro x hx
    refine ⟨{x},⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_singleton_self _⟩,?_⟩
    rintro B ⟨m,u⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    rw [mem_singleton.mp u]

def merged (X : Finset D) (F : Finset (Finset D)) := singles (X \ F.biUnion id) ∪ F

omit [Fintype D] in
theorem merged_size (large : ∀ B ∈ F, 2 ≤ B.card) : (merged X F).card = central X F := by
  have dis : Disjoint (singles (X \ F.biUnion id)) F := by
    apply disjoint_left.mpr
    intro B m h
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    have := large _ h
    simp at this
  rw [merged,card_union_of_disjoint dis,singles_size,central]

omit [Fintype D] in
theorem merged_partition (inside : ∀ B ∈ F, B.Nonempty ∧ B ⊆ X)
    (dis : (F : Set (Finset D)).PairwiseDisjoint id) : PiecesOf X (merged X F) := by
  constructor
  · intro B m
    rcases mem_union.mp m with s | b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp s
      exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (mem_sdiff.mp hx).1⟩
    · exact inside B b
  · intro x hx
    by_cases hit : x ∈ F.biUnion id
    · obtain ⟨B,m,u⟩ := mem_biUnion.mp hit
      refine ⟨B,⟨mem_union_right _ m,u⟩,?_⟩
      rintro A ⟨a,y⟩
      rcases mem_union.mp a with s | f
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp s
        obtain rfl := mem_singleton.mp y
        exact False.elim ((mem_sdiff.mp hz).2 hit)
      · by_contra ne
        exact disjoint_left.mp (dis f m ne) y u
    · refine ⟨{x},⟨mem_union_left _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,hit⟩,rfl⟩),
        mem_singleton_self _⟩,?_⟩
      rintro A ⟨a,y⟩
      rcases mem_union.mp a with s | f
      · obtain ⟨z,_,rfl⟩ := mem_image.mp s
        rw [mem_singleton.mp y]
      · exact False.elim (hit (mem_biUnion.mpr ⟨A,f,y⟩))

theorem Instance.inner (I : Instance f k a X) (h : Connectivity f)
    (first : ∀ i < j, ∀ U, ¬ Distinguishes (f ∘ expand a) i U)
    (bound : j ≤ k) (c : Chosen (f ∘ expand a) j E) (sub : E ⊆ X) :
    Instance f k ((singles_partition E).contract a) (PiecesOf.region E (singles E)) := by
  apply PiecesOf.next _ I.onto
  · intro B m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact ⟨I.active x (sub hx),I.low x⟩
  · intro _
    have eq := (h.contract a).symm E
    exact ⟨c.passive h first (fun t _ => I.moves h t),eq.le.trans (c.low.trans bound)⟩

theorem Instance.middle (I : Instance f k a X) (h : Connectivity f)
    (first : ∀ U, Distinguishes (f ∘ expand a) j U → j ≤ f (expand a U))
    (bound : j ≤ k) (chosen : ∀ E ∈ F, Chosen (f ∘ expand a) j E ∧ E ⊆ X) :
    ∃ P : PiecesOf X (merged X F),
      Instance f k (P.contract a) (PiecesOf.region X (merged X F)) ∧
        (PiecesOf.region X (merged X F)).card = central X F := by
  have large (E) (m : E ∈ F) :=
    ((chosen E m).1.proper (h.contract a) I.passive (chosen E m).2).1
  have P := merged_partition (F := F)
    (fun E m => And.intro (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (large E m)))
      (chosen E m).2)
    (fun E e B b ne => (chosen E e).1.disjoint (chosen B b).1 ne (h.contract a) first)
  refine ⟨P,P.next I.onto ?_ ?_,PiecesOf.region_card.trans (merged_size large)⟩
  · intro B m
    rcases mem_union.mp m with s | b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp s
      exact ⟨I.active x (mem_sdiff.mp hx).1,I.low x⟩
    · obtain ⟨c,sub⟩ := chosen B b
      exact ⟨c.active (fun t m => I.active _ (sub m)),c.low.trans bound⟩
  · intro ne
    have live : Xᶜ.Nonempty := by
      by_contra! no
      apply ne
      ext i
      have m : i ∉ Xᶜ := by simp [no]
      simpa using m
    have one := I.passive
    have := card_pos.mpr live
    obtain ⟨x,eq⟩ := card_eq_one.mp (show Xᶜ.card = 1 by omega)
    rw [eq]
    exact ⟨I.outside x (mem_compl.mp (by rw [eq]; simp)),I.low x⟩

end Rankwidth
end
