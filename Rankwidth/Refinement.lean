module

public import Rankwidth.Cuts

/-! Common refinements, Lemma 5.2. A path records which child we followed.
The input to a sweep may contain any number of ordinary and marker steps. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] {f : Finset V → ℕ}
  {X Y S T : Finset V} {tests : Finset (Finset V)}

def Safe (f : Finset V → ℕ) (X T : Finset V) : Prop :=
  ∀ S ⊆ X, f (S ∩ T) ≤ f S ∧ f (S \ T) ≤ f S

/-- Only subsets of X have to agree with the auxiliary order. -/
theorem marker_safe [Fintype V] {aux : Finset V → ℕ} {J A : Finset V}
    (h : Connectivity aux) (c : Minimum aux J A T)
    (out : X ⊆ Jᶜ) (agree : ∀ S ⊆ X, aux S = f S) : Safe f X T := by
  intro S hs
  have p := c.clip h (hs.trans out)
  rwa [agree _ (inter_subset_left.trans hs), agree _ hs,
    agree _ (sdiff_subset.trans hs)] at p

def Settled (tests : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ T ∈ tests, S ⊆ T ∨ Disjoint S T

inductive Path (f : Finset V → ℕ) (tests : Finset (Finset V)) (X : Finset V) :
    Finset V → Prop
  | start : Path f tests X X
  | step {P T Z} : Path f tests X P → (T ∈ tests ∨ Safe f P T) →
      (Z = P ∩ T ∨ Z = P \ T) → Path f tests X Z

omit [DecidableEq V] in
theorem Settled.mono (h : Settled tests S) (le : Y ⊆ S) : Settled tests Y := by
  intro T ht
  exact (h T ht).imp (le.trans ·) (Disjoint.mono_left le)

theorem Settled.noSplit (h : Settled tests S) (ht : T ∈ tests) :
    S ∩ T = S ∨ S ∩ T = ∅ := by
  exact (h T ht).imp inter_eq_left.mpr disjoint_iff_inter_eq_empty.mp

/-- After the first tree, taking any trace can only lower the order. -/
theorem Path.trace (p : Path f tests X Y) (h : Settled tests S)
    (sub : S ⊆ X) (nonempty : (S ∩ Y).Nonempty) : f (S ∩ Y) ≤ f S := by
  induction p with
  | start => rw [inter_eq_left.mpr sub]
  | @step P T Z _ ht hz ih =>
    have inc : S ∩ Z ⊆ S ∩ P := by
      rcases hz with rfl | rfl
      · exact inter_subset_inter (Subset.refl _) inter_subset_left
      · exact inter_subset_inter (Subset.refl _) sdiff_subset
    have old := ih (nonempty.mono inc)
    have shapes : S ∩ Z = S ∩ P ∩ T ∨ S ∩ Z = (S ∩ P) \ T := by
      rcases hz with rfl | rfl
      · exact Or.inl (inter_assoc _ _ _).symm
      · right; ext; simp [and_assoc]
    rcases ht with ordinary | marker
    · have settled := h.mono (inter_subset_left (s₁ := S) (s₂ := P))
      have forced : S ∩ Z = S ∩ P := by
        obtain ⟨x,hx⟩ := nonempty
        rcases settled T ordinary with a | b
        · rcases shapes with w | w
          · exact w.trans (inter_eq_left.mpr a)
          · rw [w] at hx
            exact absurd (a (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
        · rcases shapes with w | w
          · rw [w, disjoint_iff_inter_eq_empty.mp b] at hx
            simp at hx
          · exact w.trans (sdiff_eq_self_of_disjoint b)
      rwa [forced]
    · have q := marker (S ∩ P) inter_subset_right
      rcases shapes with w | w
      · rw [w]; exact q.1.trans old
      · rw [w]; exact q.2.trans old

/- The block of a vertex in the common refinement. Each index can be
a distinct order of the tests. -/
variable {I : Type} [DecidableEq I]
def block (X : Finset V) (leaf : I → V → Finset V) (orders : Finset I) (x : V) :
    Finset V := X.filter fun y => ∀ i ∈ orders, y ∈ leaf i x

theorem block_insert (leaf : I → V → Finset V) (orders : Finset I) (i : I) (x : V) :
    block X leaf (insert i orders) x = block X leaf orders x ∩ leaf i x := by
  ext; simp [block]; tauto

theorem common_refinement {leaf : I → V → Finset V} {orders : Finset I} {b : ℕ}
    (ok : ∀ i ∈ orders, ∀ x ∈ X, x ∈ leaf i x ∧ leaf i x ⊆ X ∧
      Path f tests X (leaf i x) ∧ Settled tests (leaf i x) ∧ f (leaf i x) ≤ b ∧
      ∀ y ∈ leaf i x, leaf i y = leaf i x)
    (ne : orders.Nonempty) (x : V) (hx : x ∈ X) :
    x ∈ block X leaf orders x ∧ Settled tests (block X leaf orders x) ∧
    f (block X leaf orders x) ≤ b ∧
    ∀ y ∈ block X leaf orders x, block X leaf orders y = block X leaf orders x := by
  have self : x ∈ block X leaf orders x :=
    mem_filter.mpr ⟨hx, fun i hi => (ok i hi x hx).1⟩
  have settle : Settled tests (block X leaf orders x) := by
    obtain ⟨i,hi⟩ := ne
    exact (ok i hi x hx).2.2.2.1.mono fun _ hy => (mem_filter.mp hy).2 i hi
  refine ⟨self, settle, ?_, ?_⟩
  · clear self settle
    induction orders using Finset.induction_on with
    | empty => simp at ne
    | @insert i r _ ih =>
      obtain ⟨xm,sub,p,_,bd,_⟩ := ok i (mem_insert_self ..) x hx
      rw [block_insert]
      by_cases hr : r.Nonempty
      · have rest := ih (fun j hj => ok j (mem_insert_of_mem hj)) hr
        obtain ⟨j,hj⟩ := hr
        have resolved : Settled tests (block X leaf r x) :=
          (ok j (mem_insert_of_mem hj) x hx).2.2.2.1.mono
            fun _ hy => (mem_filter.mp hy).2 j hj
        exact (p.trace resolved (filter_subset _ _) ⟨x, mem_inter.mpr
          ⟨mem_filter.mpr ⟨hx, fun k hk => (ok k (mem_insert_of_mem hk) x hx).1⟩, xm⟩⟩).trans rest
      · rw [not_nonempty_iff_eq_empty.mp hr]
        simpa [block, inter_eq_right.mpr sub] using bd
  · intro y hy
    have same : ∀ i ∈ orders, leaf i y = leaf i x :=
      fun i hi => (ok i hi x hx).2.2.2.2.2 y ((mem_filter.mp hy).2 i hi)
    ext z
    simp only [block, mem_filter]
    exact and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => by rw [same i hi]

omit [DecidableEq I] in
/-- Reindexing all orders and transporting each leaf transports the common
partition. No particular order is distinguished. -/
theorem block_transport {W J : Type} [DecidableEq W] [DecidableEq J]
    (e : V ≃ W) (p : I ≃ J) {orders : Finset I}
    {leaf : I → V → Finset V} {target : J → W → Finset W} (x : V)
    (h : ∀ i ∈ orders, target (p i) (e x) = (leaf i x).map e.toEmbedding) :
    block (X.map e.toEmbedding) target (orders.map p.toEmbedding) (e x) =
      (block X leaf orders x).map e.toEmbedding := by
  ext y
  simp only [block, mem_filter, mem_map_equiv]
  refine and_congr_right fun _ => ?_
  constructor
  · intro a i hi
    have q := a (p i) (by simpa using hi)
    rwa [h i hi,mem_map_equiv] at q
  · intro a j hj
    have q := h (p.symm j) hj
    rw [p.apply_symm_apply] at q
    rw [q,mem_map_equiv]
    exact a _ hj

end Rankwidth
