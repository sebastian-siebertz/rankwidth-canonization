module

public import Rankwidth.Refinement

/-! Constructing the sweep partitions of Section 5.2. We follow one
vertex through the partitions, so no ordering of the cells is needed.
All tests in a marker family are applied simultaneously. -/
@[expose] public section
namespace Rankwidth
open Finset
variable {V : Type} [DecidableEq V] {f : Finset V → ℕ} {b : ℕ}
  {X Y S T : Finset V} {F U : Finset (Finset V)} {x y : V}

def side (S T : Finset V) (x : V) := if x ∈ T then S ∩ T else S \ T

theorem side_shape (S T : Finset V) (x : V) :
    side S T x = S ∩ T ∨ side S T x = S \ T := by unfold side; split <;> simp

theorem side_spec (S T : Finset V) (x y : V) :
    y ∈ side S T x ↔ y ∈ S ∧ (y ∈ T ↔ x ∈ T) := by
  by_cases m : x ∈ T <;> simp [side,m]

def cell (S : Finset V) (U : Finset (Finset V)) (x : V) :=
  S.filter (fun y => ∀ T ∈ U, (y ∈ T ↔ x ∈ T))

theorem cell_sub (S : Finset V) (U : Finset (Finset V)) (x : V) : cell S U x ⊆ S :=
  filter_subset _ _

theorem cell_same (m : y ∈ cell S U x) : cell S U y = cell S U x := by
  ext z
  simp only [cell,mem_filter]
  exact and_congr_right (fun _ => forall_congr' fun T =>
    forall_congr' fun h => by rw [(mem_filter.mp m).2 T h])

theorem cell_insert (x : V) (T : Finset V) :
    cell S (insert T U) x = side (cell S U x) T x := by
  ext y
  simp only [cell,mem_filter,forall_mem_insert,side_spec]
  tauto

theorem cell_shrink (x : V) (tests : ∀ T ∈ U, Safe f S T) :
    Path f F S (cell S U x) ∧ f (cell S U x) ≤ f S := by
  induction U using Finset.induction_on with
  | empty => simp [cell,Path.start]
  | @insert T U _ ih =>
    obtain ⟨p,le⟩ := ih (fun A a => tests A (mem_insert_of_mem a))
    have s := tests T (mem_insert_self ..)
    have ok : Safe f (cell S U x) T := fun _ h => s _ (h.trans (cell_sub ..))
    rw [cell_insert]
    refine ⟨.step p (.inr ok) (side_shape ..),?_⟩
    obtain ⟨l,r⟩ := s _ (cell_sub S U x)
    unfold side
    split <;> omega

theorem cell_drop (x : V) (tests : ∀ T ∈ U, Safe f S T) {q : ℕ}
    (good : ∃ T ∈ U, f (S ∩ T) ≤ q ∧ f (S \ T) ≤ q) :
    f (cell S U x) ≤ q := by
  obtain ⟨T,t,l,r⟩ := good
  have sub : side S T x ⊆ S := fun y m => ((side_spec _ _ _ _).mp m).1
  have same : cell S U x = cell (side S T x) U x := by
    ext y
    simp only [cell,mem_filter,side_spec]
    exact ⟨fun h => ⟨⟨h.1,h.2 T t⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [same]
  apply (cell_shrink (F := ∅) x (fun A a _ h => tests A a _ (h.trans sub))).2.trans
  unfold side; split <;> assumption

theorem Path.concat (p : Path f F X Y) (q : Path f F Y S) : Path f F X S := by
  induction q with
  | start => exact p
  | step _ a h ih => exact .step ih a h

abbrev Families (V : Type) := Finset V → Finset (Finset V)

/-- Only pieces inside X need a marker family. -/
def Repairs (f : Finset V → ℕ) (b : ℕ) (X : Finset V) (m : Families V) :=
  ∀ S ⊆ X, b < f S → (∀ T ∈ m S, Safe f S T) ∧
    ∃ T ∈ m S, f (S ∩ T) < f S ∧ f (S \ T) < f S

variable {m : Families V}

def repair (f : Finset V → ℕ) (b : ℕ) (m : Families V) (x : V) :
    ℕ → Finset V → Finset V
  | 0,S => S
  | t+1,S => if b < f S then repair f b m x t (cell S (m S) x) else S

theorem repair_leaf (ok : Repairs f b X m) (t : ℕ) (sub : S ⊆ X)
    (budget : f S ≤ t) (hx : x ∈ S) :
    let Z := repair f b m x t S
    x ∈ Z ∧ Z ⊆ S ∧ Path f F S Z ∧ f Z ≤ b ∧ ∀ y ∈ Z, repair f b m y t S = Z := by
  induction t generalizing S with
  | zero => exact ⟨hx,Subset.refl _,.start,by change f S ≤ b; omega,fun _ _ => rfl⟩
  | succ t ih =>
    by_cases large : b < f S
    · obtain ⟨safe,T,hT,l,r⟩ := ok S sub large
      have drop := cell_drop x safe (q := t) ⟨T,hT,by omega,by omega⟩
      have path := (cell_shrink (F := F) x safe).1
      have self : x ∈ cell S (m S) x := mem_filter.mpr ⟨hx,fun _ _ => Iff.rfl⟩
      obtain ⟨a,u,p,lo,same⟩ := ih ((cell_sub ..).trans sub) drop self
      simp only [repair,ite_eq_left large]
      refine ⟨a,u.trans (cell_sub ..),path.concat p,lo,?_⟩
      intro y hy
      rw [cell_same (u hy)]
      exact same y hy
    · simp only [repair,ite_eq_right large]
      exact ⟨hx,Subset.refl _,.start,by omega,fun _ _ => trivial⟩

def sweep (f : Finset V → ℕ) (b : ℕ) (m : Families V) (x : V) :
    List (Finset V) → Finset V → Finset V
  | [],S => S
  | T :: L,S =>
    let P := side S T x
    sweep f b m x L (repair f b m x (f P) P)

theorem sweep_leaf (ok : Repairs f b X m) (L : List (Finset V)) (sub : S ⊆ X)
    (low : f S ≤ b) (hx : x ∈ S) (allowed : ∀ T ∈ L, T ∈ F) :
    let Z := sweep f b m x L S
    x ∈ Z ∧ Z ⊆ S ∧ Path f F S Z ∧ Settled L.toFinset Z ∧ f Z ≤ b ∧
      ∀ y ∈ Z, sweep f b m y L S = Z := by
  induction L generalizing S with
  | nil => exact ⟨hx,Subset.refl _,.start,by simp [Settled],low,fun _ _ => rfl⟩
  | cons T L ih =>
    let P := side S T x
    have le : P ⊆ S := fun z h => ((side_spec _ _ _ _).mp h).1
    have self : x ∈ P := (side_spec ..).mpr ⟨hx,Iff.rfl⟩
    have path : Path f F S P := .step .start (.inl (allowed T (by simp))) (side_shape ..)
    obtain ⟨a,u,p,lo,same⟩ := repair_leaf (F := F) ok (f P) (le.trans sub) le_rfl self
    obtain ⟨z,v,q,settled,small,e⟩ := ih (u.trans (le.trans sub)) lo a
      (fun A t => allowed _ (List.mem_cons_of_mem _ t))
    simp only [sweep,List.toFinset_cons]
    refine ⟨z,v.trans (u.trans le),(path.concat p).concat q,?_,small,?_⟩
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

end Rankwidth
end
